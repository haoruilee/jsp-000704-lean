/-
Copyright 2026 haoruilee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Multiplicity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.Prime.Factorial

/-!
# Elementary Mertens Estimates for JSP-000704 (Erdős Problem #851)

Proves completely from scratch using `Mathlib.NumberTheory.Chebyshev`:
1. `log_factorial_bounds`: `n * log n - n ≤ log (n!) ≤ n * log n` for `n ≥ 1`.
2. `mertens_first`: `|∑ p ∈ primesLE n, log p / p - log n| ≤ 9` for `n ≥ 1`.
3. `mertens_second`: `|∑ p ∈ (Ioc y z).filter Nat.Prime, 1 / p - log (log z / log y)| ≤ 40 / log y`
   for all `2 ≤ y ≤ z`.
4. `prod_one_sub_inv_prime_ge`: Mertens lower bound on `∏_{W < p ≤ z} (1 - 1 / p)`.
5. `sum_two_div_prime_Ioc_sq_le`: `∑_{y < p ≤ y^2} 2 / p ≤ 4` for large `y`.
6. `nat_div_totient_le`: `(n : ℝ) / n.totient ≤ exp 65 * log (log n + 3)` for `n ≥ 3`.
-/

@[expose] public section

open Finset Real
open scoped BigOperators Nat

namespace JSP000704

/-! ### Elementary factorial log bounds -/

theorem log_factorial_le (n : ℕ) : Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  rcases n with _ | n
  · simp
  · have hle : (n + 1).factorial ≤ (n + 1) ^ (n + 1) := Nat.factorial_le_pow (n + 1)
    have hpos : (0 : ℝ) < ((n + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n + 1)
    calc Real.log ((n + 1).factorial : ℝ)
        ≤ Real.log (((n + 1) ^ (n + 1) : ℕ) : ℝ) := Real.log_le_log hpos (by exact_mod_cast hle)
      _ = ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by
          rw [Nat.cast_pow, Real.log_pow]

theorem log_factorial_ge (n : ℕ) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n with _ | m
    · simp
    · set k : ℕ := m + 1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
      have hstep : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
        rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
        have h1 : Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
        calc Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ))
            ≤ ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 := h1
          _ = 1 / (k : ℝ) := by push_cast; field_simp; ring
      have hmul : (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hstep hk_pos.le
        simpa [hk_pos.ne'] using this
      have hrec : Real.log ((k + 1).factorial : ℝ) =
          Real.log ((k + 1 : ℕ) : ℝ) + Real.log (k.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul hk1_pos.ne' hfac_pos.ne']
      rw [hrec]
      push_cast at hmul ih ⊢
      linarith

/-! ### Elementary bound `∑_{m=2}^n log m / (m * (m - 1)) ≤ 8` -/

theorem sum_log_div_mul_pred_le (n : ℕ) :
    ∑ m ∈ Finset.Icc 2 n, Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 8 := by
  have hterm : ∀ m ∈ Finset.Icc 2 n,
      Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
        8 * (1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt (m : ℝ)) := by
    intro m hm
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hsm1_pos : 0 < Real.sqrt ((m : ℝ) - 1) := Real.sqrt_pos.mpr hm1_pos
    have hlog_le : Real.log (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos hsm_pos
      have h2 : Real.log (m : ℝ) = 2 * Real.log (Real.sqrt (m : ℝ)) := by
        rw [Real.log_sqrt hm_pos.le]; ring
      linarith
    have hhm : (m : ℝ) / 2 ≤ (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    have hlhs : Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
        4 / ((m : ℝ) * Real.sqrt (m : ℝ)) := by
      rw [div_le_div_iff₀ (mul_pos hm_pos hm1_pos) (mul_pos hm_pos hsm_pos)]
      have hsm_sq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
        Real.mul_self_sqrt hm_pos.le
      calc Real.log (m : ℝ) * ((m : ℝ) * Real.sqrt (m : ℝ))
          ≤ (2 * Real.sqrt (m : ℝ)) * ((m : ℝ) * Real.sqrt (m : ℝ)) := by gcongr
        _ = 2 * (m : ℝ) * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by ring
        _ = 2 * (m : ℝ) * (m : ℝ) := by rw [hsm_sq]
        _ ≤ 4 * ((m : ℝ) * ((m : ℝ) - 1)) := by nlinarith
    have hdiff : 1 / (2 * (m : ℝ) * Real.sqrt (m : ℝ)) ≤
        1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt (m : ℝ) := by
      have hsub : 1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt (m : ℝ) =
          1 / (Real.sqrt ((m : ℝ) - 1) * Real.sqrt (m : ℝ) *
            (Real.sqrt (m : ℝ) + Real.sqrt ((m : ℝ) - 1))) := by
        have hrat : (Real.sqrt (m : ℝ) - Real.sqrt ((m : ℝ) - 1)) *
            (Real.sqrt (m : ℝ) + Real.sqrt ((m : ℝ) - 1)) = 1 := by
          have hs1 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
          have hs2 : Real.sqrt ((m : ℝ) - 1) ^ 2 = (m : ℝ) - 1 := Real.sq_sqrt hm1_pos.le
          nlinarith
        have hsum_pos : 0 < Real.sqrt (m : ℝ) + Real.sqrt ((m : ℝ) - 1) := by positivity
        field_simp [hsm_pos.ne', hsm1_pos.ne', hsum_pos.ne']
        linarith
      rw [hsub]
      apply one_div_le_one_div_of_le
      · positivity
      · have hle_s : Real.sqrt ((m : ℝ) - 1) ≤ Real.sqrt (m : ℝ) :=
          Real.sqrt_le_sqrt (by linarith)
        have hs_sq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
          Real.mul_self_sqrt hm_pos.le
        have h1 : Real.sqrt ((m : ℝ) - 1) * Real.sqrt (m : ℝ) ≤ (m : ℝ) := by nlinarith
        have h2 : Real.sqrt (m : ℝ) + Real.sqrt ((m : ℝ) - 1) ≤ 2 * Real.sqrt (m : ℝ) := by linarith
        calc Real.sqrt ((m : ℝ) - 1) * Real.sqrt (m : ℝ) *
              (Real.sqrt (m : ℝ) + Real.sqrt ((m : ℝ) - 1))
            ≤ (m : ℝ) * (2 * Real.sqrt (m : ℝ)) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = 2 * (m : ℝ) * Real.sqrt (m : ℝ) := by ring
    have hmul := mul_le_mul_of_nonneg_left hdiff (by norm_num : (0 : ℝ) ≤ 8)
    have heq : 8 * (1 / (2 * (m : ℝ) * Real.sqrt (m : ℝ))) =
        4 / ((m : ℝ) * Real.sqrt (m : ℝ)) := by ring
    linarith
  have htele : ∀ k : ℕ, 1 ≤ k →
      ∑ m ∈ Finset.Icc 2 k, (1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt (m : ℝ)) =
        1 - 1 / Real.sqrt (k : ℝ) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1), ih]
      push_cast; ring_nf
  calc ∑ m ∈ Finset.Icc 2 n, Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1))
      ≤ ∑ m ∈ Finset.Icc 2 n, 8 * (1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt (m : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = 8 * ∑ m ∈ Finset.Icc 2 n, (1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt (m : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ 8 * 1 := by
        rcases le_or_gt 1 n with hn | hn
        · rw [htele n hn]
          have : 0 ≤ 1 / Real.sqrt (n : ℝ) := by positivity
          linarith
        · have hn0 : n = 0 := by omega
          subst hn0; simp
    _ = 8 := by norm_num

/-! ### Mertens' First Theorem -/

private lemma geom_tail_le {p : ℕ} (hp : 2 ≤ p) (K : ℕ) :
    ∑ k ∈ Finset.Icc 2 K, (1 : ℝ) / (p : ℝ) ^ k ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  rcases lt_or_ge K 2 with hK | hK
  · have : Finset.Icc 2 K = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this]; simp; positivity
  · have hsum_eq : ∑ k ∈ Finset.Icc 2 K, (1 : ℝ) / (p : ℝ) ^ k =
        (1 / (p : ℝ) ^ 2) * ∑ j ∈ Finset.range (K - 1), ((1 : ℝ) / (p : ℝ)) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (· - 2) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · intro a ha b hb h; rw [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at h; omega
      · intro j hj; rw [Finset.mem_coe, Finset.mem_range] at hj
        exact ⟨j + 2, by rw [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have : k = 2 + (k - 2) := by omega
        conv_lhs => rw [this]
        rw [pow_add, one_div_pow]
        ring
    rw [hsum_eq]
    have hgeom : ∑ j ∈ Finset.range (K - 1), ((1 : ℝ) / (p : ℝ)) ^ j ≤
        (p : ℝ) / ((p : ℝ) - 1) := by
      have hne : (1 : ℝ) / (p : ℝ) ≠ 1 := by
        have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
        exact (div_lt_one hp_pos).mpr this |>.ne
      rw [geom_sum_eq hne]
      have hneg : 1 - ((1 : ℝ) / (p : ℝ)) ^ (K - 1) ≤ 1 := by
        have : 0 ≤ ((1 : ℝ) / (p : ℝ)) ^ (K - 1) := by positivity
        linarith
      have hdenom : 1 - (1 : ℝ) / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) := by field_simp
      rw [show (((1 : ℝ) / (p : ℝ)) ^ (K - 1) - 1) / ((1 : ℝ) / (p : ℝ) - 1) =
          (1 - ((1 : ℝ) / (p : ℝ)) ^ (K - 1)) / (1 - (1 : ℝ) / (p : ℝ)) by
          rw [show (1 : ℝ) / (p : ℝ) - 1 = -(1 - (1 : ℝ) / (p : ℝ)) by ring, div_neg]; ring, hdenom]
      calc (1 - ((1 : ℝ) / (p : ℝ)) ^ (K - 1)) / (((p : ℝ) - 1) / (p : ℝ))
          ≤ 1 / (((p : ℝ) - 1) / (p : ℝ)) :=
            div_le_div_of_nonneg_right hneg (div_pos hp1_pos hp_pos).le
        _ = (p : ℝ) / ((p : ℝ) - 1) := by field_simp
    calc (1 / (p : ℝ) ^ 2) * ∑ j ∈ Finset.range (K - 1), ((1 : ℝ) / (p : ℝ)) ^ j
        ≤ (1 / (p : ℝ) ^ 2) * ((p : ℝ) / ((p : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by field_simp

private lemma log_factorial_eq_sum_primes (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE n,
        ((∑ k ∈ Finset.Icc 1 (p.log n), n / p ^ k : ℕ) : ℝ) * Real.log (p : ℝ) := by
  have hfac_ne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hprod : n.factorial =
      ∏ p ∈ n.factorial.primeFactors, p ^ n.factorial.factorization p :=
    (Nat.prod_factorization_pow_eq_self hfac_ne).symm
  have hsupp : n.factorial.primeFactors = Nat.primesLE n := by
    ext p
    constructor
    · intro hp
      obtain ⟨hpr, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
      exact Nat.mem_primesLE.mpr ⟨(Nat.Prime.dvd_factorial hpr).mp hdvd, hpr⟩
    · intro hp
      obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
      exact Nat.mem_primeFactors.mpr ⟨hpr, (Nat.Prime.dvd_factorial hpr).mpr hle, hfac_ne⟩
  conv_lhs => rw [hprod, hsupp]
  rw [Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hp_pr : p.Prime := (Nat.mem_primesLE.mp hp).2
    have : Fact p.Prime := ⟨hp_pr⟩
    rw [Nat.cast_pow, Real.log_pow]
    congr 1
    have hval : n.factorial.factorization p = ∑ k ∈ Finset.Icc 1 (p.log n), n / p ^ k := by
      rw [Nat.factorization_def n.factorial hp_pr,
        multiplicity_factorial (Nat.lt_succ_of_le le_rfl)]
      rw [show Finset.Ico 1 (p.log n + 1) = Finset.Icc 1 (p.log n) from rfl]
    exact_mod_cast hval
  · intro p hp
    have hp_pr : p.Prime := (Nat.mem_primesLE.mp hp).2
    exact_mod_cast pow_ne_zero _ hp_pr.ne_zero

theorem mertens_first_upper (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (n : ℝ) + 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1 : ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) ≤
      Real.log (n.factorial : ℝ) := by
    rw [log_factorial_eq_sum_primes]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_le : p ≤ n := (Nat.mem_primesLE.mp hp).1
    have hp_pr : p.Prime := (Nat.mem_primesLE.mp hp).2
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hp_pr.one_le)
    refine mul_le_mul_of_nonneg_right ?_ hlogp_nn
    have hlog_pos : 1 ≤ p.log n := Nat.le_log_of_pow_le hp_pr.one_lt (by simpa using hp_le)
    have hmem : 1 ∈ Finset.Icc 1 (p.log n) := Finset.mem_Icc.mpr ⟨le_rfl, hlog_pos⟩
    have hle : n / p ^ 1 ≤ ∑ k ∈ Finset.Icc 1 (p.log n), n / p ^ k :=
      Finset.single_le_sum (f := fun k => n / p ^ k) (fun _ _ => Nat.zero_le _) hmem
    exact_mod_cast (by simpa using hle : n / p ≤ ∑ k ∈ Finset.Icc 1 (p.log n), n / p ^ k)
  have h2 : ∑ p ∈ Nat.primesLE n, ((n : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) ≤
      ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_pr : p.Prime := (Nat.mem_primesLE.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hp_pr.one_le)
    refine mul_le_mul_of_nonneg_right ?_ hlogp_nn
    have hmod : n < (n / p + 1) * p := by
      have := Nat.div_add_mod n p
      have := Nat.mod_lt n hp_pr.pos
      nlinarith
    have hmod_r : (n : ℝ) < (((n / p : ℕ) : ℝ) + 1) * (p : ℝ) := by exact_mod_cast hmod
    have := (div_lt_iff₀ hp_pos).mpr hmod_r
    linarith
  have htheta : ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) ≤ Real.log 4 * (n : ℝ) := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log]
    exact Chebyshev.theta_le_log4_mul_x hn_pos.le
  have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
    have : (4 : ℝ) ≤ Real.exp 2 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
  have hcomb : (n : ℝ) * ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ) ≤
      (n : ℝ) * Real.log (n : ℝ) + 2 * (n : ℝ) := by
    have hexp : ∑ p ∈ Nat.primesLE n, ((n : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) =
        (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ)) -
          ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    have hfac := log_factorial_le n
    nlinarith
  nlinarith

theorem mertens_first_lower (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n : ℝ) - 9 ≤ ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1 : Real.log (n.factorial : ℝ) ≤
      (n : ℝ) * ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ) +
        (n : ℝ) * ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    rw [log_factorial_eq_sum_primes, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_pr : p.Prime := (Nat.mem_primesLE.mp hp).2
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hp_pr.one_le)
    have hcast : ((∑ k ∈ Finset.Icc 1 (p.log n), n / p ^ k : ℕ) : ℝ) ≤
        (n : ℝ) * (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
      push_cast
      have hterm : ∑ k ∈ Finset.Icc 1 (p.log n), ((n / p ^ k : ℕ) : ℝ) ≤
          (n : ℝ) * ∑ k ∈ Finset.Icc 1 (p.log n), (1 : ℝ) / (p : ℝ) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
        have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos hp_pos k
        rw [show (n : ℝ) * (1 / (p : ℝ) ^ k) = (n : ℝ) / (p : ℝ) ^ k by ring, le_div_iff₀ hpk_pos]
        exact_mod_cast Nat.div_mul_le_self n (p ^ k)
      have hsplit : ∑ k ∈ Finset.Icc 1 (p.log n), (1 : ℝ) / (p : ℝ) ^ k ≤
          1 / (p : ℝ) + ∑ k ∈ Finset.Icc 2 (p.log n), (1 : ℝ) / (p : ℝ) ^ k := by
        rcases eq_or_ne (p.log n) 0 with h0 | hne
        · rw [h0]; simp
        · have : Finset.Icc 1 (p.log n) = insert 1 (Finset.Icc 2 (p.log n)) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [this, Finset.sum_insert (by simp)]
          simp
      have htail := geom_tail_le hp_pr.two_le (p.log n)
      exact hterm.trans (mul_le_mul_of_nonneg_left (hsplit.trans (by linarith)) hn_pos.le)
    have hmul := mul_le_mul_of_nonneg_right hcast hlogp_nn
    have heq : (n : ℝ) * (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log (p : ℝ) =
        (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
          (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by ring
    linarith
  have htail_sum : ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 8 := by
    have hsub : Nat.primesLE n ⊆ Finset.Icc 2 n := by
      intro p hp
      have := Nat.mem_primesLE.mp hp
      exact Finset.mem_Icc.mpr ⟨this.2.two_le, this.1⟩
    calc ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
        ≤ ∑ m ∈ Finset.Icc 2 n, Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => ?_
          have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
          have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
          have hm1_nn : 0 ≤ (m : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
            linarith
          exact div_nonneg hlog_nn (mul_nonneg (by positivity) hm1_nn)
      _ ≤ 8 := sum_log_div_mul_pred_le n
  have hfac := log_factorial_ge n
  nlinarith

theorem abs_mertens_first_sub_log_le (n : ℕ) (hn : 1 ≤ n) :
    |(∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ)) - Real.log (n : ℝ)| ≤ 9 := by
  rw [abs_le]
  constructor
  · linarith [mertens_first_lower n hn]
  · linarith [mertens_first_upper n hn]

/-! ### Mertens' Second Theorem via Abel summation -/

private lemma abel_sum_Ioc (A : ℕ → ℝ) (w : ℕ → ℝ) {y z : ℕ} (hyz : y < z) :
    ∑ n ∈ Finset.Ioc y z, (A n - A (n - 1)) * w n =
      A z * w z - A y * w (y + 1) +
        ∑ n ∈ Finset.Ico (y + 1) z, A n * (w n - w (n + 1)) := by
  induction z, hyz using Nat.le_induction with
  | base =>
    rw [show Finset.Ioc y (y + 1) = {y + 1} by ext n; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega]
    rw [show Finset.Ico (y + 1) (y + 1) = ∅ by simp]
    simp; ring
  | succ m hm ih =>
    rw [Finset.sum_Ioc_succ_top (by omega : y ≤ m), ih,
      Finset.sum_Ico_succ_top (by omega : y + 1 ≤ m)]
    simp only [Nat.add_sub_cancel]
    ring

theorem abs_mertens_second_Ioc_le {y z : ℕ} (hy : 2 ≤ y) (hyz : y ≤ z) :
    |(∑ p ∈ (Finset.Ioc y z).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        Real.log (Real.log (z : ℝ) / Real.log (y : ℝ))| ≤
      40 / Real.log (y : ℝ) := by
  have hy_pos : (0 : ℝ) < (y : ℝ) := by positivity
  have hy_gt1 : (1 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 1 < y)
  have hly_pos : 0 < Real.log (y : ℝ) := Real.log_pos hy_gt1
  rcases eq_or_lt_of_le hyz with rfl | hlt
  · simp [hly_pos.ne']; positivity
  · let A : ℕ → ℝ := fun n => ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ)
    let w : ℕ → ℝ := fun n => 1 / Real.log (n : ℝ)
    let E : ℕ → ℝ := fun n => A n - Real.log (n : ℝ)
    have hE : ∀ n, 1 ≤ n → |E n| ≤ 9 := fun n hn => abs_mertens_first_sub_log_le n hn
    have hAdiff : ∀ n ∈ Finset.Ioc y z,
        (A n - A (n - 1)) * w n = if n.Prime then (1 : ℝ) / (n : ℝ) else 0 := by
      intro n hn
      have hn_gt : y < n := (Finset.mem_Ioc.mp hn).1
      have hn2 : 2 ≤ n := by omega
      have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
      have hset : Nat.primesLE n = if n.Prime then insert n (Nat.primesLE (n - 1)) else Nat.primesLE (n - 1) := by
        split_ifs with hp
        · ext q; simp only [Nat.mem_primesLE, Finset.mem_insert]
          constructor
          · rintro ⟨hq, hqp⟩
            rcases eq_or_lt_of_le hq with rfl | hlt'
            · exact Or.inl rfl
            · exact Or.inr ⟨by omega, hqp⟩
          · rintro (rfl | ⟨hq, hqp⟩)
            · exact ⟨le_rfl, hp⟩
            · exact ⟨by omega, hqp⟩
        · ext q; simp only [Nat.mem_primesLE]
          constructor
          · rintro ⟨hq, hqp⟩
            have hne : q ≠ n := fun h => hp (h ▸ hqp)
            exact ⟨by omega, hqp⟩
          · rintro ⟨hq, hqp⟩; exact ⟨by omega, hqp⟩
      have hnotmem : n ∉ Nat.primesLE (n - 1) := by
        intro hmem; have := (Nat.mem_primesLE.mp hmem).1; omega
      dsimp only [A, w]
      rw [hset]
      split_ifs with hp
      · rw [Finset.sum_insert hnotmem]; field_simp [hlog_ne]; ring
      · simp
    have hLHS : ∑ p ∈ (Finset.Ioc y z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
        ∑ n ∈ Finset.Ioc y z, (A n - A (n - 1)) * w n := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun n hn => (hAdiff n hn).symm
    have habel := abel_sum_Ioc A w hlt
    rw [hLHS, habel]
    -- Split A n = log n + E n
    have hA_eq : ∀ n, A n = Real.log (n : ℝ) + E n := fun n => by dsimp only [E]; ring
    have hlog_main : ∑ n ∈ Finset.Ico (y + 1) z, Real.log (n : ℝ) * (w n - w (n + 1)) =
        ∑ n ∈ Finset.Ico (y + 1) z,
          (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) -
        ∑ n ∈ Finset.Ico (y + 1) z,
          ((Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) -
            Real.log (n : ℝ) * (w n - w (n + 1))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ => by ring
    have htele_ll : ∑ n ∈ Finset.Ico (y + 1) z,
        (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) =
        Real.log (Real.log (z : ℝ)) - Real.log (Real.log ((y + 1 : ℕ) : ℝ)) := by
      have haux : ∀ k : ℕ, y + 1 ≤ k →
          ∑ n ∈ Finset.Ico (y + 1) k,
            (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) =
            Real.log (Real.log (k : ℝ)) - Real.log (Real.log ((y + 1 : ℕ) : ℝ)) := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          rw [Finset.sum_Ico_succ_top (by omega : y + 1 ≤ m), ih]; ring
      exact haux z (by omega)
    have hdecomp :
        A z * w z - A y * w (y + 1) +
            ∑ n ∈ Finset.Ico (y + 1) z, A n * (w n - w (n + 1)) -
            Real.log (Real.log (z : ℝ) / Real.log (y : ℝ)) =
          (E z * w z - E y * w (y + 1)) +
          (1 - Real.log (y : ℝ) / Real.log ((y + 1 : ℕ) : ℝ)) +
          (Real.log (Real.log (y : ℝ)) - Real.log (Real.log ((y + 1 : ℕ) : ℝ))) +
          ∑ n ∈ Finset.Ico (y + 1) z, E n * (w n - w (n + 1)) -
          ∑ n ∈ Finset.Ico (y + 1) z,
            ((Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) -
              Real.log (n : ℝ) * (w n - w (n + 1))) := by
      have hlz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
      have hdiv_log : Real.log (Real.log (z : ℝ) / Real.log (y : ℝ)) =
          Real.log (Real.log (z : ℝ)) - Real.log (Real.log (y : ℝ)) :=
        Real.log_div hlz_pos.ne' hly_pos.ne'
      have hsum_split : ∑ n ∈ Finset.Ico (y + 1) z, A n * (w n - w (n + 1)) =
          ∑ n ∈ Finset.Ico (y + 1) z, Real.log (n : ℝ) * (w n - w (n + 1)) +
          ∑ n ∈ Finset.Ico (y + 1) z, E n * (w n - w (n + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ => by rw [hA_eq n]; ring
      rw [hdiv_log, hsum_split, hlog_main, htele_ll, hA_eq z, hA_eq y]
      have hzw : Real.log (z : ℝ) * w z = 1 := by dsimp only [w]; field_simp [hlz_pos.ne']
      rw [show (Real.log (z : ℝ) + E z) * w z = 1 + E z * w z by linarith]
      have hyw : Real.log (y : ℝ) * w (y + 1) =
          Real.log (y : ℝ) / Real.log ((y + 1 : ℕ) : ℝ) := by dsimp only [w]; ring
      rw [show (Real.log (y : ℝ) + E y) * w (y + 1) =
          Real.log (y : ℝ) / Real.log ((y + 1 : ℕ) : ℝ) + E y * w (y + 1) by linarith]
      ring
    rw [hdecomp]
    have hly1_pos : 0 < Real.log ((y + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < y + 1))
    have hly_le_ly1 : Real.log (y : ℝ) ≤ Real.log ((y + 1 : ℕ) : ℝ) :=
      Real.log_le_log hy_pos (by exact_mod_cast Nat.le_succ y)
    have hlz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
    have hly_le_lz : Real.log (y : ℝ) ≤ Real.log (z : ℝ) :=
      Real.log_le_log hy_pos (by exact_mod_cast hlt.le)
    have hly1_le_lz : Real.log ((y + 1 : ℕ) : ℝ) ≤ Real.log (z : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : y + 1 ≤ z))
    -- Term 1: |E z * w z - E y * w (y + 1)| ≤ 18 / log y
    have hB1 : |E z * w z - E y * w (y + 1)| ≤ 18 / Real.log (y : ℝ) := by
      have hwz_le : w z ≤ 1 / Real.log (y : ℝ) := one_div_le_one_div_of_le hly_pos hly_le_lz
      have hwy1_le : w (y + 1) ≤ 1 / Real.log (y : ℝ) := one_div_le_one_div_of_le hly_pos hly_le_ly1
      have hwz_nn : 0 ≤ w z := by dsimp only [w]; positivity
      have hwy1_nn : 0 ≤ w (y + 1) := by dsimp only [w]; positivity
      calc |E z * w z - E y * w (y + 1)|
          ≤ |E z * w z| + |E y * w (y + 1)| := abs_sub _ _
        _ = |E z| * w z + |E y| * w (y + 1) := by
            rw [abs_mul, abs_mul, abs_of_nonneg hwz_nn, abs_of_nonneg hwy1_nn]
        _ ≤ 9 * (1 / Real.log (y : ℝ)) + 9 * (1 / Real.log (y : ℝ)) := by
            gcongr
            · exact hE z (by omega)
            · exact hE y (by omega)
        _ = 18 / Real.log (y : ℝ) := by ring
    -- Term 2: |1 - log y / log (y + 1)| ≤ 1 / log y
    have hlog_step : ∀ n : ℕ, 1 ≤ n →
        Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
      intro n hn
      have hn_p : (0 : ℝ) < (n : ℝ) := by positivity
      rw [← Real.log_div (by positivity) hn_p.ne']
      calc Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ))
          ≤ ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
        _ = 1 / (n : ℝ) := by push_cast; field_simp; ring
    have hB2 : |1 - Real.log (y : ℝ) / Real.log ((y + 1 : ℕ) : ℝ)| ≤ 1 / Real.log (y : ℝ) := by
      have heq : 1 - Real.log (y : ℝ) / Real.log ((y + 1 : ℕ) : ℝ) =
          (Real.log ((y + 1 : ℕ) : ℝ) - Real.log (y : ℝ)) / Real.log ((y + 1 : ℕ) : ℝ) := by
        field_simp [hly1_pos.ne']
      rw [heq, abs_of_nonneg (div_nonneg (by linarith) hly1_pos.le)]
      calc (Real.log ((y + 1 : ℕ) : ℝ) - Real.log (y : ℝ)) / Real.log ((y + 1 : ℕ) : ℝ)
          ≤ (1 / (y : ℝ)) / Real.log (y : ℝ) := by
            exact div_le_div₀ (by positivity) (hlog_step y (by omega)) hly_pos hly_le_ly1
        _ ≤ 1 / Real.log (y : ℝ) := by
            apply div_le_div_of_nonneg_right _ hly_pos.le
            exact div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ y)) hy_pos.le
    -- Term 3: |log(log y) - log(log(y+1))| ≤ 1 / log y
    have hB3 : |Real.log (Real.log (y : ℝ)) - Real.log (Real.log ((y + 1 : ℕ) : ℝ))| ≤
        1 / Real.log (y : ℝ) := by
      have hll_le : Real.log (Real.log (y : ℝ)) ≤ Real.log (Real.log ((y + 1 : ℕ) : ℝ)) :=
        Real.log_le_log hly_pos hly_le_ly1
      rw [abs_of_nonpos (by linarith), neg_sub, ← Real.log_div hly1_pos.ne' hly_pos.ne']
      calc Real.log (Real.log ((y + 1 : ℕ) : ℝ) / Real.log (y : ℝ))
          ≤ Real.log ((y + 1 : ℕ) : ℝ) / Real.log (y : ℝ) - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hly1_pos hly_pos)
        _ = (Real.log ((y + 1 : ℕ) : ℝ) - Real.log (y : ℝ)) / Real.log (y : ℝ) := by
            field_simp [hly_pos.ne']
        _ ≤ (1 / (y : ℝ)) / Real.log (y : ℝ) :=
            div_le_div_of_nonneg_right (hlog_step y (by omega)) hly_pos.le
        _ ≤ 1 / Real.log (y : ℝ) :=
            div_le_div_of_nonneg_right
              (div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ y)) hy_pos.le) hly_pos.le
    -- Term 4: |∑ E n * (w n - w (n + 1))| ≤ 9 / log y
    have hB4 : |∑ n ∈ Finset.Ico (y + 1) z, E n * (w n - w (n + 1))| ≤ 9 / Real.log (y : ℝ) := by
      have htele_w : ∑ n ∈ Finset.Ico (y + 1) z, (w n - w (n + 1)) = w (y + 1) - w z := by
        have haux : ∀ k : ℕ, y + 1 ≤ k →
            ∑ n ∈ Finset.Ico (y + 1) k, (w n - w (n + 1)) = w (y + 1) - w k := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => simp
          | succ m hm ih =>
            rw [Finset.sum_Ico_succ_top (by omega : y + 1 ≤ m), ih]; ring
        exact haux z (by omega)
      calc |∑ n ∈ Finset.Ico (y + 1) z, E n * (w n - w (n + 1))|
          ≤ ∑ n ∈ Finset.Ico (y + 1) z, |E n * (w n - w (n + 1))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Ico (y + 1) z, 9 * (w n - w (n + 1)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn_ge : y + 1 ≤ n := (Finset.mem_Ico.mp hn).1
            have hn_p : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            have hln_pos : 0 < Real.log (n : ℝ) :=
              Real.log_pos (by exact_mod_cast (by omega : 1 < n))
            have hdw_nn : 0 ≤ w n - w (n + 1) := by
              dsimp only [w]
              have := one_div_le_one_div_of_le hln_pos
                (Real.log_le_log hn_p (Nat.cast_le.mpr (Nat.le_succ n)))
              linarith
            rw [abs_mul, abs_of_nonneg hdw_nn]
            exact mul_le_mul_of_nonneg_right (hE n (by omega)) hdw_nn
        _ = 9 * (w (y + 1) - w z) := by rw [← Finset.mul_sum, htele_w]
        _ ≤ 9 * w (y + 1) := by
            have : 0 ≤ w z := by dsimp only [w]; positivity
            linarith
        _ ≤ 9 * (1 / Real.log (y : ℝ)) := by
            gcongr; dsimp only [w]; exact one_div_le_one_div_of_le hly_pos hly_le_ly1
        _ = 9 / Real.log (y : ℝ) := by ring
    -- Term 5: |∑ ((loglog(n+1) - loglog n) - log n * (w n - w (n + 1)))| ≤ 2 / log y
    have hB5 : |∑ n ∈ Finset.Ico (y + 1) z,
        ((Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) -
          Real.log (n : ℝ) * (w n - w (n + 1)))| ≤ 2 / Real.log (y : ℝ) := by
      have hterm5 : ∀ n ∈ Finset.Ico (y + 1) z,
          0 ≤ (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) -
            Real.log (n : ℝ) * (w n - w (n + 1)) ∧
          (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) -
            Real.log (n : ℝ) * (w n - w (n + 1)) ≤
            (1 / Real.log (y : ℝ) ^ 2) * (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
        intro n hn
        have hn_ge : y + 1 ≤ n := (Finset.mem_Ico.mp hn).1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
          linarith
        have hln_pos : 0 < Real.log (n : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        have hln1_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
        have hln_le : Real.log (y : ℝ) ≤ Real.log (n : ℝ) :=
          Real.log_le_log hy_pos (by exact_mod_cast (by omega : y ≤ n))
        set u : ℝ := Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ) - 1
        have hu_nn : 0 ≤ u := by
          dsimp only [u]
          have : 1 ≤ Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ) :=
            (one_le_div hln_pos).mpr (Real.log_le_log hn_pos (by exact_mod_cast Nat.le_succ n))
          linarith
        have h1u : 1 + u = Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ) := by dsimp only [u]; ring
        have hll_eq : Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) =
            Real.log (1 + u) := by
          rw [h1u, Real.log_div hln1_pos.ne' hln_pos.ne']
        have hw_eq : Real.log (n : ℝ) * (w n - w (n + 1)) = u / (1 + u) := by
          dsimp only [w]
          rw [h1u]
          field_simp [hln_pos.ne', hln1_pos.ne']
          dsimp only [u]
          field_simp [hln_pos.ne']
        rw [hll_eq, hw_eq]
        constructor
        · have hlog_ge : u / (1 + u) ≤ Real.log (1 + u) := by
            have := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 + u))
            rw [Real.log_inv] at this
            have : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp [show (1 + u) ≠ 0 by linarith]; ring
            linarith
          linarith
        · have hlog_le : Real.log (1 + u) ≤ u := by
            linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)]
          have hdiff_le : Real.log (1 + u) - u / (1 + u) ≤ u ^ 2 := by
            have : u - u / (1 + u) = u ^ 2 / (1 + u) := by
              field_simp [show (1 + u) ≠ 0 by linarith]; ring
            have h1 : u ^ 2 / (1 + u) ≤ u ^ 2 :=
              div_le_self (sq_nonneg u) (by linarith)
            linarith
          have hu_le : u ≤ 1 / ((n : ℝ) * Real.log (y : ℝ)) := by
            have heq : u = (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log (n : ℝ) := by
              dsimp only [u]; field_simp [hln_pos.ne']
            rw [heq]
            calc (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log (n : ℝ)
                ≤ (1 / (n : ℝ)) / Real.log (y : ℝ) :=
                  div_le_div₀ (by positivity) (hlog_step n (by omega)) hly_pos hln_le
              _ = 1 / ((n : ℝ) * Real.log (y : ℝ)) := by ring
          have hsq : u ^ 2 ≤ 1 / ((n : ℝ) ^ 2 * Real.log (y : ℝ) ^ 2) := by
            have := mul_le_mul hu_le hu_le hu_nn (by positivity)
            calc u ^ 2 = u * u := by ring
              _ ≤ (1 / ((n : ℝ) * Real.log (y : ℝ))) * (1 / ((n : ℝ) * Real.log (y : ℝ))) := this
              _ = 1 / ((n : ℝ) ^ 2 * Real.log (y : ℝ) ^ 2) := by ring
          have hinv_le : 1 / (n : ℝ) ^ 2 ≤ 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) := by
            have : 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
              field_simp [hn_pos.ne', hn1_pos.ne']; ring
            rw [this]
            exact one_div_le_one_div_of_le (mul_pos hn_pos hn1_pos) (by nlinarith)
          have := mul_le_mul_of_nonneg_left hinv_le (by positivity : 0 ≤ 1 / Real.log (y : ℝ) ^ 2)
          calc Real.log (1 + u) - u / (1 + u)
              ≤ u ^ 2 := hdiff_le
            _ ≤ 1 / ((n : ℝ) ^ 2 * Real.log (y : ℝ) ^ 2) := hsq
            _ = (1 / Real.log (y : ℝ) ^ 2) * (1 / (n : ℝ) ^ 2) := by ring
            _ ≤ (1 / Real.log (y : ℝ) ^ 2) * (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := this
      have htele_inv : ∑ n ∈ Finset.Ico (y + 1) z, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
          1 / (y : ℝ) - 1 / ((z : ℝ) - 1) := by
        have haux : ∀ k : ℕ, y + 1 ≤ k →
            ∑ n ∈ Finset.Ico (y + 1) k, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
            1 / (y : ℝ) - 1 / ((k : ℝ) - 1) := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => simp
          | succ m hm ih =>
            rw [Finset.sum_Ico_succ_top (by omega : y + 1 ≤ m), ih]
            push_cast; ring
        exact haux z (by omega)
      have hnn : 0 ≤ ∑ n ∈ Finset.Ico (y + 1) z,
          ((Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) -
            Real.log (n : ℝ) * (w n - w (n + 1))) :=
        Finset.sum_nonneg fun n hn => (hterm5 n hn).1
      rw [abs_of_nonneg hnn]
      calc ∑ n ∈ Finset.Ico (y + 1) z,
              ((Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) -
                Real.log (n : ℝ) * (w n - w (n + 1)))
          ≤ ∑ n ∈ Finset.Ico (y + 1) z,
              (1 / Real.log (y : ℝ) ^ 2) * (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) :=
            Finset.sum_le_sum fun n hn => (hterm5 n hn).2
        _ = (1 / Real.log (y : ℝ) ^ 2) * (1 / (y : ℝ) - 1 / ((z : ℝ) - 1)) := by
            rw [← Finset.mul_sum, htele_inv]
        _ ≤ (1 / Real.log (y : ℝ) ^ 2) * (1 / (y : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have : (0 : ℝ) < (z : ℝ) - 1 := by
              have : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 2 ≤ z)
              linarith
            have : 0 ≤ 1 / ((z : ℝ) - 1) := by positivity
            linarith
        _ = 1 / ((y : ℝ) * Real.log (y : ℝ) ^ 2) := by ring
        _ ≤ 2 / Real.log (y : ℝ) := by
            rw [div_le_div_iff₀ (mul_pos hy_pos (sq_pos_of_pos hly_pos)) hly_pos]
            have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
            have hly_ge : (1 / 2 : ℝ) ≤ Real.log (y : ℝ) :=
              hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hy))
            have hy_ge2 : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
            nlinarith
    have htri := calc
      |(E z * w z - E y * w (y + 1)) +
        (1 - Real.log (y : ℝ) / Real.log ((y + 1 : ℕ) : ℝ)) +
        (Real.log (Real.log (y : ℝ)) - Real.log (Real.log ((y + 1 : ℕ) : ℝ))) +
        ∑ n ∈ Finset.Ico (y + 1) z, E n * (w n - w (n + 1)) -
        ∑ n ∈ Finset.Ico (y + 1) z,
          ((Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) -
            Real.log (n : ℝ) * (w n - w (n + 1)))|
        ≤ |(E z * w z - E y * w (y + 1))| +
          |(1 - Real.log (y : ℝ) / Real.log ((y + 1 : ℕ) : ℝ))| +
          |(Real.log (Real.log (y : ℝ)) - Real.log (Real.log ((y + 1 : ℕ) : ℝ)))| +
          |∑ n ∈ Finset.Ico (y + 1) z, E n * (w n - w (n + 1))| +
          |∑ n ∈ Finset.Ico (y + 1) z,
            ((Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) -
              Real.log (n : ℝ) * (w n - w (n + 1)))| := by
            linarith [abs_sub ((E z * w z - E y * w (y + 1)) +
                (1 - Real.log (y : ℝ) / Real.log ((y + 1 : ℕ) : ℝ)) +
                (Real.log (Real.log (y : ℝ)) - Real.log (Real.log ((y + 1 : ℕ) : ℝ))) +
                ∑ n ∈ Finset.Ico (y + 1) z, E n * (w n - w (n + 1)))
              (∑ n ∈ Finset.Ico (y + 1) z,
                ((Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) -
                  Real.log (n : ℝ) * (w n - w (n + 1)))),
              abs_add_le ((E z * w z - E y * w (y + 1)) +
                (1 - Real.log (y : ℝ) / Real.log ((y + 1 : ℕ) : ℝ)) +
                (Real.log (Real.log (y : ℝ)) - Real.log (Real.log ((y + 1 : ℕ) : ℝ))))
              (∑ n ∈ Finset.Ico (y + 1) z, E n * (w n - w (n + 1))),
              abs_add_le ((E z * w z - E y * w (y + 1)) +
                (1 - Real.log (y : ℝ) / Real.log ((y + 1 : ℕ) : ℝ)))
              (Real.log (Real.log (y : ℝ)) - Real.log (Real.log ((y + 1 : ℕ) : ℝ))),
              abs_add_le (E z * w z - E y * w (y + 1))
              (1 - Real.log (y : ℝ) / Real.log ((y + 1 : ℕ) : ℝ))]
      _ ≤ 18 / Real.log (y : ℝ) + 1 / Real.log (y : ℝ) + 1 / Real.log (y : ℝ) +
          9 / Real.log (y : ℝ) + 2 / Real.log (y : ℝ) := by linarith
      _ = 31 / Real.log (y : ℝ) := by ring
      _ ≤ 40 / Real.log (y : ℝ) := by gcongr; norm_num
    exact htri

/-! ### Corollaries for Brun's sieve and Romanoff's lemma -/

theorem one_sub_ge_exp_neg_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 - x ≠ 0 := by linarith
  have hpos : 0 < 1 - x := by linarith
  rw [← Real.le_log_iff_exp_le hpos]
  have := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at this
  have h2 : (1 - x)⁻¹ - 1 ≤ 2 * x := by
    rw [show (1 - x)⁻¹ - 1 = x / (1 - x) by field_simp [h1]; ring]
    rw [div_le_iff₀ hpos]
    nlinarith
  linarith

theorem prod_one_sub_inv_prime_ge {W z : ℕ} (hW : 2 ≤ W) (hWz : W ≤ z) :
    Real.exp (-80 / Real.log (W : ℝ)) * (Real.log (W : ℝ) / Real.log (z : ℝ)) ≤
      ∏ p ∈ (Finset.Ioc W z).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ)) := by
  have hW_pos : (0 : ℝ) < (W : ℝ) := by positivity
  have hlW_pos : 0 < Real.log (W : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < W))
  have hlz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hm := (abs_le.mp (abs_mertens_second_Ioc_le hW hWz)).2
  have hlog_bound : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → Real.exp (-x - 2 * x ^ 2) ≤ 1 - x := by
    intro x hx0 hx1
    have hpos : 0 < 1 - x := by linarith
    rw [← Real.le_log_iff_exp_le hpos]
    have := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at this
    have h2 : (1 - x)⁻¹ - 1 ≤ x + 2 * x ^ 2 := by
      rw [show (1 - x)⁻¹ - 1 = x / (1 - x) by field_simp [hpos.ne']; ring, div_le_iff₀ hpos]
      nlinarith
    linarith
  have htele_sq : ∑ p ∈ (Finset.Ioc W z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / (W : ℝ) := by
    have hsub : (Finset.Ioc W z).filter Nat.Prime ⊆ Finset.Ioc W z := Finset.filter_subset _ _
    have h1 : ∑ p ∈ (Finset.Ioc W z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤
        ∑ n ∈ Finset.Ioc W z, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
      calc ∑ p ∈ (Finset.Ioc W z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2
          ≤ ∑ n ∈ Finset.Ioc W z, (1 : ℝ) / (n : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ ∑ n ∈ Finset.Ioc W z, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn_gt : W < n := (Finset.mem_Ioc.mp hn).1
            have hn_p : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            have hn1_p : (0 : ℝ) < (n : ℝ) - 1 := by
              have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
              linarith
            rw [show 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / ((n : ℝ) * ((n : ℝ) - 1)) by
              field_simp [hn_p.ne', hn1_p.ne']; ring]
            exact one_div_le_one_div_of_le (mul_pos hn_p hn1_p) (by nlinarith)
    have h2 : ∑ n ∈ Finset.Ioc W z, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
        1 / (W : ℝ) - 1 / (z : ℝ) := by
      have haux : ∀ k : ℕ, W ≤ k →
          ∑ n ∈ Finset.Ioc W k, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
            1 / (W : ℝ) - 1 / (k : ℝ) := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => simp
        | succ m hWm ih =>
          rw [Finset.sum_Ioc_succ_top hWm, ih]; push_cast; ring
      exact haux z hWz
    have : 0 ≤ 1 / (z : ℝ) := by positivity
    linarith
  have hprod_tight : Real.exp (-(∑ p ∈ (Finset.Ioc W z).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
      2 * ∑ p ∈ (Finset.Ioc W z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2) ≤
      ∏ p ∈ (Finset.Ioc W z).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ)) := by
    rw [show -(∑ p ∈ (Finset.Ioc W z).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        2 * ∑ p ∈ (Finset.Ioc W z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 =
        ∑ p ∈ (Finset.Ioc W z).filter Nat.Prime, (-(1 / (p : ℝ)) - 2 * (1 / (p : ℝ)) ^ 2) by
      rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ => by ring, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun p hp => ?_
    have hp_gt : W < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 2 ≤ p)
    exact hlog_bound (1 / (p : ℝ)) (by positivity) (by rw [div_le_iff₀ (by linarith)]; linarith)
  have hW_log : 2 / (W : ℝ) ≤ 40 / Real.log (W : ℝ) := by
    have : Real.log (W : ℝ) ≤ (W : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hW_pos]
    rw [div_le_div_iff₀ hW_pos hlW_pos]; nlinarith
  have hlog_eq : Real.exp (-Real.log (Real.log (z : ℝ) / Real.log (W : ℝ))) =
      Real.log (W : ℝ) / Real.log (z : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (div_pos hlz_pos hlW_pos), inv_div]
  calc Real.exp (-80 / Real.log (W : ℝ)) * (Real.log (W : ℝ) / Real.log (z : ℝ))
      = Real.exp (-80 / Real.log (W : ℝ) - Real.log (Real.log (z : ℝ) / Real.log (W : ℝ))) := by
        rw [← hlog_eq, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(∑ p ∈ (Finset.Ioc W z).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
          2 * ∑ p ∈ (Finset.Ioc W z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2) := by
        apply Real.exp_le_exp.mpr
        have h2sq : 2 * ∑ p ∈ (Finset.Ioc W z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤
            2 / (W : ℝ) := by
          calc 2 * ∑ p ∈ (Finset.Ioc W z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2
              ≤ 2 * (1 / (W : ℝ)) := mul_le_mul_of_nonneg_left htele_sq (by norm_num)
            _ = 2 / (W : ℝ) := by ring
        rw [show (-80 : ℝ) / Real.log (W : ℝ) = -(40 / Real.log (W : ℝ)) - 40 / Real.log (W : ℝ) by ring]
        linarith
    _ ≤ ∏ p ∈ (Finset.Ioc W z).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ)) := hprod_tight

theorem sum_two_div_prime_Ioc_le {y z : ℕ} (hy : 2 ≤ y) (hyz : y ≤ z)
    (hsq : Real.log (z : ℝ) ≤ 2 * Real.log (y : ℝ)) (hW : 40 ≤ Real.log (y : ℝ)) :
    ∑ p ∈ (Finset.Ioc y z).filter Nat.Prime, (2 : ℝ) / (p : ℝ) ≤ 4 := by
  have hlW_pos : 0 < Real.log (y : ℝ) := by linarith
  have hm := (abs_le.mp (abs_mertens_second_Ioc_le hy hyz)).2
  have hlog2 : Real.log (Real.log (z : ℝ) / Real.log (y : ℝ)) ≤ 1 := by
    have hlz_pos : 0 < Real.log (z : ℝ) :=
      hlW_pos.trans_le (Real.log_le_log (by positivity) (by exact_mod_cast hyz))
    have hratio : Real.log (z : ℝ) / Real.log (y : ℝ) ≤ 2 := (div_le_iff₀ hlW_pos).mpr hsq
    calc Real.log (Real.log (z : ℝ) / Real.log (y : ℝ))
        ≤ Real.log 2 := Real.log_le_log (div_pos hlz_pos hlW_pos) hratio
      _ ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h40 : 40 / Real.log (y : ℝ) ≤ 1 := (div_le_one hlW_pos).mpr hW
  have : ∑ p ∈ (Finset.Ioc y z).filter Nat.Prime, (2 : ℝ) / (p : ℝ) =
      2 * ∑ p ∈ (Finset.Ioc y z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  linarith

theorem nat_div_totient_le {n : ℕ} (hn : 3 ≤ n) :
    (n : ℝ) / (n.totient : ℝ) ≤ Real.exp 65 * (Real.log (Real.log (n : ℝ) + 3) + 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have htot_pos : (0 : ℝ) < (n.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hprod_eq : (n : ℝ) / (n.totient : ℝ) =
      ∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
    have htot := Nat.totient_eq_mul_prod_factors n
    have htot_r : (n.totient : ℝ) =
        (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
      have hrat := congrArg (fun q : ℚ => (q : ℝ)) htot
      simpa [Nat.cast_mul, Nat.cast_prod, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
        Rat.cast_div, Rat.cast_natCast] using hrat
    rw [htot_r]
    have hne : ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
      have : (1 : ℝ) / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith
    have hinv : (∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ)))⁻¹ =
        ∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hp0, hp1]; ring
    rw [show (n : ℝ) / ((n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ))) =
        (∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ)))⁻¹ by field_simp [hn_pos.ne', hne], hinv]
  rw [hprod_eq]
  set L : ℕ := ⌈Real.log (n : ℝ)⌉₊ + 2
  have hL_ge3 : 3 ≤ L := by
    have : 1 ≤ ⌈Real.log (n : ℝ)⌉₊ := Nat.one_le_iff_ne_zero.mpr <| by
      intro h0
      have hle : Real.log (n : ℝ) ≤ 0 := Nat.ceil_eq_zero.mp h0
      have hgt : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      linarith
    omega
  have hL_le : (L : ℝ) ≤ Real.log (n : ℝ) + 3 := by
    have := Nat.ceil_lt_add_one (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n))
    push_cast [L]; linarith
  have hL_ge_log : Real.log (n : ℝ) ≤ (L : ℝ) := by
    have := Nat.le_ceil (Real.log (n : ℝ)); push_cast [L]; linarith
  let S_lo := n.primeFactors.filter (· ≤ L)
  let S_hi := n.primeFactors.filter (fun p => L < p)
  have hsplit : ∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) - 1)) =
      (∏ p ∈ S_lo, (1 + (1 : ℝ) / ((p : ℝ) - 1))) *
      (∏ p ∈ S_hi, (1 + (1 : ℝ) / ((p : ℝ) - 1))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors (· ≤ L)]
    congr 1
    exact Finset.prod_congr (by ext p; simp [S_hi, not_le]) fun _ _ => rfl
  rw [hsplit]
  -- High primes bound: ≤ exp 1
  have hhi : ∏ p ∈ S_hi, (1 + (1 : ℝ) / ((p : ℝ) - 1)) ≤ Real.exp 1 := by
    have hcard : S_hi.card ≤ L := by
      have hprod_dvd : ∏ p ∈ S_hi, p ∣ n := by
        refine Finset.prod_primes_dvd n (fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.prime) ?_
        exact fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).2.1
      have hle_n : ∏ p ∈ S_hi, p ≤ n := Nat.le_of_dvd (by omega) hprod_dvd
      have hpow_le : L ^ S_hi.card ≤ ∏ p ∈ S_hi, p := by
        calc L ^ S_hi.card = ∏ _p ∈ S_hi, L := by simp
          _ ≤ ∏ p ∈ S_hi, p := Finset.prod_le_prod fun p hp => (Finset.mem_filter.mp hp).2.le
      have hr : (S_hi.card : ℝ) * Real.log (L : ℝ) ≤ Real.log (n : ℝ) := by
        have hpos : (0 : ℝ) < ((L ^ S_hi.card : ℕ) : ℝ) := by positivity
        calc (S_hi.card : ℝ) * Real.log (L : ℝ)
            = Real.log (((L ^ S_hi.card : ℕ) : ℝ)) := by push_cast; rw [Real.log_pow]
          _ ≤ Real.log (n : ℝ) := Real.log_le_log hpos (by exact_mod_cast hpow_le.trans hle_n)
      have hlogL_ge1 : (1 : ℝ) ≤ Real.log (L : ℝ) := by
        have he_le3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        exact (Real.le_log_iff_exp_le (by positivity)).mpr
          (he_le3.trans (by exact_mod_cast hL_ge3))
      have hcard_r : (S_hi.card : ℝ) ≤ (L : ℝ) := by nlinarith
      exact_mod_cast hcard_r
    calc ∏ p ∈ S_hi, (1 + (1 : ℝ) / ((p : ℝ) - 1))
        ≤ ∏ _p ∈ S_hi, Real.exp (1 / (L : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun p hp => by
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.two_le
            have : 0 ≤ (1 : ℝ) / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
            linarith) fun p hp => ?_
          have hp_gt : L < p := (Finset.mem_filter.mp hp).2
          have h1 : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 / (L : ℝ) :=
            one_div_le_one_div_of_le (by positivity) (by
              have : (L : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp_gt
              linarith)
          have h2 : 1 + (1 : ℝ) / (L : ℝ) ≤ Real.exp (1 / (L : ℝ)) := by
            linarith [Real.add_one_le_exp (1 / (L : ℝ))]
          linarith
      _ = Real.exp ((S_hi.card : ℝ) * (1 / (L : ℝ))) := by
          rw [Finset.prod_const, ← Real.exp_nat_mul]
      _ ≤ Real.exp 1 := by
          apply Real.exp_le_exp.mpr
          have hL_p : (0 : ℝ) < (L : ℝ) := by positivity
          have : (S_hi.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast hcard
          rw [show (S_hi.card : ℝ) * (1 / (L : ℝ)) = (S_hi.card : ℝ) / (L : ℝ) by ring]
          exact (div_le_one hL_p).mpr this
  -- Low primes bound: ≤ exp 61 * (log (log n + 3) + 1)
  have hlo : ∏ p ∈ S_lo, (1 + (1 : ℝ) / ((p : ℝ) - 1)) ≤
      Real.exp 61 * (Real.log (Real.log (n : ℝ) + 3) + 1) := by
    let S_lo' := S_lo.erase 2
    have h2_bound : ∏ p ∈ S_lo, (1 + (1 : ℝ) / ((p : ℝ) - 1)) ≤
        2 * ∏ p ∈ S_lo', (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
      by_cases h2 : 2 ∈ S_lo
      · rw [← Finset.mul_prod_erase S_lo _ h2]
        have hnn : 0 ≤ ∏ p ∈ S_lo', (1 + (1 : ℝ) / ((p : ℝ) - 1)) :=
          Finset.prod_nonneg fun p hp => by
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast (Nat.mem_primeFactors.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).1).1.two_le
            have : 0 ≤ (1 : ℝ) / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
            linarith
        norm_num
        linarith
      · rw [show S_lo' = S_lo from Finset.erase_eq_of_notMem h2]
        have hnn : 0 ≤ ∏ p ∈ S_lo, (1 + (1 : ℝ) / ((p : ℝ) - 1)) :=
          Finset.prod_nonneg fun p hp => by
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.two_le
            have : 0 ≤ (1 : ℝ) / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
            linarith
        linarith
    have hsub_Ioc : S_lo' ⊆ (Finset.Ioc 2 L).filter Nat.Prime := by
      intro p hp
      have hne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
      have hmem := Finset.mem_filter.mp (Finset.mem_erase.mp hp).2
      have hpr := (Nat.mem_primeFactors.mp hmem.1).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by have := hpr.two_le; omega, hmem.2⟩, hpr⟩
    have hsq_le : ∑ p ∈ (Finset.Ioc 2 L).filter Nat.Prime, (2 : ℝ) / (p : ℝ) ^ 2 ≤ 1 := by
      have h1 : ∑ p ∈ (Finset.Ioc 2 L).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤
          ∑ m ∈ Finset.Ioc 2 L, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) := by
        calc ∑ p ∈ (Finset.Ioc 2 L).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2
            ≤ ∑ m ∈ Finset.Ioc 2 L, (1 : ℝ) / (m : ℝ) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
          _ ≤ ∑ m ∈ Finset.Ioc 2 L, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) := by
              refine Finset.sum_le_sum fun m hm => ?_
              have hm2 : 2 < m := (Finset.mem_Ioc.mp hm).1
              have hm_p : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
              have hm1_p : (0 : ℝ) < (m : ℝ) - 1 := by
                have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
                linarith
              rw [show 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) = 1 / ((m : ℝ) * ((m : ℝ) - 1)) by
                field_simp [hm_p.ne', hm1_p.ne']; ring]
              exact one_div_le_one_div_of_le (mul_pos hm_p hm1_p) (by nlinarith)
      have htele : ∑ m ∈ Finset.Ioc 2 L, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) =
          1 / 2 - 1 / (L : ℝ) := by
        have haux : ∀ k : ℕ, 2 ≤ k →
            ∑ m ∈ Finset.Ioc 2 k, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) =
            1 / 2 - 1 / (k : ℝ) := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => simp
          | succ m hm ih =>
            rw [Finset.sum_Ioc_succ_top hm, ih]; push_cast; ring
        exact haux L (by omega)
      have : ∑ p ∈ (Finset.Ioc 2 L).filter Nat.Prime, (2 : ℝ) / (p : ℝ) ^ 2 =
          2 * ∑ p ∈ (Finset.Ioc 2 L).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      have hL_nn : 0 ≤ 1 / (L : ℝ) := by positivity
      linarith
    have hprod_clean : ∏ p ∈ S_lo', (1 + (1 : ℝ) / ((p : ℝ) - 1)) ≤
        Real.exp ((∑ p ∈ (Finset.Ioc 2 L).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) + 1) := by
      have hsub_prod : ∏ p ∈ S_lo', (1 + (1 : ℝ) / ((p : ℝ) - 1)) ≤
          ∏ p ∈ (Finset.Ioc 2 L).filter Nat.Prime, (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
        refine Finset.prod_le_prod_of_subset_of_one_le₀ hsub_Ioc (fun p hp => by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (hsub_Ioc hp)).2.two_le
          have : 0 ≤ (1 : ℝ) / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
          linarith) fun p hp _ => by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
          have : 0 ≤ (1 : ℝ) / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
          linarith
      have hexp : ∏ p ∈ (Finset.Ioc 2 L).filter Nat.Prime, (1 + (1 : ℝ) / ((p : ℝ) - 1)) ≤
          Real.exp ((∑ p ∈ (Finset.Ioc 2 L).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
            ∑ p ∈ (Finset.Ioc 2 L).filter Nat.Prime, (2 : ℝ) / (p : ℝ) ^ 2) := by
        rw [← Finset.sum_add_distrib, Real.exp_sum]
        refine Finset.prod_le_prod₀ (fun p hp => by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
          have : 0 ≤ (1 : ℝ) / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
          linarith) fun p hp => ?_
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
        have h1 : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 / (p : ℝ) + 2 / (p : ℝ) ^ 2 := by
          have hp0 : (p : ℝ) ≠ 0 := by linarith
          have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
          rw [show (1 : ℝ) / (p : ℝ) + 2 / (p : ℝ) ^ 2 = ((p : ℝ) + 2) / (p : ℝ) ^ 2 by
            field_simp [hp0]]
          rw [div_le_div_iff₀ (by linarith) (sq_pos_of_pos (by linarith))]
          nlinarith
        linarith [Real.add_one_le_exp (1 / (p : ℝ) + 2 / (p : ℝ) ^ 2)]
      exact hsub_prod.trans (hexp.trans (Real.exp_le_exp.mpr (by linarith)))
    have hm := (abs_le.mp (abs_mertens_second_Ioc_le (y := 2) (z := L) le_rfl (by omega))).2
    have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogL_pos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
    have h40_div : 40 / Real.log (2 : ℝ) ≤ 58 := by
      rw [div_le_iff₀ (by linarith : 0 < Real.log (2 : ℝ))]; linarith
    have hsum_le : ∑ p ∈ (Finset.Ioc 2 L).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        Real.log (Real.log (L : ℝ) / Real.log 2) + 58 := by linarith
    have h2_le_exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hlog_ratio_exp : Real.exp (Real.log (Real.log (L : ℝ) / Real.log 2)) ≤
        2 * (Real.log (Real.log (n : ℝ) + 3) + 1) := by
      rw [Real.exp_log (div_pos hlogL_pos (by linarith))]
      have hlogL_le : Real.log (L : ℝ) ≤ Real.log (Real.log (n : ℝ) + 3) :=
        Real.log_le_log (by positivity) hL_le
      have hinv2 : Real.log (L : ℝ) / Real.log 2 ≤ 2 * Real.log (L : ℝ) := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    have hprod_lo_pos : 0 ≤ Real.log (Real.log (n : ℝ) + 3) + 1 := by
      have : 0 ≤ Real.log (Real.log (n : ℝ) + 3) :=
        Real.log_nonneg (by linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n)])
      linarith
    calc ∏ p ∈ S_lo, (1 + (1 : ℝ) / ((p : ℝ) - 1))
        ≤ 2 * ∏ p ∈ S_lo', (1 + (1 : ℝ) / ((p : ℝ) - 1)) := h2_bound
      _ ≤ 2 * Real.exp ((∑ p ∈ (Finset.Ioc 2 L).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) + 1) :=
          mul_le_mul_of_nonneg_left hprod_clean (by norm_num)
      _ ≤ 2 * Real.exp (Real.log (Real.log (L : ℝ) / Real.log 2) + 59) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      _ = (2 * Real.exp 59) * Real.exp (Real.log (Real.log (L : ℝ) / Real.log 2)) := by
          rw [Real.exp_add]; ring
      _ ≤ (Real.exp 1 * Real.exp 59) * (2 * (Real.log (Real.log (n : ℝ) + 3) + 1)) := by
          have h2e : 2 * Real.exp 59 ≤ Real.exp 1 * Real.exp 59 := by nlinarith [Real.exp_pos 59]
          have hnn : 0 ≤ Real.exp (Real.log (Real.log (L : ℝ) / Real.log 2)) := (Real.exp_pos _).le
          have hnn2 : 0 ≤ Real.exp 1 * Real.exp 59 := by positivity
          exact mul_le_mul h2e hlog_ratio_exp hnn hnn2
      _ = (2 * Real.exp 60) * (Real.log (Real.log (n : ℝ) + 3) + 1) := by
          rw [show Real.exp 1 * Real.exp 59 = Real.exp 60 by rw [← Real.exp_add]; norm_num]; ring
      _ ≤ Real.exp 61 * (Real.log (Real.log (n : ℝ) + 3) + 1) := by
          have : 2 * Real.exp 60 ≤ Real.exp 61 := by
            have := mul_le_mul_of_nonneg_right h2_le_exp (Real.exp_pos 60).le
            rwa [← Real.exp_add, show (1 : ℝ) + 60 = 61 by norm_num] at this
          nlinarith
  have hlo_nn : 0 ≤ ∏ p ∈ S_lo, (1 + (1 : ℝ) / ((p : ℝ) - 1)) :=
    Finset.prod_nonneg fun p hp => by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.two_le
      have : 0 ≤ (1 : ℝ) / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
      linarith
  have hhi_nn : 0 ≤ ∏ p ∈ S_hi, (1 + (1 : ℝ) / ((p : ℝ) - 1)) :=
    Finset.prod_nonneg fun p hp => by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.two_le
      have : 0 ≤ (1 : ℝ) / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
      linarith
  have hprod_le_62 : (∏ p ∈ S_lo, (1 + (1 : ℝ) / ((p : ℝ) - 1))) *
      (∏ p ∈ S_hi, (1 + (1 : ℝ) / ((p : ℝ) - 1))) ≤
      Real.exp 62 * (Real.log (Real.log (n : ℝ) + 3) + 1) := by
    calc (∏ p ∈ S_lo, (1 + (1 : ℝ) / ((p : ℝ) - 1))) *
          (∏ p ∈ S_hi, (1 + (1 : ℝ) / ((p : ℝ) - 1)))
        ≤ (Real.exp 61 * (Real.log (Real.log (n : ℝ) + 3) + 1)) * Real.exp 1 :=
          mul_le_mul hlo hhi hhi_nn (by
            have : 0 ≤ Real.log (Real.log (n : ℝ) + 3) :=
              Real.log_nonneg (by linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n)])
            positivity)
      _ = Real.exp 62 * (Real.log (Real.log (n : ℝ) + 3) + 1) := by
          rw [show Real.exp 61 * (Real.log (Real.log (n : ℝ) + 3) + 1) * Real.exp 1 =
              (Real.exp 61 * Real.exp 1) * (Real.log (Real.log (n : ℝ) + 3) + 1) by ring,
            ← Real.exp_add]
          norm_num
  have h62_65 : Real.exp 62 ≤ Real.exp 65 := Real.exp_le_exp.mpr (by norm_num)
  have hll_nn : 0 ≤ Real.log (Real.log (n : ℝ) + 3) + 1 := by
    have : 0 ≤ Real.log (Real.log (n : ℝ) + 3) :=
      Real.log_nonneg (by linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n)])
    linarith
  exact hprod_le_62.trans (mul_le_mul_of_nonneg_right h62_65 hll_nn)

end JSP000704
