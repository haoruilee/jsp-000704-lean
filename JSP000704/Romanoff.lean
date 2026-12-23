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

public import JSP000704.Mertens
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Elementary Romanoff Tail Estimate for JSP-000704 (Erdős Problem #851)

Proves `romanoff_avg_prod_le`: for every `η > 0`, there exists `W₀ : ℕ` such that for every
`W ≥ W₀`, every `z : ℕ`, and every `K ≥ 1`,
`(∑ h ∈ Finset.Ico 1 K, ∏ p ∈ (Ioc W z).filter (fun p => p.Prime ∧ p ∣ 2 ^ h - 1), (1 + 1 / (p - 1))) / K ≤ 1 + η`.

Proof: dyadic grouping by `2 ^ t ≤ orderOf (2 : ZMod d) < 2 ^ (t + 1)` into the odd product
`M_t = ∏_{j=1}^{2^(t+1)-1} (2^j - 1)`, together with `nat_div_totient_le` from `Mertens.lean` and
the elementary convergent series `∑_t (2 * t + 10) / 2 ^ t`.
-/

@[expose] public section

open Finset Real
open scoped BigOperators Nat

namespace JSP000704

/-- The positive odd modulus `M_t = ∏_{j=1}^{2^(t+1)-1} (2^j - 1)` absorbing all odd integers `d`
with `orderOf (2 : ZMod d) < 2^(t+1)`. -/
def romanoffMod (t : ℕ) : ℕ :=
  ∏ j ∈ Finset.Ico 1 (2 ^ (t + 1)), (2 ^ j - 1)

lemma romanoffMod_pos (t : ℕ) : 0 < romanoffMod t := by
  refine Finset.prod_pos fun j hj => ?_
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  have : 2 ≤ 2 ^ j := by calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
  omega

/-- Helper: `3 ≤ romanoffMod t` for all `t ≥ 1`. -/
lemma three_le_romanoffMod {t : ℕ} (ht : 1 ≤ t) : 3 ≤ romanoffMod t := by
  have hmem : 2 ∈ Finset.Ico 1 (2 ^ (t + 1)) := by
    rw [Finset.mem_Ico]
    constructor
    · norm_num
    · calc 2 < 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hdvd : 2 ^ 2 - 1 ∣ romanoffMod t := Finset.dvd_prod_of_mem _ hmem
  exact Nat.le_of_dvd (romanoffMod_pos t) hdvd

lemma romanoffMod_le_two_pow (t : ℕ) : romanoffMod t ≤ 2 ^ (4 ^ (t + 1)) := by
  have h1 : romanoffMod t ≤ ∏ _j ∈ Finset.Ico 1 (2 ^ (t + 1)), 2 ^ (2 ^ (t + 1)) := by
    refine Finset.prod_le_prod fun j hj => ?_
    have hj_lt : j < 2 ^ (t + 1) := (Finset.mem_Ico.mp hj).2
    exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by norm_num) hj_lt.le)
  have hcard : (Finset.Ico 1 (2 ^ (t + 1))).card ≤ 2 ^ (t + 1) := by simp
  calc romanoffMod t
      ≤ (2 ^ (2 ^ (t + 1))) ^ (Finset.Ico 1 (2 ^ (t + 1))).card := by simpa using h1
    _ ≤ (2 ^ (2 ^ (t + 1))) ^ (2 ^ (t + 1)) :=
        Nat.pow_le_pow_right (Nat.one_le_two_pow) hcard
    _ = 2 ^ (2 ^ (t + 1) * 2 ^ (t + 1)) := (pow_mul 2 _ _).symm
    _ = 2 ^ (4 ^ (t + 1)) := by rw [← mul_pow]; norm_num

/-- Elementary bound `∑_{d ∣ n, Squarefree d} 1 / d.totient = n / n.totient` for `n ≥ 1`. -/
lemma sum_sqfree_dvd_inv_totient {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors.filter Squarefree, (1 : ℝ) / (d.totient : ℝ) =
      (n : ℝ) / (n.totient : ℝ) := by
  have hprod_eq : (n : ℝ) / (n.totient : ℝ) =
      ∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
    have htot := Nat.totient_eq_mul_prod_factors n
    have htot_r : (n.totient : ℝ) =
        (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
      have hrat := congrArg (fun q : ℚ => (q : ℝ)) htot
      simpa [Nat.cast_mul, Nat.cast_prod, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
        Rat.cast_div, Rat.cast_natCast] using hrat
    rw [htot_r]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hne : ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
      have : (1 : ℝ) / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith
    rw [show (n : ℝ) / ((n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ))) =
        (∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ)))⁻¹ by field_simp [hn_pos.ne', hne],
      ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]; ring
  rw [hprod_eq, Finset.prod_one_add]
  -- Expand ∏_{p ∈ n.primeFactors} (1 + 1/(p-1)) over powerset
  symm
  refine Finset.sum_nbij (fun s : Finset ℕ => ∏ p ∈ s, p) ?_ ?_ ?_ ?_
  · intro s hs
    have hsub : s ⊆ n.primeFactors := Finset.mem_powerset.mp hs
    rw [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨Finset.prod_primes_dvd n (fun p hp => (Nat.mem_primeFactors.mp (hsub hp)).1.prime)
      (fun p hp => (Nat.mem_primeFactors.mp (hsub hp)).2.1), hn⟩, ?_⟩
    clear hs
    induction s using Finset.induction with
    | empty => simp
    | @insert a t ha ih =>
      have hpr_a : a.Prime := (Nat.mem_primeFactors.mp (hsub (Finset.mem_insert_self a t))).1
      have hsub_t : t ⊆ n.primeFactors := fun p hp => hsub (Finset.mem_insert_of_mem hp)
      have hcop : Nat.Coprime a (∏ p ∈ t, p) :=
        Nat.Coprime.prod_right fun p hp => by
          have hpr_p : p.Prime := (Nat.mem_primeFactors.mp (hsub_t hp)).1
          exact (Nat.coprime_primes hpr_a hpr_p).mpr (fun heq => ha (heq ▸ hp))
      rw [Finset.prod_insert ha]
      exact (Nat.squarefree_mul hcop).mpr ⟨hpr_a.squarefree, ih hsub_t⟩
  · intro s₁ hs₁ s₂ hs₂ heq
    have hsub₁ := Finset.mem_powerset.mp hs₁
    have hsub₂ := Finset.mem_powerset.mp hs₂
    dsimp only at heq
    have hpf : ∀ s ⊆ n.primeFactors, (∏ p ∈ s, p).primeFactors = s := by
      intro s hsub
      induction s using Finset.induction with
      | empty => simp
      | @insert a t ha ih =>
        have hpr_a : a.Prime := (Nat.mem_primeFactors.mp (hsub (Finset.mem_insert_self a t))).1
        have hsub_t : t ⊆ n.primeFactors := fun p hp => hsub (Finset.mem_insert_of_mem hp)
        have hne_t : ∏ p ∈ t, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp =>
          (Nat.mem_primeFactors.mp (hsub_t hp)).1.ne_zero
        rw [Finset.prod_insert ha, Nat.primeFactors_mul hpr_a.ne_zero hne_t,
          hpr_a.primeFactors, ih hsub_t, Finset.singleton_union]
    rw [← hpf s₁ hsub₁, ← hpf s₂ hsub₂, heq]
  · intro d hd
    have hd_mem := Finset.mem_filter.mp hd
    have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd_mem.1).1
    have hd_sq : Squarefree d := hd_mem.2
    have hsub : d.primeFactors ⊆ n.primeFactors := fun p hp =>
      Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,
        dvd_trans (Nat.mem_primeFactors.mp hp).2.1 hd_dvd, hn⟩
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr hsub, ?_⟩
    exact Nat.prod_primeFactors_of_squarefree hd_sq
  · intro s hs
    have hsub : s ⊆ n.primeFactors := Finset.mem_powerset.mp hs
    have htot_prod : ∀ u : Finset ℕ, (∀ p ∈ u, p.Prime) →
        (∏ p ∈ u, p).totient = ∏ p ∈ u, (p - 1) := by
      intro u hpr
      induction u using Finset.induction with
      | empty => simp
      | @insert a t ha ih =>
        have hpr_a : a.Prime := hpr a (Finset.mem_insert_self a t)
        have hpr_t : ∀ p ∈ t, p.Prime := fun p hp => hpr p (Finset.mem_insert_of_mem hp)
        have hcop : Nat.Coprime a (∏ p ∈ t, p) :=
          Nat.Coprime.prod_right fun p hp =>
            (Nat.coprime_primes hpr_a (hpr_t p hp)).mpr (fun heq => ha (heq ▸ hp))
        rw [Finset.prod_insert ha, Nat.totient_mul hcop, Nat.totient_prime hpr_a, ih hpr_t,
          Finset.prod_insert ha]
    rw [htot_prod s (fun p hp => (Nat.mem_primeFactors.mp (hsub hp)).1), Nat.cast_prod,
      show (1 : ℝ) / ∏ p ∈ s, ((p - 1 : ℕ) : ℝ) =
        ∏ p ∈ s, (1 : ℝ) / ((p - 1 : ℕ) : ℝ) by rw [Finset.prod_div_distrib, Finset.prod_const_one]]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := (Nat.mem_primeFactors.mp (hsub hp)).1.one_le
    rw [Nat.cast_sub hp1, Nat.cast_one]

/-- Exact multiplicative-order divisibility: for odd `d ≥ 1` and `h : ℕ`,
`d ∣ 2^h - 1 ↔ orderOf (2 : ZMod d) ∣ h`. -/
lemma dvd_two_pow_sub_one_iff_orderOf_dvd {d h : ℕ} (_hd : 1 ≤ d) :
    d ∣ 2 ^ h - 1 ↔ orderOf (2 : ZMod d) ∣ h := by
  have hcast : d ∣ 2 ^ h - 1 ↔ (2 : ZMod d) ^ h = 1 := by
    have h1le : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    rw [← Nat.modEq_iff_dvd' h1le]
    rw [← ZMod.natCast_eq_natCast_iff]
    simp [Nat.cast_pow, eq_comm]
  rw [hcast, orderOf_dvd_iff_pow_eq_one]

lemma orderOf_two_pos {d : ℕ} (hodd : Odd d) (hd : 1 ≤ d) :
    0 < orderOf (2 : ZMod d) := by
  have hcop : Nat.Coprime 2 d := Nat.prime_two.coprime_iff_not_dvd.mpr hodd.not_two_dvd_nat
  have hpow : (2 : ZMod d) ^ d.totient = 1 := by
    have hmod : 2 ^ d.totient ≡ 1 [MOD d] := Nat.ModEq.pow_totient hcop
    have := (ZMod.natCast_eq_natCast_iff (2 ^ d.totient) 1 d).mpr hmod
    simpa [Nat.cast_pow] using this
  exact orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨d.totient, Nat.totient_pos.mpr (by omega), hpow⟩)

/-- Count of `h ∈ Ico 1 K` with `d ∣ 2^h - 1` is at most `K / orderOf (2 : ZMod d)`. -/
lemma card_dvd_two_pow_sub_one_le {d K : ℕ} (hodd : Odd d) (hd : 1 ≤ d) :
    (((Finset.Ico 1 K).filter fun h => d ∣ 2 ^ h - 1).card : ℝ) ≤
      (K : ℝ) / (orderOf (2 : ZMod d) : ℝ) := by
  set o := orderOf (2 : ZMod d)
  have ho_pos : 0 < o := orderOf_two_pos hodd hd
  have hcard : ((Finset.Ico 1 K).filter fun h => d ∣ 2 ^ h - 1).card ≤ (K - 1) / o := by
    have hsub : (Finset.Ico 1 K).filter (fun h => d ∣ 2 ^ h - 1) ⊆
        (Finset.Icc 1 ((K - 1) / o)).image (fun m => o * m) := by
      intro h hh
      rw [Finset.mem_filter, Finset.mem_Ico] at hh
      have hdvd : o ∣ h := (dvd_two_pow_sub_one_iff_orderOf_dvd hd).mp hh.2
      obtain ⟨m, rfl⟩ := hdvd
      refine Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · rcases eq_or_ne m 0 with rfl | hm0
        · simp at hh
        · omega
      · exact (Nat.le_div_iff_mul_le ho_pos).mpr (by rw [mul_comm]; omega)
    calc ((Finset.Ico 1 K).filter fun h => d ∣ 2 ^ h - 1).card
        ≤ ((Finset.Icc 1 ((K - 1) / o)).image (fun m => o * m)).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 ((K - 1) / o)).card := Finset.card_image_le
      _ = (K - 1) / o := by simp
  have hle_K : ((K - 1) / o : ℕ) ≤ K / o := Nat.div_le_div_right (Nat.sub_le K 1)
  have hr : ((((Finset.Ico 1 K).filter fun h => d ∣ 2 ^ h - 1).card : ℕ) : ℝ) ≤
      ((K / o : ℕ) : ℝ) := by exact_mod_cast hcard.trans hle_K
  exact hr.trans (by
    rw [le_div_iff₀ (by exact_mod_cast ho_pos)]
    exact_mod_cast Nat.div_mul_le_self K o)

/-- Block bound on `∑_{d odd sqfree, 2^t ≤ ord_d(2) < 2^(t+1)} 1 / (φ(d) * ord_d(2))`. -/
lemma romanoff_block_sum_le {t : ℕ} (ht : 1 ≤ t) (S : Finset ℕ)
    (hS : ∀ d ∈ S, Odd d ∧ Squarefree d ∧ 2 ^ t ≤ orderOf (2 : ZMod d) ∧
      orderOf (2 : ZMod d) < 2 ^ (t + 1)) :
    ∑ d ∈ S, (1 : ℝ) / ((d.totient : ℝ) * (orderOf (2 : ZMod d) : ℝ)) ≤
      Real.exp 65 * (2 * (t : ℝ) + 6) / (2 : ℝ) ^ t := by
  set M := romanoffMod t
  have hM_ge3 : 3 ≤ M := three_le_romanoffMod ht
  have hM_ne : M ≠ 0 := by omega
  have hsub : S ⊆ M.divisors.filter Squarefree := by
    intro d hd
    obtain ⟨hodd, hsq, hlo, hhi⟩ := hS d hd
    rw [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨?_, hM_ne⟩, hsq⟩
    set o := orderOf (2 : ZMod d)
    have ho_pos : 0 < o := by have := Nat.one_le_two_pow (n := t); omega
    have hmem : o ∈ Finset.Ico 1 (2 ^ (t + 1)) := Finset.mem_Ico.mpr ⟨ho_pos, hhi⟩
    have hd1 : d ∣ 2 ^ o - 1 :=
      (dvd_two_pow_sub_one_iff_orderOf_dvd (Nat.pos_of_ne_zero fun hd0 => by
        rw [hd0] at hodd; exact Nat.not_odd_zero hodd)).mpr dvd_rfl
    exact dvd_trans hd1 (Finset.dvd_prod_of_mem _ hmem)
  have h1 : ∑ d ∈ S, (1 : ℝ) / ((d.totient : ℝ) * (orderOf (2 : ZMod d) : ℝ)) ≤
      (1 / (2 : ℝ) ^ t) * ∑ d ∈ M.divisors.filter Squarefree, (1 : ℝ) / (d.totient : ℝ) := by
    calc ∑ d ∈ S, (1 : ℝ) / ((d.totient : ℝ) * (orderOf (2 : ZMod d) : ℝ))
        ≤ ∑ d ∈ S, (1 / (2 : ℝ) ^ t) * ((1 : ℝ) / (d.totient : ℝ)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          obtain ⟨hodd, _, hlo, _⟩ := hS d hd
          have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 => by
            rw [hd0] at hodd; exact Nat.not_odd_zero hodd
          have htot_pos : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd_pos
          have ho_ge : (2 : ℝ) ^ t ≤ (orderOf (2 : ZMod d) : ℝ) := by exact_mod_cast hlo
          rw [show (1 / (2 : ℝ) ^ t) * ((1 : ℝ) / (d.totient : ℝ)) =
              1 / ((d.totient : ℝ) * (2 : ℝ) ^ t) by ring]
          exact one_div_le_one_div_of_le (mul_pos htot_pos (by positivity))
            (mul_le_mul_of_nonneg_left ho_ge htot_pos.le)
      _ = (1 / (2 : ℝ) ^ t) * ∑ d ∈ S, (1 : ℝ) / (d.totient : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (1 / (2 : ℝ) ^ t) * ∑ d ∈ M.divisors.filter Squarefree, (1 : ℝ) / (d.totient : ℝ) := by
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by positivity)
  rw [sum_sqfree_dvd_inv_totient hM_ne] at h1
  have hphi := nat_div_totient_le hM_ge3
  have hlogM : Real.log (M : ℝ) ≤ (4 : ℝ) ^ (t + 1) := by
    have hM_le : (M : ℝ) ≤ (2 : ℝ) ^ (4 ^ (t + 1)) := by exact_mod_cast romanoffMod_le_two_pow t
    calc Real.log (M : ℝ)
        ≤ Real.log ((2 : ℝ) ^ (4 ^ (t + 1))) := Real.log_le_log (by positivity) hM_le
      _ = (4 ^ (t + 1) : ℕ) * Real.log 2 := by rw [Real.log_pow]
      _ ≤ (4 : ℝ) ^ (t + 1) * 1 := by
          push_cast; exact mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (by positivity)
      _ = (4 : ℝ) ^ (t + 1) := mul_one _
  have hllM : Real.log (Real.log (M : ℝ) + 3) + 1 ≤ 2 * (t : ℝ) + 6 := by
    have h4_le : Real.log (M : ℝ) + 3 ≤ Real.exp (2 * (t : ℝ) + 5) := by
      have h4_pow : (4 : ℝ) ^ (t + 1) ≤ Real.exp (2 * (t + 1)) := by
        have h4e : (4 : ℝ) ≤ Real.exp 2 := by
          have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith
        calc (4 : ℝ) ^ (t + 1) ≤ (Real.exp 2) ^ (t + 1) := pow_le_pow_left₀ (by norm_num) h4e _
          _ = Real.exp (2 * (t + 1)) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
      have h3e : (3 : ℝ) ≤ Real.exp (2 * (t : ℝ) + 2) := by
        have := Real.add_one_le_exp (2 * (t : ℝ) + 2)
        linarith
      have hsum_e : Real.exp (2 * (t : ℝ) + 2) + Real.exp (2 * (t : ℝ) + 2) ≤
          Real.exp (2 * (t : ℝ) + 5) := by
        have h2e : (2 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
        have := mul_le_mul_of_nonneg_right h2e (Real.exp_pos (2 * (t : ℝ) + 2)).le
        rw [← Real.exp_add] at this
        have harg : (3 : ℝ) + (2 * (t : ℝ) + 2) = 2 * (t : ℝ) + 5 := by ring
        rw [harg] at this; linarith
      have h4_le_exp : (4 : ℝ) ^ (t + 1) ≤ Real.exp (2 * (t : ℝ) + 2) := by
        calc (4 : ℝ) ^ (t + 1) ≤ Real.exp (2 * ((t : ℝ) + 1)) := h4_pow
          _ = Real.exp (2 * (t : ℝ) + 2) := by ring_nf
      linarith
    have hlog_pos : 0 < Real.log (M : ℝ) + 3 := by
      have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M) : (1 : ℝ) ≤ M)
      linarith
    have := (Real.log_le_iff_le_exp hlog_pos).mpr h4_le
    linarith
  calc ∑ d ∈ S, (1 : ℝ) / ((d.totient : ℝ) * (orderOf (2 : ZMod d) : ℝ))
      ≤ (1 / (2 : ℝ) ^ t) * ((M : ℝ) / (M.totient : ℝ)) := h1
    _ ≤ (1 / (2 : ℝ) ^ t) * (Real.exp 65 * (Real.log (Real.log (M : ℝ) + 3) + 1)) := by
        gcongr
    _ ≤ (1 / (2 : ℝ) ^ t) * (Real.exp 65 * (2 * (t : ℝ) + 6)) := by
        gcongr
    _ = Real.exp 65 * (2 * (t : ℝ) + 6) / (2 : ℝ) ^ t := by ring

/-- Tail of `∑_{t ≥ T} (2 * t + 6) / 2 ^ t` vanishes as `T → ∞`. -/
lemma exists_romanoff_tail_cutoff {η : ℝ} (hη : 0 < η) :
    ∃ W₀ : ℕ, 2 ≤ W₀ ∧ ∀ (W z K : ℕ), W₀ ≤ W → 1 ≤ K →
      (∑ h ∈ Finset.Ico 1 K,
        ∏ p ∈ (Finset.Ioc W z).filter (fun p => p.Prime ∧ p ∣ 2 ^ h - 1),
          (1 + (1 : ℝ) / ((p : ℝ) - 1))) / (K : ℝ) ≤ 1 + η := by
  have hsum_tail : ∀ T B : ℕ, 1 ≤ T →
      ∑ t ∈ Finset.Ico T (T + B), (2 * (t : ℝ) + 6) / (2 : ℝ) ^ t ≤
        (16 * (T : ℝ) + 64) / (2 : ℝ) ^ T := by
    -- Simple geometric domination: (2t + 6) / 2^t ≤ (8 / 2^(t/2))? Even simpler:
    -- exact algebraic identity: f(t) = (4*t + 16) / 2^t satisfies f(t) - f(t+1) = (2*t + 6) / 2^t!
    intro T B _
    have hdiff : ∀ t : ℕ,
        (2 * (t : ℝ) + 6) / (2 : ℝ) ^ t =
          (4 * (t : ℝ) + 16) / (2 : ℝ) ^ t - (4 * ((t + 1 : ℕ) : ℝ) + 16) / (2 : ℝ) ^ (t + 1) := by
      intro t
      have hp : (2 : ℝ) ^ t ≠ 0 := by positivity
      push_cast; rw [pow_succ]; field_simp [hp]; ring
    have htele : ∑ t ∈ Finset.Ico T (T + B),
        ((4 * (t : ℝ) + 16) / (2 : ℝ) ^ t - (4 * ((t + 1 : ℕ) : ℝ) + 16) / (2 : ℝ) ^ (t + 1)) =
        (4 * (T : ℝ) + 16) / (2 : ℝ) ^ T - (4 * ((T + B : ℕ) : ℝ) + 16) / (2 : ℝ) ^ (T + B) := by
      induction B with
      | zero => simp
      | succ b ih =>
        rw [show T + (b + 1) = (T + b) + 1 by omega,
          Finset.sum_Ico_succ_top (by omega : T ≤ T + b), ih]
        ring
    rw [Finset.sum_congr rfl fun t _ => hdiff t, htele]
    have hnn : 0 ≤ (4 * ((T + B : ℕ) : ℝ) + 16) / (2 : ℝ) ^ (T + B) := by positivity
    have hle : (4 * (T : ℝ) + 16) / (2 : ℝ) ^ T ≤ (16 * (T : ℝ) + 64) / (2 : ℝ) ^ T := by
      apply div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  -- Choose T ≥ 1 with exp 65 * (16 * T + 64) / 2^T ≤ η
  have hT_exists : ∃ T : ℕ, 1 ≤ T ∧
      Real.exp 65 * ((16 * (T : ℝ) + 64) / (2 : ℝ) ^ T) ≤ η := by
    have htend : Filter.Tendsto (fun T : ℕ => ((T : ℝ) + 4) / (2 : ℝ) ^ T)
        Filter.atTop (nhds 0) := by
      have hsq : ∀ n : ℕ, 4 ≤ n → n * n ≤ 2 * 2 ^ n := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          rw [pow_succ]; nlinarith
      refine squeeze_zero' (g := fun T : ℕ => 4 / (T : ℝ))
        (Filter.Eventually.of_forall fun _ => by positivity)
        (Filter.eventually_atTop.mpr ⟨4, fun T hT => ?_⟩) ?_
      · have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
        have h2T : (T : ℝ) * (T : ℝ) ≤ 2 * (2 : ℝ) ^ T := by exact_mod_cast hsq T hT
        have hnum : (T : ℝ) + 4 ≤ 2 * (T : ℝ) := by
          have : (4 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
          linarith
        rw [div_le_div_iff₀ (by positivity) hT_pos]
        nlinarith
      · have : Filter.Tendsto (fun T : ℕ => (4 : ℝ) * ((T : ℝ))⁻¹) Filter.atTop (nhds (4 * 0)) :=
          Filter.Tendsto.const_mul 4 (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        simpa [div_eq_mul_inv] using this
    have hpos : 0 < η / (16 * Real.exp 65) := by positivity
    obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp htend) _ hpos
    refine ⟨max T₀ 1, le_max_right _ _, ?_⟩
    have hdist := hT₀ (max T₀ 1) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    have hmul : Real.exp 65 * (16 * (((max T₀ 1 : ℕ) : ℝ) + 4) / (2 : ℝ) ^ max T₀ 1) ≤ η := by
      have h1 : (16 * Real.exp 65) * ((((max T₀ 1 : ℕ) : ℝ) + 4) / (2 : ℝ) ^ max T₀ 1) ≤ η :=
        ((lt_div_iff₀' (by positivity : 0 < 16 * Real.exp 65)).mp hdist).le
      linarith [show Real.exp 65 * (16 * (((max T₀ 1 : ℕ) : ℝ) + 4) / (2 : ℝ) ^ max T₀ 1) =
        (16 * Real.exp 65) * ((((max T₀ 1 : ℕ) : ℝ) + 4) / (2 : ℝ) ^ max T₀ 1) by ring]
    have heq : Real.exp 65 * ((16 * ((max T₀ 1 : ℕ) : ℝ) + 64) / (2 : ℝ) ^ max T₀ 1) =
        Real.exp 65 * (16 * (((max T₀ 1 : ℕ) : ℝ) + 4) / (2 : ℝ) ^ max T₀ 1) := by ring
    linarith
  obtain ⟨T, hT1, hT_bound⟩ := hT_exists
  -- Set W₀ = max 2 (romanoffMod T): every odd d > W₀ has orderOf (2 : ZMod d) ≥ 2^(T+1) > 2^T!
  refine ⟨max 2 (romanoffMod T), le_max_left _ _, fun W z K hW hK => ?_⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  -- Direct inequality bound expanding each product over squarefree divisors d | 2^h - 1
  let P_h (h : ℕ) := (Finset.Ioc W z).filter (fun p => p.Prime ∧ p ∣ 2 ^ h - 1)
  let Dset := (Finset.Ioc W (2 ^ K)).filter fun d => Odd d ∧ Squarefree d
  have havg_le : (∑ h ∈ Finset.Ico 1 K,
        ∏ p ∈ P_h h, (1 + (1 : ℝ) / ((p : ℝ) - 1))) / (K : ℝ) ≤
      1 + ∑ d ∈ Dset, (1 : ℝ) / ((d.totient : ℝ) * (orderOf (2 : ZMod d) : ℝ)) := by
    have hpt : ∀ h ∈ Finset.Ico 1 K,
        ∏ p ∈ P_h h, (1 + (1 : ℝ) / ((p : ℝ) - 1)) ≤
          1 + ∑ d ∈ Dset, if d ∣ 2 ^ h - 1 then (1 : ℝ) / (d.totient : ℝ) else 0 := by
      intro h hh
      have hh1 : 1 ≤ h := (Finset.mem_Ico.mp hh).1
      have hhK : h < K := (Finset.mem_Ico.mp hh).2
      have h2h_pos : 0 < 2 ^ h - 1 := by
        have : 2 ≤ 2 ^ h := by calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hh1
        omega
      rw [Finset.prod_one_add, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset (P_h h)),
        Finset.prod_empty, ← Finset.sum_filter]
      let img := ((P_h h).powerset.erase ∅).image (fun s : Finset ℕ => ∏ p ∈ s, p)
      have hinj : Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p)
          (((P_h h).powerset.erase ∅ : Finset (Finset ℕ)) : Set (Finset ℕ)) := by
        intro s₁ hs₁ s₂ hs₂ heq
        have hpf : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → (∏ p ∈ s, p).primeFactors = s := by
          intro s hpr
          induction s using Finset.induction with
          | empty => simp
          | @insert a t ha ih =>
            have ha_pr := hpr a (Finset.mem_insert_self a t)
            have ht_pr : ∀ p ∈ t, p.Prime := fun p hp => hpr p (Finset.mem_insert_of_mem hp)
            have ht_ne : ∏ p ∈ t, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (ht_pr p hp).ne_zero
            rw [Finset.prod_insert ha, Nat.primeFactors_mul ha_pr.ne_zero ht_ne,
              ha_pr.primeFactors, ih ht_pr, Finset.singleton_union]
        have hpr₁ : ∀ p ∈ s₁, p.Prime := fun p hp =>
          (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_erase.mp hs₁).2 hp)).2.1
        have hpr₂ : ∀ p ∈ s₂, p.Prime := fun p hp =>
          (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_erase.mp hs₂).2 hp)).2.1
        dsimp only at heq
        rw [← hpf s₁ hpr₁, ← hpf s₂ hpr₂, heq]
      have hsum_eq : ∑ s ∈ (P_h h).powerset.erase ∅, ∏ p ∈ s, (1 : ℝ) / ((p : ℝ) - 1) =
          ∑ d ∈ img, (1 : ℝ) / (d.totient : ℝ) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hpr : ∀ p ∈ s, p.Prime := fun p hp =>
          (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_erase.mp hs).2 hp)).2.1
        have htot_prod : ∀ u : Finset ℕ, (∀ p ∈ u, p.Prime) →
            (∏ p ∈ u, p).totient = ∏ p ∈ u, (p - 1) := by
          intro u hup
          induction u using Finset.induction with
          | empty => simp
          | @insert a t ha ih =>
            have ha_pr := hup a (Finset.mem_insert_self a t)
            have ht_pr : ∀ p ∈ t, p.Prime := fun p hp => hup p (Finset.mem_insert_of_mem hp)
            have hcop : Nat.Coprime a (∏ p ∈ t, p) :=
              Nat.Coprime.prod_right fun p hp =>
                (Nat.coprime_primes ha_pr (ht_pr p hp)).mpr (fun heq => ha (heq ▸ hp))
            rw [Finset.prod_insert ha, Nat.totient_mul hcop, Nat.totient_prime ha_pr, ih ht_pr,
              Finset.prod_insert ha]
        rw [htot_prod s hpr, Nat.cast_prod, show (1 : ℝ) / ∏ p ∈ s, ((p - 1 : ℕ) : ℝ) =
            ∏ p ∈ s, (1 : ℝ) / ((p - 1 : ℕ) : ℝ) by rw [Finset.prod_div_distrib, Finset.prod_const_one]]
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [Nat.cast_sub (hpr p hp).one_le, Nat.cast_one]
      have hsub : img ⊆ Dset.filter (fun d => d ∣ 2 ^ h - 1) := by
        intro d hd
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hd
        have hs_ne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hs).1
        have hs_sub : s ⊆ P_h h := Finset.mem_powerset.mp (Finset.mem_erase.mp hs).2
        have hpr : ∀ p ∈ s, p.Prime := fun p hp => (Finset.mem_filter.mp (hs_sub hp)).2.1
        have hdvd_h : ∏ p ∈ s, p ∣ 2 ^ h - 1 :=
          Finset.prod_primes_dvd (2 ^ h - 1) (fun p hp => (hpr p hp).prime) fun p hp => (Finset.mem_filter.mp (hs_sub hp)).2.2
        have hgt_W : W < ∏ p ∈ s, p := by
          obtain ⟨p₀, hp₀⟩ := hs_ne
          have hp₀_gt : W < p₀ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hs_sub hp₀)).1).1
          have hle_prod : p₀ ≤ ∏ p ∈ s, p :=
            Nat.le_of_dvd (Finset.prod_pos fun p hp => (hpr p hp).pos) (Finset.dvd_prod_of_mem _ hp₀)
          omega
        have hle_2K : ∏ p ∈ s, p ≤ 2 ^ K := by
          calc ∏ p ∈ s, p ≤ 2 ^ h - 1 := Nat.le_of_dvd h2h_pos hdvd_h
            _ ≤ 2 ^ h := Nat.sub_le _ _
            _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hhK.le
        have hodd : Odd (∏ p ∈ s, p) := by
          have h2nd : ¬ (2 ∣ ∏ p ∈ s, p) := fun h2 => by
            have h2d : 2 ∣ 2 ^ h - 1 := dvd_trans h2 hdvd_h
            have hmod : 2 ^ h % 2 = 0 := by
              rw [show h = (h - 1) + 1 by omega, pow_succ]; simp
            omega
          exact Nat.odd_iff.mpr (Nat.mod_two_ne_zero.mp fun h0 => h2nd (Nat.dvd_of_mod_eq_zero h0))
        have hsq : Squarefree (∏ p ∈ s, p) := by
          have haux : ∀ u : Finset ℕ, (∀ p ∈ u, p.Prime) → Squarefree (∏ p ∈ u, p) := by
            intro u hu
            induction u using Finset.induction with
            | empty => simp
            | @insert a t ha ih =>
              have ha_pr := hu a (Finset.mem_insert_self a t)
              have ht_pr : ∀ p ∈ t, p.Prime := fun p hp => hu p (Finset.mem_insert_of_mem hp)
              have hcop : Nat.Coprime a (∏ p ∈ t, p) :=
                Nat.Coprime.prod_right fun p hp =>
                  (Nat.coprime_primes ha_pr (ht_pr p hp)).mpr (fun heq => ha (heq ▸ hp))
              rw [Finset.prod_insert ha]
              exact (Nat.squarefree_mul hcop).mpr ⟨ha_pr.squarefree, ih ht_pr⟩
          exact haux s hpr
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt_W, hle_2K⟩, hodd, hsq⟩, hdvd_h⟩
      rw [hsum_eq]
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => (1 : ℝ) / (d.totient : ℝ))
        hsub fun _ _ _ => by positivity
      linarith
    have hsum_pt : ∑ h ∈ Finset.Ico 1 K, ∏ p ∈ P_h h, (1 + (1 : ℝ) / ((p : ℝ) - 1)) ≤
        (K : ℝ) + ∑ d ∈ Dset,
          (((Finset.Ico 1 K).filter fun h => d ∣ 2 ^ h - 1).card : ℝ) * (1 / (d.totient : ℝ)) := by
      calc ∑ h ∈ Finset.Ico 1 K, ∏ p ∈ P_h h, (1 + (1 : ℝ) / ((p : ℝ) - 1))
          ≤ ∑ h ∈ Finset.Ico 1 K,
              (1 + ∑ d ∈ Dset, if d ∣ 2 ^ h - 1 then (1 : ℝ) / (d.totient : ℝ) else 0) :=
            Finset.sum_le_sum hpt
        _ = ((Finset.Ico 1 K).card : ℝ) +
            ∑ d ∈ Dset, ∑ h ∈ Finset.Ico 1 K,
              if d ∣ 2 ^ h - 1 then (1 : ℝ) / (d.totient : ℝ) else 0 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_comm]
        _ ≤ (K : ℝ) + ∑ d ∈ Dset,
              (((Finset.Ico 1 K).filter fun h => d ∣ 2 ^ h - 1).card : ℝ) * (1 / (d.totient : ℝ)) := by
            have hcard_le : ((Finset.Ico 1 K).card : ℝ) ≤ (K : ℝ) := by
              exact_mod_cast (show (Finset.Ico 1 K).card ≤ K by simp)
            have heq : ∑ d ∈ Dset, ∑ h ∈ Finset.Ico 1 K,
                (if d ∣ 2 ^ h - 1 then (1 : ℝ) / (d.totient : ℝ) else 0) =
                ∑ d ∈ Dset,
                  (((Finset.Ico 1 K).filter fun h => d ∣ 2 ^ h - 1).card : ℝ) * (1 / (d.totient : ℝ)) := by
              refine Finset.sum_congr rfl fun d _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            linarith
    have hdiv_le : ∑ d ∈ Dset,
          (((Finset.Ico 1 K).filter fun h => d ∣ 2 ^ h - 1).card : ℝ) * (1 / (d.totient : ℝ)) ≤
        (K : ℝ) * ∑ d ∈ Dset, (1 : ℝ) / ((d.totient : ℝ) * (orderOf (2 : ZMod d) : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      have hd_mem := Finset.mem_filter.mp hd
      have hd_gt : 1 ≤ d := by
        have := (Finset.mem_Ioc.mp hd_mem.1).1; omega
      have hc := card_dvd_two_pow_sub_one_le (K := K) hd_mem.2.1 hd_gt
      calc (((Finset.Ico 1 K).filter fun h => d ∣ 2 ^ h - 1).card : ℝ) * (1 / (d.totient : ℝ))
          ≤ ((K : ℝ) / (orderOf (2 : ZMod d) : ℝ)) * (1 / (d.totient : ℝ)) := by
            gcongr
        _ = (K : ℝ) * (1 / ((d.totient : ℝ) * (orderOf (2 : ZMod d) : ℝ))) := by ring
    rw [div_le_iff₀ hK_pos]
    linarith
  -- Group Dset by dyadic blocks of orderOf (2 : ZMod d) ≥ 2^T
  have hDset_ord : ∀ d ∈ Dset, 2 ^ T ≤ orderOf (2 : ZMod d) := by
    intro d hd
    have hd_mem := Finset.mem_filter.mp hd
    have hd_gt : romanoffMod T < d := by
      have := (Finset.mem_Ioc.mp hd_mem.1).1
      have := le_max_right 2 (romanoffMod T)
      omega
    have hd_pos : 1 ≤ d := by omega
    by_contra hlt
    push Not at hlt
    have ho_pos : 0 < orderOf (2 : ZMod d) := orderOf_two_pos hd_mem.2.1 hd_pos
    have hmem : orderOf (2 : ZMod d) ∈ Finset.Ico 1 (2 ^ (T + 1)) :=
      Finset.mem_Ico.mpr ⟨ho_pos, by
        calc orderOf (2 : ZMod d) < 2 ^ T := hlt
          _ ≤ 2 ^ (T + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)⟩
    have hdvd1 : d ∣ 2 ^ orderOf (2 : ZMod d) - 1 :=
      (dvd_two_pow_sub_one_iff_orderOf_dvd hd_pos).mpr dvd_rfl
    have hdvdM : d ∣ romanoffMod T := dvd_trans hdvd1 (Finset.dvd_prod_of_mem _ hmem)
    have hle : d ≤ romanoffMod T := Nat.le_of_dvd (romanoffMod_pos T) hdvdM
    omega
  have htail_le : ∑ d ∈ Dset, (1 : ℝ) / ((d.totient : ℝ) * (orderOf (2 : ZMod d) : ℝ)) ≤ η := by
    let B := 2 ^ K + 1
    let blk (t : ℕ) := Dset.filter fun d => 2 ^ t ≤ orderOf (2 : ZMod d) ∧ orderOf (2 : ZMod d) < 2 ^ (t + 1)
    have hcov : Dset ⊆ (Finset.Ico T (T + B)).biUnion blk := by
      intro d hd
      have hd_mem := Finset.mem_filter.mp hd
      have hd_le : d ≤ 2 ^ K := (Finset.mem_Ioc.mp hd_mem.1).2
      have ho_ge : 2 ^ T ≤ orderOf (2 : ZMod d) := hDset_ord d hd
      have ho_lt : orderOf (2 : ZMod d) ≤ d := by
        have hcop : Nat.Coprime 2 d :=
          Nat.prime_two.coprime_iff_not_dvd.mpr hd_mem.2.1.not_two_dvd_nat
        have htot_dvd : orderOf (2 : ZMod d) ∣ d.totient := by
          rw [orderOf_dvd_iff_pow_eq_one]
          have hmod : 2 ^ d.totient ≡ 1 [MOD d] := Nat.ModEq.pow_totient hcop
          have := (ZMod.natCast_eq_natCast_iff (2 ^ d.totient) 1 d).mpr hmod
          simpa [Nat.cast_pow] using this
        exact (Nat.le_of_dvd (Nat.totient_pos.mpr (by
          have := (Finset.mem_Ioc.mp hd_mem.1).1; omega)) htot_dvd).trans (Nat.totient_le d)
      set t := Nat.log 2 (orderOf (2 : ZMod d))
      refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_Ico.mpr ⟨?_, ?_⟩, Finset.mem_filter.mpr ⟨hd, ?_, ?_⟩⟩
      · exact Nat.le_log_of_pow_le (by norm_num) ho_ge
      · have : t ≤ orderOf (2 : ZMod d) := Nat.log_le_self 2 _
        omega
      · exact Nat.pow_log_le_self 2 (by have := Nat.one_le_two_pow (n := T); omega)
      · exact Nat.lt_pow_succ_log_self (by norm_num) _
    calc ∑ d ∈ Dset, (1 : ℝ) / ((d.totient : ℝ) * (orderOf (2 : ZMod d) : ℝ))
        ≤ ∑ d ∈ (Finset.Ico T (T + B)).biUnion blk,
            (1 : ℝ) / ((d.totient : ℝ) * (orderOf (2 : ZMod d) : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => by positivity
      _ = ∑ t ∈ Finset.Ico T (T + B),
            ∑ d ∈ blk t, (1 : ℝ) / ((d.totient : ℝ) * (orderOf (2 : ZMod d) : ℝ)) := by
          refine Finset.sum_biUnion fun t₁ _ t₂ _ hne => Finset.disjoint_left.mpr fun d h1 h2 => hne ?_
          have h1' := (Finset.mem_filter.mp h1).2
          have h2' := (Finset.mem_filter.mp h2).2
          have : Nat.log 2 (orderOf (2 : ZMod d)) = t₁ :=
            le_antisymm (Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by have := Nat.one_le_two_pow (n := t₁); omega) h1'.2))
              (Nat.le_log_of_pow_le (by norm_num) h1'.1)
          have : Nat.log 2 (orderOf (2 : ZMod d)) = t₂ :=
            le_antisymm (Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by have := Nat.one_le_two_pow (n := t₂); omega) h2'.2))
              (Nat.le_log_of_pow_le (by norm_num) h2'.1)
          omega
      _ ≤ ∑ t ∈ Finset.Ico T (T + B), Real.exp 65 * (2 * (t : ℝ) + 6) / (2 : ℝ) ^ t := by
          refine Finset.sum_le_sum fun t ht => ?_
          have ht1 : 1 ≤ t := by have := (Finset.mem_Ico.mp ht).1; omega
          exact romanoff_block_sum_le ht1 (blk t) fun d hd => by
            have h1 := Finset.mem_filter.mp hd
            have h2 := Finset.mem_filter.mp h1.1
            exact ⟨h2.2.1, h2.2.2, h1.2.1, h1.2.2⟩
      _ = Real.exp 65 * ∑ t ∈ Finset.Ico T (T + B), (2 * (t : ℝ) + 6) / (2 : ℝ) ^ t := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ Real.exp 65 * ((16 * (T : ℝ) + 64) / (2 : ℝ) ^ T) := by
          gcongr; exact hsum_tail T B hT1
      _ ≤ η := hT_bound
  linarith

end JSP000704
