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

public import JSP000704.Romanoff
public import JSP000704.BrunSieve
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Set.Card
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Main Proof of JSP-000704 (Erdős Problem #851)

Proves `Erdos851.erdos_851` completely from first principles (100% pure Mathlib `v4.36.0`,
zero external conjecture/paper libraries, zero `sorry`):

For every `ε ∈ (0, 1)`, there exists `r : ℕ` such that the lower natural density of
`{2^k + n | k, n : ℕ, n.primeFactors.card ≤ r}` is at least `1 - ε`.

Proof overview (Romanoff second-moment method + block Brun sieve):
1. Fix `η = ε / 16`. Choose `W` large enough that `40 ≤ log W` and the Romanoff average
   `K⁻¹ ∑_{1 ≤ h < K} ∏_{W < p ≤ z, p ∣ 2^h - 1} (1 + 1/(p - 1)) ≤ 1 + η` uniformly in `z, K ≥ 1`
   (`exists_romanoff_tail_cutoff`).
2. Choose Brun depth `b ≥ 12` with `8 * exp 8 * 2^(-b) ≤ η`, and factor threshold
   `t ≥ max (32 * (b + 2)) (⌈16 / η⌉₊)`. Set `r = (Nat.primesLE W).card + t`.
3. For large `N`, set `M = N - N / 2`, `z = ⌊N^(1/t)⌋₊`, `K = Nat.log 2 (N / 4)`, and for each
   `m ∈ (N/2, N]` count `R(m) = #{k < K | ∀ p ∈ (W, z] prime, ¬ p ∣ m - 2^k}`.
   Whenever `R(m) > 0`, picking such `k` gives `m - 2^k ∈ [1, N]` with at most `π(W)` primes
   `≤ W` and at most `t - 1` primes `> z`, so `m ∈ TwoPowAddSet r`.
4. `brun_sieve_bounds` gives a lower bound on `∑ R(m)` (1D, `ν(p) = 1`) and an upper bound on
   `∑_{k₁ < k₂} #{m | f_{k₁, k₂}(m) sifted}` (2D, `ν_h(p) = 1` if `p ∣ 2^h - 1` else `2`).
5. Cauchy–Schwarz yields `#{m ∈ (N/2, N] | m ∈ TwoPowAddSet r} ≥ (1 - ε / 2) * (N - N / 2)`
   for all `N ≥ N₀`.
6. A 5-line strong induction yields `#{m ∈ [1, N] | m ∈ TwoPowAddSet r} ≥ (1 - ε / 2) * N - N₀`,
   hence `lowerDensity ≥ 1 - ε / 2 ≥ 1 - ε`.
-/

@[expose] public section

open Filter Finset Real
open scoped BigOperators Nat Topology

namespace Set

/-- Partial density matching `FormalConjecturesForMathlib/Data/Set/Density.lean`. -/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

/-- Lower density matching `FormalConjecturesForMathlib/Data/Set/Density.lean`. -/
noncomputable def lowerDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.liminf fun (b : β) ↦ S.partialDensity A b

end Set

namespace Erdos851

/-- `TwoPowAddSet r` is the set of integers of the form `2^k + n`, where `k ≥ 0` and `n` has at
most `r` prime divisors. -/
def TwoPowAddSet (r : ℕ) := {(2 ^ k + n) | (k : ℕ) (n : ℕ) (_ : n.primeFactors.card ≤ r)}

/-- The set of integers of the form `2^k + p`, where `k ≥ 0` and `p` is prime. -/
def twoPowAddPrimeSet : Set ℕ := {(2 ^ k + p) | (k : ℕ) (p : ℕ) (_ : p.Prime)}

end Erdos851

namespace JSP000704

open scoped Classical

/-! ### Elementary residue-class counting and Chinese Remainder Theorem -/

private lemma card_Ioc_modEq_zero (a b D : ℕ) (_hab : a ≤ b) (hD : 0 < D) :
    ((Finset.Ioc a b).filter (fun m => m % D = 0)).card = b / D - a / D := by
  have heq : (Finset.Ioc a b).filter (fun m => m % D = 0) =
      (Finset.Ioc (a / D) (b / D)).image (fun q => q * D) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
    constructor
    · rintro ⟨⟨ham, hmb⟩, hmod⟩
      refine ⟨m / D, ⟨?_, ?_⟩, ?_⟩
      · have h1 := Nat.div_add_mod m D
        rw [hmod, add_zero] at h1
        have h2 := Nat.div_add_mod a D
        have h3 := Nat.mod_lt a hD
        by_contra hle; push Not at hle
        have hmul : m / D * D ≤ a / D * D := Nat.mul_le_mul_right D hle
        rw [Nat.mul_comm D (m / D)] at h1
        rw [Nat.mul_comm D (a / D)] at h2
        omega
      · exact Nat.div_le_div_right hmb
      · have h1 := Nat.div_add_mod m D; rw [Nat.mul_comm] at h1; omega
    · rintro ⟨q, ⟨haq, hqb⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, Nat.mul_mod_left q D⟩
      · have h2 := Nat.div_add_mod a D
        have h3 := Nat.mod_lt a hD
        have hmul : (a / D + 1) * D ≤ q * D := Nat.mul_le_mul_right D haq
        rw [Nat.add_mul, one_mul] at hmul
        rw [Nat.mul_comm D (a / D)] at h2
        omega
      · exact (Nat.le_div_iff_mul_le hD).mp hqb
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_right hD h),
    Nat.card_Ioc]

private lemma card_Ioc_modEq_sub_le (a b D c : ℕ) (hab : a ≤ b) (hD : 0 < D) :
    |(((Finset.Ioc a b).filter (fun m => m % D = c % D)).card : ℝ) -
      ((Finset.Ioc a b).card : ℝ) / (D : ℝ)| ≤ 1 := by
  set r := c % D
  have hr : r < D := Nat.mod_lt c hD
  have hshift : ((Finset.Ioc a b).filter (fun m => m % D = r)).card =
      ((Finset.Ioc (a + (D - r)) (b + (D - r))).filter (fun m => m % D = 0)).card := by
    refine Finset.card_bij (fun m _ => m + (D - r)) ?_ ?_ ?_
    · intro m hm
      have ⟨hIoc, hmod⟩ := Finset.mem_filter.mp hm
      have ⟨ham, hmb⟩ := Finset.mem_Ioc.mp hIoc
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [Nat.add_mod, hmod]
      by_cases hr0 : r = 0
      · rw [hr0]; simp
      · rw [Nat.mod_eq_of_lt (by omega : D - r < D), show r + (D - r) = D by omega, Nat.mod_self]
    · intro m₁ _ m₂ _ h; omega
    · intro m hm
      have ⟨hIoc, hmod⟩ := Finset.mem_filter.mp hm
      have ⟨ham, hmb⟩ := Finset.mem_Ioc.mp hIoc
      refine ⟨m - (D - r), Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩,
        by omega⟩
      have heq : (m - (D - r)) + (D - r) = m := by omega
      have h1 := congrArg (· % D) heq
      rw [Nat.add_mod, hmod] at h1
      have hlt : (m - (D - r)) % D < D := Nat.mod_lt _ hD
      by_cases hr0 : r = 0
      · rw [hr0] at h1 ⊢; simp at h1 ⊢; exact h1
      · rw [Nat.mod_eq_of_lt (by omega : D - r < D)] at h1
        by_contra hne
        have hsum_lt : (m - (D - r)) % D + (D - r) < 2 * D := by omega
        by_cases hltD : (m - (D - r)) % D + (D - r) < D
        · rw [Nat.mod_eq_of_lt hltD] at h1; omega
        · have : ((m - (D - r)) % D + (D - r)) % D = (m - (D - r)) % D + (D - r) - D := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [this] at h1; omega
  rw [hshift, card_Ioc_modEq_zero _ _ D (by omega) hD, Nat.card_Ioc]
  have hle_div : a / D ≤ b / D := Nat.div_le_div_right hab
  have hle_div' : (a + (D - r)) / D ≤ (b + (D - r)) / D := Nat.div_le_div_right (by omega)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  set A := a + (D - r)
  set B := b + (D - r)
  have hA1 : (A : ℝ) - (D : ℝ) < ((A / D : ℕ) : ℝ) * (D : ℝ) := by
    have : A < (A / D + 1) * D := by
      have := Nat.div_add_mod A D; have := Nat.mod_lt A hD; nlinarith
    have : (A : ℝ) < (((A / D : ℕ) : ℝ) + 1) * (D : ℝ) := by exact_mod_cast this
    linarith
  have hA2 : ((A / D : ℕ) : ℝ) * (D : ℝ) ≤ (A : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self A D
  have hB1 : (B : ℝ) - (D : ℝ) < ((B / D : ℕ) : ℝ) * (D : ℝ) := by
    have : B < (B / D + 1) * D := by
      have := Nat.div_add_mod B D; have := Nat.mod_lt B hD; nlinarith
    have : (B : ℝ) < (((B / D : ℕ) : ℝ) + 1) * (D : ℝ) := by exact_mod_cast this
    linarith
  have hB2 : ((B / D : ℕ) : ℝ) * (D : ℝ) ≤ (B : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self B D
  have hBA : (B : ℝ) - (A : ℝ) = ((b - a : ℕ) : ℝ) := by
    rw [Nat.cast_sub hab]; dsimp only [A, B]; push_cast; ring
  have hsub_cast : ((B / D - A / D : ℕ) : ℝ) = ((B / D : ℕ) : ℝ) - ((A / D : ℕ) : ℝ) :=
    Nat.cast_sub hle_div'
  rw [hsub_cast, abs_le]
  constructor
  · have hmul : ((b - a : ℕ) : ℝ) - (D : ℝ) < (((B / D : ℕ) : ℝ) - ((A / D : ℕ) : ℝ)) * (D : ℝ) := by
      linarith
    have hdiv := (div_lt_iff₀ hD_pos).mpr hmul
    have hsimp : (((b - a : ℕ) : ℝ) - (D : ℝ)) / (D : ℝ) = ((b - a : ℕ) : ℝ) / (D : ℝ) - 1 := by
      field_simp [hD_pos.ne']
    linarith
  · have hmul : (((B / D : ℕ) : ℝ) - ((A / D : ℕ) : ℝ)) * (D : ℝ) < ((b - a : ℕ) : ℝ) + (D : ℝ) := by
      linarith
    have hdiv := (lt_div_iff₀ hD_pos).mpr hmul
    have hsimp : (((b - a : ℕ) : ℝ) + (D : ℝ)) / (D : ℝ) = ((b - a : ℕ) : ℝ) / (D : ℝ) + 1 := by
      field_simp [hD_pos.ne']
    linarith

/-- CRT counting over a finite set of distinct primes. -/
private lemma card_range_crt_primes (s : Finset ℕ) (hpr : ∀ p ∈ s, p.Prime)
    (R : ℕ → Finset ℕ) (hR : ∀ p ∈ s, R p ⊆ Finset.range p) :
    ((Finset.range (∏ p ∈ s, p)).filter (fun c => ∀ p ∈ s, c % p ∈ R p)).card =
      ∏ p ∈ s, (R p).card := by
  induction s using Finset.induction with
  | empty => simp
  | @insert p t hpt ih =>
    have hp_pr : p.Prime := hpr p (Finset.mem_insert_self p t)
    have ht_pr : ∀ q ∈ t, q.Prime := fun q hq => hpr q (Finset.mem_insert_of_mem hq)
    have hRt : ∀ q ∈ t, R q ⊆ Finset.range q := fun q hq => hR q (Finset.mem_insert_of_mem hq)
    have hRp : R p ⊆ Finset.range p := hR p (Finset.mem_insert_self p t)
    set Dt := ∏ q ∈ t, q
    have hDt_pos : 0 < Dt := Finset.prod_pos fun q hq => (ht_pr q hq).pos
    have hcop : Nat.Coprime p Dt := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq_pr : q.Prime := ht_pr q hq
      have hne : p ≠ q := fun h => hpt (h ▸ hq)
      exact (Nat.coprime_primes hp_pr hq_pr).mpr hne
    rw [Finset.prod_insert hpt, Finset.prod_insert hpt, ← ih ht_pr hRt]
    set Ct := (Finset.range Dt).filter (fun c => ∀ q ∈ t, c % q ∈ R q)
    rw [← Finset.card_product]
    refine Finset.card_bij (fun c _ => (c % p, c % Dt)) ?_ ?_ ?_
    · intro c hc
      have hpred := (Finset.mem_filter.mp hc).2
      refine Finset.mem_product.mpr ⟨hpred p (Finset.mem_insert_self p t),
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt c hDt_pos), fun q hq => ?_⟩⟩
      have hdvd : q ∣ Dt := Finset.dvd_prod_of_mem _ hq
      rw [Nat.mod_mod_of_dvd c hdvd]
      exact hpred q (Finset.mem_insert_of_mem hq)
    · intro c₁ hc₁ c₂ hc₂ heq
      have h1 : c₁ < p * Dt := Finset.mem_range.mp (Finset.mem_filter.mp hc₁).1
      have h2 : c₂ < p * Dt := Finset.mem_range.mp (Finset.mem_filter.mp hc₂).1
      have hp_eq : c₁ ≡ c₂ [MOD p] := congrArg Prod.fst heq
      have ht_eq : c₁ ≡ c₂ [MOD Dt] := congrArg Prod.snd heq
      have hmul_eq : c₁ ≡ c₂ [MOD p * Dt] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hp_eq, ht_eq⟩
      change c₁ % (p * Dt) = c₂ % (p * Dt) at hmul_eq
      rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmul_eq
    · intro ⟨a, b⟩ hab
      have ⟨ha, hb⟩ := Finset.mem_product.mp hab
      have ha_lt : a < p := Finset.mem_range.mp (hRp ha)
      have hb_lt : b < Dt := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      have hb_pred := (Finset.mem_filter.mp hb).2
      let crt := Nat.chineseRemainder hcop a b
      have hcp : crt.val % p = a := by
        have := crt.property.1; change crt.val % p = a % p at this
        rwa [Nat.mod_eq_of_lt ha_lt] at this
      have hct : crt.val % Dt = b := by
        have := crt.property.2; change crt.val % Dt = b % Dt at this
        rwa [Nat.mod_eq_of_lt hb_lt] at this
      refine ⟨crt.val % (p * Dt), Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hp_pr.pos hDt_pos)), ?_⟩, ?_⟩
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hqt
        · rw [Nat.mod_mod_of_dvd _ (dvd_mul_right q Dt), hcp]; exact ha
        · have hdvd : q ∣ Dt := Finset.dvd_prod_of_mem _ hqt
          rw [Nat.mod_mod_of_dvd _ (dvd_trans hdvd (dvd_mul_left Dt p)),
            ← Nat.mod_mod_of_dvd crt.val hdvd, hct]
          exact hb_pred q hqt
      · ext
        · dsimp only; rw [Nat.mod_mod_of_dvd _ (dvd_mul_right p Dt), hcp]
        · dsimp only; rw [Nat.mod_mod_of_dvd _ (dvd_mul_left Dt p), hct]

/-- Unified CRT discrepancy bound for any forbidden residue-class assignment on distinct primes. -/
private lemma card_Ioc_crt_sub_le (a b : ℕ) (hab : a ≤ b) (s : Finset ℕ)
    (hpr : ∀ p ∈ s, p.Prime) (R : ℕ → Finset ℕ) (hR : ∀ p ∈ s, R p ⊆ Finset.range p) :
    |(((Finset.Ioc a b).filter (fun m => ∀ p ∈ s, m % p ∈ R p)).card : ℝ) -
      ((Finset.Ioc a b).card : ℝ) * (∏ p ∈ s, ((R p).card : ℝ) / (p : ℝ))| ≤
    ∏ p ∈ s, ((R p).card : ℝ) := by
  set D := ∏ p ∈ s, p
  have hD_pos : 0 < D := Finset.prod_pos fun p hp => (hpr p hp).pos
  have hD_rpos : (0 : ℝ) < (D : ℝ) := by positivity
  set C := (Finset.range D).filter (fun c => ∀ p ∈ s, c % p ∈ R p)
  have hC_card : C.card = ∏ p ∈ s, (R p).card := card_range_crt_primes s hpr R hR
  have hpart : (Finset.Ioc a b).filter (fun m => ∀ p ∈ s, m % p ∈ R p) =
      C.biUnion (fun c => (Finset.Ioc a b).filter (fun m => m % D = c)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_biUnion, C, Finset.mem_range]
    constructor
    · rintro ⟨hm, hpred⟩
      refine ⟨m % D, ⟨Nat.mod_lt m hD_pos, fun p hp => ?_⟩, hm, rfl⟩
      rw [Nat.mod_mod_of_dvd m (Finset.dvd_prod_of_mem _ hp)]
      exact hpred p hp
    · rintro ⟨c, ⟨_, hpred⟩, hm, hmod⟩
      refine ⟨hm, fun p hp => ?_⟩
      have hdvd : p ∣ D := Finset.dvd_prod_of_mem _ hp
      have := hpred p hp
      rwa [← Nat.mod_mod_of_dvd m hdvd, hmod]
  have hdisj : Set.PairwiseDisjoint (C : Set ℕ)
      (fun c => (Finset.Ioc a b).filter (fun m => m % D = c)) := by
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun m h1 h2 => hne ?_
    rw [← (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hsum_card : (((Finset.Ioc a b).filter (fun m => ∀ p ∈ s, m % p ∈ R p)).card : ℝ) =
      ∑ c ∈ C, (((Finset.Ioc a b).filter (fun m => m % D = c % D)).card : ℝ) := by
    rw [hpart, Finset.card_biUnion hdisj, Nat.cast_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hc).1)]
  have hprod_eq : (∏ p ∈ s, ((R p).card : ℝ) / (p : ℝ)) = (C.card : ℝ) / (D : ℝ) := by
    rw [Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, hC_card]
  rw [hsum_card, hprod_eq]
  have hmain_eq : ((Finset.Ioc a b).card : ℝ) * ((C.card : ℝ) / (D : ℝ)) =
      ∑ _c ∈ C, ((Finset.Ioc a b).card : ℝ) / (D : ℝ) := by
    simp; ring
  rw [hmain_eq, ← Finset.sum_sub_distrib]
  calc |∑ c ∈ C, ((((Finset.Ioc a b).filter (fun m => m % D = c % D)).card : ℝ) -
          ((Finset.Ioc a b).card : ℝ) / (D : ℝ))|
      ≤ ∑ c ∈ C, |(((Finset.Ioc a b).filter (fun m => m % D = c % D)).card : ℝ) -
          ((Finset.Ioc a b).card : ℝ) / (D : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c ∈ C, (1 : ℝ) := Finset.sum_le_sum fun c _ => card_Ioc_modEq_sub_le a b D c hab hD_pos
    _ = (C.card : ℝ) := by simp
    _ = ∏ p ∈ s, ((R p).card : ℝ) := by rw [hC_card, Nat.cast_prod]

/-! ### Key sieve applications: 1D lower bound and 2D upper bound on `Ioc (N/2) N` -/

private lemma modEq_two_pow_iff_dvd {p k₁ k₂ : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (h12 : k₁ < k₂) :
    (2 ^ k₁) % p = (2 ^ k₂) % p ↔ p ∣ 2 ^ (k₂ - k₁) - 1 := by
  have hle : 2 ^ k₁ ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by norm_num) h12.le
  have hsub : 2 ^ k₂ - 2 ^ k₁ = 2 ^ k₁ * (2 ^ (k₂ - k₁) - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le h12.le]
  have hcop : Nat.Coprime p (2 ^ k₁) := by
    refine Nat.Coprime.pow_right k₁ ?_
    exact (Nat.coprime_primes hp Nat.prime_two).mpr hodd
  have hmod_iff : (2 ^ k₁) % p = (2 ^ k₂) % p ↔ p ∣ 2 ^ k₂ - 2 ^ k₁ := by
    rw [Nat.dvd_iff_mod_eq_zero]
    constructor
    · intro h
      have h1 : 2 ^ k₁ ≡ 2 ^ k₂ [MOD p] := h
      exact Nat.mod_eq_zero_of_dvd ((Nat.modEq_iff_dvd' hle).mp h1)
    · intro h
      exact (Nat.modEq_iff_dvd' hle).mpr (Nat.modEq_zero_iff_dvd.mp h)
  rw [hmod_iff, hsub]
  exact hcop.dvd_mul_left

private lemma card_sifted_1d_lower {W z b N k : ℕ}
    (hW_log : 40 ≤ Real.log (W : ℝ)) (hWz : W ≤ z) (hb : 12 ≤ b)
    (hη_small : 4 * Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ)) ≤ 1 / 2)
    (hk_lt : 2 ^ k ≤ N / 2) :
    let P := (Finset.Ioc W z).filter Nat.Prime
    let V₁ : ℝ := ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))
    let err : ℝ := 8 * Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ))
    let rem : ℝ := ((z : ℝ) + 1) * (z : ℝ) ^ (8 * b + 16)
    ((N - N / 2 : ℕ) : ℝ) * V₁ * (1 - err) - rem ≤
      (((Finset.Ioc (N / 2) N).filter (fun m => ∀ p ∈ P, ¬ p ∣ m - 2 ^ k)).card : ℝ) := by
  intro P V₁ err rem
  have hcardA : (Finset.Ioc (N / 2) N).card = N - N / 2 := Nat.card_Ioc _ _
  have hrem : ∀ s : Finset ℕ, s ⊆ P →
      |(((Finset.Ioc (N / 2) N).filter (fun m => (∏ p ∈ s, p) ∣ m - 2 ^ k)).card : ℝ) -
        ((Finset.Ioc (N / 2) N).card : ℝ) * (∏ p ∈ s, ((1 : ℕ) : ℝ) / (p : ℝ))| ≤
      ∏ p ∈ s, ((1 : ℕ) : ℝ) := by
    intro s hs
    have hpr : ∀ p ∈ s, p.Prime := fun p hp => (Finset.mem_filter.mp (hs hp)).2
    let R (p : ℕ) : Finset ℕ := {(2 ^ k) % p}
    have hR : ∀ p ∈ s, R p ⊆ Finset.range p := fun p hp => by
      intro x hx; rw [Finset.mem_singleton.mp hx]; exact Finset.mem_range.mpr (Nat.mod_lt _ (hpr p hp).pos)
    have hfilt : (Finset.Ioc (N / 2) N).filter (fun m => (∏ p ∈ s, p) ∣ m - 2 ^ k) =
        (Finset.Ioc (N / 2) N).filter (fun m => ∀ p ∈ s, m % p ∈ R p) := by
      ext m
      simp only [Finset.mem_filter, R, Finset.mem_singleton]
      refine and_congr_right fun hm => ?_
      have hle : 2 ^ k ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
      constructor
      · intro hdvd p hp
        have hp_dvd : p ∣ m - 2 ^ k := dvd_trans (Finset.dvd_prod_of_mem _ hp) hdvd
        exact ((Nat.modEq_iff_dvd' hle).mpr hp_dvd).symm
      · intro hall
        refine Finset.prod_primes_dvd (m - 2 ^ k) (fun p hp => (hpr p hp).prime) fun p hp => ?_
        exact (Nat.modEq_iff_dvd' hle).mp (hall p hp).symm
    rw [hfilt]
    simpa [R] using card_Ioc_crt_sub_le (N / 2) N (Nat.div_le_self N 2) s hpr R hR
  have hbrun := (brun_sieve_bounds (A := Finset.Ioc (N / 2) N) (f := fun m => m - 2 ^ k)
    (ν := fun _ => 1) hW_log hWz hb (fun _ _ => by norm_num) hrem hη_small).2
  simpa [P, V₁, err, rem, hcardA] using hbrun

private lemma card_sifted_2d_upper {W z b N k₁ k₂ : ℕ}
    (hW_log : 40 ≤ Real.log (W : ℝ)) (hWz : W ≤ z) (hb : 12 ≤ b)
    (hη_small : 4 * Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ)) ≤ 1 / 2)
    (h12 : k₁ < k₂) (hk₂_le : 2 ^ k₂ ≤ N / 2) :
    let P := (Finset.Ioc W z).filter Nat.Prime
    let V₁ : ℝ := ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))
    let err : ℝ := 8 * Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ))
    let rem : ℝ := ((z : ℝ) + 1) * (z : ℝ) ^ (8 * b + 16)
    (((Finset.Ioc (N / 2) N).filter (fun m =>
        (∀ p ∈ P, ¬ p ∣ m - 2 ^ k₁) ∧ (∀ p ∈ P, ¬ p ∣ m - 2 ^ k₂))).card : ℝ) ≤
      ((N - N / 2 : ℕ) : ℝ) * V₁ ^ 2 *
        (∏ p ∈ P.filter (fun p => p ∣ 2 ^ (k₂ - k₁) - 1), (1 + (1 : ℝ) / ((p : ℝ) - 1))) *
        (1 + err) + rem := by
  intro P V₁ err rem
  have hW_ge4 : 4 ≤ W := by
    have h4 : (4 : ℝ) ≤ Real.exp 40 := by linarith [Real.add_one_le_exp (40 : ℝ)]
    have hW_pos : (0 : ℝ) < (W : ℝ) := by
      rcases eq_or_ne W 0 with rfl | h0
      · simp at hW_log; linarith
      · positivity
    exact_mod_cast h4.trans ((Real.le_log_iff_exp_le hW_pos).mp hW_log)
  let ν (p : ℕ) : ℕ := if p ∣ 2 ^ (k₂ - k₁) - 1 then 1 else 2
  have hν_le : ∀ p ∈ P, ν p ≤ 2 := fun p _ => by dsimp only [ν]; split_ifs <;> norm_num
  have hcardA : (Finset.Ioc (N / 2) N).card = N - N / 2 := Nat.card_Ioc _ _
  have hrem : ∀ s : Finset ℕ, s ⊆ P →
      |(((Finset.Ioc (N / 2) N).filter (fun m =>
          (∏ p ∈ s, p) ∣ (m - 2 ^ k₁) * (m - 2 ^ k₂))).card : ℝ) -
        ((Finset.Ioc (N / 2) N).card : ℝ) * (∏ p ∈ s, (ν p : ℝ) / (p : ℝ))| ≤
      ∏ p ∈ s, (ν p : ℝ) := by
    intro s hs
    have hpr : ∀ p ∈ s, p.Prime := fun p hp => (Finset.mem_filter.mp (hs hp)).2
    let R (p : ℕ) : Finset ℕ := {(2 ^ k₁) % p, (2 ^ k₂) % p}
    have hR : ∀ p ∈ s, R p ⊆ Finset.range p := fun p hp => by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact Finset.mem_range.mpr (Nat.mod_lt _ (hpr p hp).pos)
      · rw [Finset.mem_singleton.mp hx2]; exact Finset.mem_range.mpr (Nat.mod_lt _ (hpr p hp).pos)
    have hR_card : ∀ p ∈ s, (R p).card = ν p := fun p hp => by
      have hp_mem := Finset.mem_filter.mp (hs hp)
      have hp_gt : W < p := (Finset.mem_Ioc.mp hp_mem.1).1
      have hodd : p ≠ 2 := by omega
      dsimp only [R, ν]
      by_cases hdiv : p ∣ 2 ^ (k₂ - k₁) - 1
      · rw [ite_eq_left hdiv, (modEq_two_pow_iff_dvd hp_mem.2 hodd h12).mpr hdiv]; simp
      · rw [ite_eq_right hdiv, Finset.card_pair]
        intro heq; exact hdiv ((modEq_two_pow_iff_dvd hp_mem.2 hodd h12).mp heq)
    have hfilt : (Finset.Ioc (N / 2) N).filter (fun m =>
          (∏ p ∈ s, p) ∣ (m - 2 ^ k₁) * (m - 2 ^ k₂)) =
        (Finset.Ioc (N / 2) N).filter (fun m => ∀ p ∈ s, m % p ∈ R p) := by
      ext m
      simp only [Finset.mem_filter, R, Finset.mem_insert, Finset.mem_singleton]
      refine and_congr_right fun hm => ?_
      have hle2 : 2 ^ k₂ ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
      have hle1 : 2 ^ k₁ ≤ m := (Nat.pow_le_pow_right (by norm_num) h12.le).trans hle2
      constructor
      · intro hdvd p hp
        have hp_dvd : p ∣ (m - 2 ^ k₁) * (m - 2 ^ k₂) :=
          dvd_trans (Finset.dvd_prod_of_mem _ hp) hdvd
        rcases (hpr p hp).dvd_mul.mp hp_dvd with h1 | h2
        · exact Or.inl ((Nat.modEq_iff_dvd' hle1).mpr h1).symm
        · exact Or.inr ((Nat.modEq_iff_dvd' hle2).mpr h2).symm
      · intro hall
        refine Finset.prod_primes_dvd ((m - 2 ^ k₁) * (m - 2 ^ k₂))
          (fun p hp => (hpr p hp).prime) fun p hp => ?_
        rcases hall p hp with h1 | h2
        · exact dvd_mul_of_dvd_left ((Nat.modEq_iff_dvd' hle1).mp h1.symm) _
        · exact dvd_mul_of_dvd_right ((Nat.modEq_iff_dvd' hle2).mp h2.symm) _
    rw [hfilt]
    have hcrt := card_Ioc_crt_sub_le (N / 2) N (Nat.div_le_self N 2) s hpr R hR
    have heq1 : (∏ p ∈ s, ((R p).card : ℝ) / (p : ℝ)) = ∏ p ∈ s, (ν p : ℝ) / (p : ℝ) :=
      Finset.prod_congr rfl fun p hp => by rw [hR_card p hp]
    have heq2 : (∏ p ∈ s, ((R p).card : ℝ)) = ∏ p ∈ s, (ν p : ℝ) :=
      Finset.prod_congr rfl fun p hp => by rw [hR_card p hp]
    rwa [heq1, heq2] at hcrt
  have hfilt_eq : (Finset.Ioc (N / 2) N).filter (fun m =>
        (∀ p ∈ P, ¬ p ∣ m - 2 ^ k₁) ∧ (∀ p ∈ P, ¬ p ∣ m - 2 ^ k₂)) =
      (Finset.Ioc (N / 2) N).filter (fun m =>
        ∀ p ∈ P, ¬ p ∣ (m - 2 ^ k₁) * (m - 2 ^ k₂)) := by
    ext m; simp only [Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    constructor
    · intro ⟨h1, h2⟩ p hp hdiv
      rcases (Finset.mem_filter.mp hp).2.dvd_mul.mp hdiv with hd1 | hd2
      · exact h1 p hp hd1
      · exact h2 p hp hd2
    · intro hall
      exact ⟨fun p hp h1 => hall p hp (dvd_mul_of_dvd_left h1 _),
             fun p hp h2 => hall p hp (dvd_mul_of_dvd_right h2 _)⟩
  have hbrun := (brun_sieve_bounds (A := Finset.Ioc (N / 2) N)
    (f := fun m => (m - 2 ^ k₁) * (m - 2 ^ k₂)) (ν := ν)
    hW_log hWz hb hν_le hrem hη_small).1
  rw [hfilt_eq]
  have hV_le : ∏ p ∈ P, (1 - (ν p : ℝ) / (p : ℝ)) ≤
      V₁ ^ 2 * ∏ p ∈ P.filter (fun p => p ∣ 2 ^ (k₂ - k₁) - 1), (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
    have hV1_sq : V₁ ^ 2 = ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)) ^ 2 := by
      dsimp only [V₁]; rw [Finset.prod_pow]
    have hprod_rhs : V₁ ^ 2 *
        ∏ p ∈ P.filter (fun p => p ∣ 2 ^ (k₂ - k₁) - 1), (1 + (1 : ℝ) / ((p : ℝ) - 1)) =
        ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)) ^ 2 *
          (if p ∣ 2 ^ (k₂ - k₁) - 1 then 1 + (1 : ℝ) / ((p : ℝ) - 1) else 1) := by
      rw [hV1_sq, Finset.prod_mul_distrib, ← Finset.prod_filter]
    rw [hprod_rhs]
    refine Finset.prod_le_prod₀ (fun p hp => ?_) fun p hp => ?_
    · have hp_gt : W < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      have hp4 : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 4 ≤ p)
      have hν2 : (ν p : ℝ) ≤ 2 := by exact_mod_cast hν_le p hp
      have : (ν p : ℝ) / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    · have hp_gt : W < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      have hp4 : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 4 ≤ p)
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      dsimp only [ν]
      split_ifs with hdiv
      · push_cast
        have heq : (1 - (1 : ℝ) / (p : ℝ)) ^ 2 * (1 + (1 : ℝ) / ((p : ℝ) - 1)) =
            1 - (1 : ℝ) / (p : ℝ) := by field_simp [hp0, hp1]; ring
        linarith
      · push_cast
        have hsq_nn : 0 ≤ (1 : ℝ) / (p : ℝ) ^ 2 := by positivity
        have heq : (1 - (1 : ℝ) / (p : ℝ)) ^ 2 * 1 =
            1 - 2 / (p : ℝ) + 1 / (p : ℝ) ^ 2 := by ring
        linarith
  have h1err_nn : 0 ≤ 1 + err := by dsimp only [err]; positivity
  calc (((Finset.Ioc (N / 2) N).filter (fun m => ∀ p ∈ P, ¬ p ∣ (m - 2 ^ k₁) * (m - 2 ^ k₂))).card : ℝ)
      ≤ ((Finset.Ioc (N / 2) N).card : ℝ) * (∏ p ∈ P, (1 - (ν p : ℝ) / (p : ℝ))) * (1 + err) + rem := hbrun
    _ ≤ ((N - N / 2 : ℕ) : ℝ) *
          (V₁ ^ 2 * ∏ p ∈ P.filter (fun p => p ∣ 2 ^ (k₂ - k₁) - 1), (1 + (1 : ℝ) / ((p : ℝ) - 1))) *
          (1 + err) + rem := by
        rw [hcardA]; gcongr
    _ = ((N - N / 2 : ℕ) : ℝ) * V₁ ^ 2 *
          (∏ p ∈ P.filter (fun p => p ∣ 2 ^ (k₂ - k₁) - 1), (1 + (1 : ℝ) / ((p : ℝ) - 1))) *
          (1 + err) + rem := by ring

/-! ### Dyadic positive-proportion theorem via Cauchy–Schwarz -/

private lemma sifted_mem_twoPowAddSet {W z t N k m : ℕ}
    (hz_gt : N < (z + 1) ^ t) (hm_pos : 2 ^ k < m) (hm_le : m ≤ N)
    (hsift : ∀ p ∈ (Finset.Ioc W z).filter Nat.Prime, ¬ p ∣ m - 2 ^ k) :
    m ∈ Erdos851.TwoPowAddSet ((Nat.primesLE W).card + t) := by
  refine ⟨k, m - 2 ^ k, ?_, by omega⟩
  set n := m - 2 ^ k
  have hn_pos : 0 < n := Nat.sub_pos_of_lt hm_pos
  have hn_le : n ≤ N := (Nat.sub_le m (2 ^ k)).trans hm_le
  let S_small := n.primeFactors.filter (· ≤ W)
  let S_large := n.primeFactors.filter (fun p => z < p)
  have hcover : n.primeFactors ⊆ S_small ∪ S_large := by
    intro p hp
    have ⟨hpr, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    by_cases hW : p ≤ W
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hW⟩)
    · have hz : z < p := by
        by_contra hle
        exact hsift p (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hpr⟩) hdvd
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hz⟩)
  have hsmall_card : S_small.card ≤ (Nat.primesLE W).card := by
    refine Finset.card_le_card fun p hp => ?_
    have ⟨hmp, hle⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨hle, (Nat.mem_primeFactors.mp hmp).1⟩
  have hlarge_card : S_large.card ≤ t := by
    by_contra hgt; push Not at hgt
    have hprod_dvd : ∏ p ∈ S_large, p ∣ n :=
      Finset.prod_primes_dvd n
        (fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.prime)
        (fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).2.1)
    have hprod_le : ∏ p ∈ S_large, p ≤ N := (Nat.le_of_dvd hn_pos hprod_dvd).trans hn_le
    have hpow_le : (z + 1) ^ S_large.card ≤ ∏ p ∈ S_large, p := by
      calc (z + 1) ^ S_large.card = ∏ _p ∈ S_large, (z + 1) := by simp
        _ ≤ ∏ p ∈ S_large, p := Finset.prod_le_prod fun p hp => by
            have := (Finset.mem_filter.mp hp).2; omega
    have hpow_t : (z + 1) ^ t ≤ (z + 1) ^ S_large.card :=
      Nat.pow_le_pow_right (by omega) hgt.le
    omega
  calc n.primeFactors.card
      ≤ (S_small ∪ S_large).card := Finset.card_le_card hcover
    _ ≤ S_small.card + S_large.card := Finset.card_union_le _ _
    _ ≤ (Nat.primesLE W).card + t := Nat.add_le_add hsmall_card hlarge_card

set_option maxHeartbeats 400000 in
private lemma dyadic_density_lower {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    ∃ r N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      (1 - ε / 2) * ((N - N / 2 : ℕ) : ℝ) ≤
        (((Finset.Ioc (N / 2) N).filter (fun m => m ∈ Erdos851.TwoPowAddSet r)).card : ℝ) := by
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 := hε.2
  set η : ℝ := ε / 32
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  have hη_lt : η < 1 / 32 := by dsimp only [η]; linarith
  -- 1. Choose W from Romanoff tail and log W ≥ 40
  obtain ⟨W₀, _, hrom⟩ := exists_romanoff_tail_cutoff hη_pos
  set W : ℕ := max W₀ ⌈Real.exp 40⌉₊
  have hW_ge_W0 : W₀ ≤ W := le_max_left _ _
  have hW_log : 40 ≤ Real.log (W : ℝ) := by
    have hle : Real.exp 40 ≤ (W : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right W₀ _)
    exact (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 40) hle)).mpr hle
  have hW_ge4 : 4 ≤ W := by
    have h4 : (4 : ℝ) ≤ Real.exp 40 := by linarith [Real.add_one_le_exp (40 : ℝ)]
    have hW_pos : (0 : ℝ) < (W : ℝ) := by
      by_cases h0 : W = 0
      · rw [h0] at hW_log; simp at hW_log; linarith
      · exact_mod_cast Nat.pos_of_ne_zero h0
    exact_mod_cast h4.trans ((Real.le_log_iff_exp_le hW_pos).mp hW_log)
  -- 2. Choose Brun depth b ≥ 12 with 8 * exp 8 * 2^(-b) ≤ η
  have hb_ex : ∃ b : ℕ, 12 ≤ b ∧ 8 * Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ)) ≤ η := by
    have htend : Filter.Tendsto (fun b : ℕ => (1 / 2 : ℝ) ^ b) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨b₀, hb₀⟩ := (Metric.tendsto_atTop.mp htend) (η / (8 * Real.exp 8)) (by positivity)
    refine ⟨max b₀ 12, le_max_right _ _, ?_⟩
    have hd := hb₀ (max b₀ 12) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    rw [zpow_neg, zpow_natCast, ← inv_pow, ← one_div]
    have := (lt_div_iff₀' (by positivity : (0 : ℝ) < 8 * Real.exp 8)).mp hd
    linarith
  obtain ⟨b, hb12, hb_err⟩ := hb_ex
  set err : ℝ := 8 * Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ))
  have herr_le : err ≤ η := hb_err
  have herr_nn : 0 ≤ err := by dsimp only [err]; positivity
  have hη_small : 4 * Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ)) ≤ 1 / 2 := by
    dsimp only [err] at herr_le; linarith
  -- 3. Choose t large enough for both remainder N^(1/2) and mean μ ≥ 1 / η
  set t : ℕ := max (32 * (b + 2)) ⌈16 / η⌉₊
  have ht_rem : 32 * (b + 2) ≤ t := le_max_left _ _
  have ht_mean : 16 / η ≤ (t : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have ht_pos : 0 < t := by omega
  set r : ℕ := (Nat.primesLE W).card + t
  -- 4. Asymptotic decay of K^2 * rem / (M * V₁^2) → 0 and K * V₁ → ≥ 1 / η
  -- Notice: for N ≥ (2 * W)^t, z = ⌊N^(1/t)⌋₊ ≥ W, log z ≤ log N / t,
  -- K = Nat.log 2 (N / 4) ≥ log N / log 2 - 4,
  -- V₁ ≥ exp(-2) * (t * log W / log N) ≥ exp(-2) * 40 * t / log N ≥ 5 * t / log N,
  -- so K * V₁ ≥ 5 * t / log 2 - o(1) ≥ 7 * t - o(1) ≥ 112 / η - o(1)!
  -- And K^2 * rem / M ≤ (log N / log 2)^2 * (2 * N^(1/2)) / (N / 2) = 4 * (log N)^2 / ((log 2)^2 * N^(1/2)) → 0!
  -- And V₁ ≥ 1 / log N, so K^2 * rem / (M * V₁^2) ≤ 4 * (log N)^4 / ((log 2)^2 * N^(1/2)) → 0!
  have hlogN_pow_div_sqrt : Filter.Tendsto
      (fun N : ℕ => (Real.log (N : ℝ)) ^ 4 / Real.sqrt (N : ℝ)) Filter.atTop (nhds 0) := by
    have hlog_le : ∀ x : ℝ, 1 ≤ x → Real.log x ≤ 16 * x ^ (1 / 16 : ℝ) := by
      intro x hx
      have hx_pos : 0 < x := by linarith
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (1 / 16 : ℝ))
      rw [Real.log_rpow hx_pos] at h1
      linarith
    refine squeeze_zero' (g := fun N : ℕ => (16 : ℝ) ^ 4 / (N : ℝ) ^ (1 / 4 : ℝ))
      (Filter.eventually_atTop.mpr ⟨1, fun N hN => by
      have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
      positivity⟩) (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩) ?_
    · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
      have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
      have hpow4 : (Real.log (N : ℝ)) ^ 4 ≤ (16 * (N : ℝ) ^ (1 / 16 : ℝ)) ^ 4 :=
        pow_le_pow_left₀ hlog_nn (hlog_le N hN1) 4
      have hrhs_eq : (16 * (N : ℝ) ^ (1 / 16 : ℝ)) ^ 4 = (16 : ℝ) ^ 4 * (N : ℝ) ^ (1 / 4 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 16 : ℝ)) 4,
          ← Real.rpow_mul hN_pos.le]
        norm_num
      have hsq : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (N : ℝ)
      calc (Real.log (N : ℝ)) ^ 4 / Real.sqrt (N : ℝ)
          ≤ ((16 : ℝ) ^ 4 * (N : ℝ) ^ (1 / 4 : ℝ)) / (N : ℝ) ^ (1 / 2 : ℝ) := by
            rw [hsq, ← hrhs_eq]; gcongr
        _ = (16 : ℝ) ^ 4 / (N : ℝ) ^ (1 / 4 : ℝ) := by
            rw [mul_div_assoc, ← Real.rpow_sub hN_pos,
              show (1 / 4 : ℝ) - 1 / 2 = -(1 / 4 : ℝ) by norm_num, Real.rpow_neg hN_pos.le]
            ring
    · have htend_r : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 4 : ℝ)) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
      simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp htend_r)
  -- Pick N₀ large enough for all quantitative conditions simultaneously
  have hlog_inf : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev1 : ∀ᶠ N : ℕ in Filter.atTop, (2 * W) ^ t ≤ N :=
    Filter.eventually_atTop.mpr ⟨(2 * W) ^ t, fun _ h => h⟩
  have hev2 : ∀ᶠ N : ℕ in Filter.atTop, 16 ≤ N := Filter.eventually_atTop.mpr ⟨16, fun _ h => h⟩
  have hev3 : ∀ᶠ N : ℕ in Filter.atTop, 100 ≤ Real.log (N : ℝ) :=
    hlog_inf.eventually (Filter.eventually_ge_atTop 100)
  have hev4 : ∀ᶠ N : ℕ in Filter.atTop,
      (Real.log (N : ℝ)) ^ 4 / Real.sqrt (N : ℝ) ≤ η / 100000 := by
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlogN_pow_div_sqrt) (η / 100000) (by positivity)
    refine Filter.eventually_atTop.mpr ⟨N₁, fun N hN => ?_⟩
    have hd := hN₁ N hN
    rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans hd.le
  have hev5 : ∀ᶠ N : ℕ in Filter.atTop, 4 / η ≤ (Nat.log 2 (N / 4) : ℝ) := by
    have hK_inf : Filter.Tendsto (fun N : ℕ => Nat.log 2 (N / 4)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop.mpr fun m => Filter.eventually_atTop.mpr ⟨4 * 2 ^ m, fun N hN =>
        Nat.le_log_of_pow_le (by norm_num) (by omega)⟩
    exact Filter.eventually_atTop.mpr (by
      obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hK_inf.eventually (Filter.eventually_ge_atTop ⌈4 / η⌉₊))
      exact ⟨N₂, fun N hN => (Nat.le_ceil _).trans (by exact_mod_cast hN₂ N hN)⟩)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hev1.and (hev2.and (hev3.and (hev4.and hev5))))
  refine ⟨r, max N₀ 16, by omega, fun N hN => ?_⟩
  have ⟨hN_W, hN_16, hN_log100, hN_decay, hN_K⟩ := hN₀ N ((le_max_left N₀ 16).trans hN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  -- Parameters z, K, M, P, V₁, rem
  set z : ℕ := ⌊(N : ℝ) ^ ((1 : ℝ) / (t : ℝ))⌋₊
  set K : ℕ := Nat.log 2 (N / 4)
  set M : ℕ := N - N / 2
  set P := (Finset.Ioc W z).filter Nat.Prime
  set V₁ : ℝ := ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))
  set rem : ℝ := ((z : ℝ) + 1) * (z : ℝ) ^ (8 * b + 16)
  have hz_ge_W : W ≤ z := by
    apply Nat.le_floor
    have h1 : ((2 * W : ℕ) : ℝ) ^ t ≤ (N : ℝ) := by exact_mod_cast hN_W
    have h2 : (W : ℝ) ≤ ((2 * W : ℕ) : ℝ) := by exact_mod_cast (by omega : W ≤ 2 * W)
    have ht_rpos : (0 : ℝ) < (t : ℝ) := by positivity
    calc (W : ℝ) ≤ (2 * W : ℕ) := h2
      _ = (((2 * W : ℕ) : ℝ) ^ t) ^ ((1 : ℝ) / (t : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            mul_one_div_cancel ht_rpos.ne', Real.rpow_one]
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / (t : ℝ)) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have hz_le_rpow : (z : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (t : ℝ)) := Nat.floor_le (by positivity)
  have hz_gt : N < (z + 1) ^ t := by
    have h1 : (N : ℝ) ^ ((1 : ℝ) / (t : ℝ)) < ((z + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have h2 : (N : ℝ) < ((z + 1 : ℕ) : ℝ) ^ t := by
      have ht_rpos : (0 : ℝ) < (t : ℝ) := by positivity
      calc (N : ℝ) = ((N : ℝ) ^ ((1 : ℝ) / (t : ℝ))) ^ t := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le,
                one_div_mul_cancel ht_rpos.ne', Real.rpow_one]
        _ < ((z + 1 : ℕ) : ℝ) ^ t := pow_lt_pow_left₀ h1 (by positivity) ht_pos.ne'
    exact_mod_cast h2
  have hz_pos : 0 < z := by omega
  have hlogz_le : Real.log (z : ℝ) ≤ Real.log (N : ℝ) / (t : ℝ) := by
    calc Real.log (z : ℝ)
        ≤ Real.log ((N : ℝ) ^ ((1 : ℝ) / (t : ℝ))) :=
          Real.log_le_log (by positivity) hz_le_rpow
      _ = Real.log (N : ℝ) / (t : ℝ) := by rw [Real.log_rpow hN_pos]; ring
  have hlogz_pos : 0 < Real.log (z : ℝ) :=
    (by linarith : 0 < Real.log (W : ℝ)).trans_le
      (Real.log_le_log (by positivity) (by exact_mod_cast hz_ge_W))
  -- Bounds on K = Nat.log 2 (N / 4)
  have hK_pow : ∀ k < K, 2 ^ k ≤ N / 2 := fun k hk => by
    have h1 : 2 ^ k ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hk.le
    have h2 : 2 ^ K ≤ N / 4 := Nat.pow_log_le_self 2 (by omega)
    omega
  have hK_ge1 : 1 ≤ K := by
    have : 2 ^ 1 ≤ N / 4 := by omega
    exact Nat.le_log_of_pow_le (by norm_num) this
  have hK_lo : Real.log (N : ℝ) / Real.log 2 - 4 ≤ (K : ℝ) := by
    have hlt : N / 4 < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) (N / 4)
    have hN_lt : (N : ℝ) < 8 * (2 : ℝ) ^ K := by
      have : N < 4 * 2 ^ (K + 1) := by omega
      have hr : (N : ℝ) < 4 * (2 : ℝ) ^ (K + 1) := by exact_mod_cast this
      rw [pow_succ] at hr; linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_lt : Real.log (N : ℝ) < Real.log 8 + (K : ℝ) * Real.log 2 := by
      calc Real.log (N : ℝ)
          < Real.log (8 * (2 : ℝ) ^ K) := Real.log_lt_log hN_pos hN_lt
        _ = Real.log 8 + Real.log ((2 : ℝ) ^ K) := Real.log_mul (by norm_num) (by positivity)
        _ = Real.log 8 + (K : ℝ) * Real.log 2 := by rw [Real.log_pow]
    have hlog8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have := (div_le_iff₀ hlog2_pos).mpr (by linarith : Real.log (N : ℝ) - 4 * Real.log 2 ≤ (K : ℝ) * Real.log 2)
    have heq : (Real.log (N : ℝ) - 4 * Real.log 2) / Real.log 2 = Real.log (N : ℝ) / Real.log 2 - 4 := by
      field_simp [hlog2_pos.ne']
    linarith
  have hK_hi : (K : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have h2K : (2 : ℝ) ^ K ≤ (N : ℝ) := by
      exact_mod_cast (Nat.pow_log_le_self 2 (by omega : N / 4 ≠ 0)).trans (Nat.div_le_self N 4)
    have hlog_le : (K : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
      calc (K : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ K) := (Real.log_pow 2 K).symm
        _ ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) h2K
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith
  -- Bounds on M and V₁
  have hM_lo : (N : ℝ) / 2 ≤ (M : ℝ) := by
    have : N ≤ 2 * M := by omega
    have hr : (N : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast this
    linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hV1_lo : 4 * (t : ℝ) / Real.log (N : ℝ) ≤ V₁ := by
    have hm := prod_one_sub_inv_prime_ge (W := W) (z := z) (by omega) hz_ge_W
    have hexp_ge : (1 / 10 : ℝ) ≤ Real.exp (-80 / Real.log (W : ℝ)) := by
      have harg : (-2 : ℝ) ≤ -80 / Real.log (W : ℝ) := by
        rw [le_div_iff₀ (by linarith : 0 < Real.log (W : ℝ))]; linarith
      have he2 : Real.exp (-2 : ℝ) ≥ (1 / 10 : ℝ) := by
        have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        have h2 : Real.exp 2 < 9 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
        have hmul : Real.exp (-2 : ℝ) * Real.exp 2 = 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (-2 : ℝ)]
      exact he2.trans (Real.exp_le_exp.mpr harg)
    have hratio : 40 * (t : ℝ) / Real.log (N : ℝ) ≤ Real.log (W : ℝ) / Real.log (z : ℝ) := by
      calc 40 * (t : ℝ) / Real.log (N : ℝ)
          = 40 / (Real.log (N : ℝ) / (t : ℝ)) := by field_simp [hlogN_pos.ne', (by positivity : (t : ℝ) ≠ 0)]
        _ ≤ Real.log (W : ℝ) / Real.log (z : ℝ) :=
            div_le_div₀ (by positivity) hW_log hlogz_pos hlogz_le
    calc 4 * (t : ℝ) / Real.log (N : ℝ)
        = (1 / 10 : ℝ) * (40 * (t : ℝ) / Real.log (N : ℝ)) := by ring
      _ ≤ Real.exp (-80 / Real.log (W : ℝ)) * (Real.log (W : ℝ) / Real.log (z : ℝ)) :=
          mul_le_mul hexp_ge hratio (by positivity) (Real.exp_pos _).le
      _ ≤ V₁ := hm
  have hV1_pos : 0 < V₁ := (by positivity : 0 < 4 * (t : ℝ) / Real.log (N : ℝ)).trans_le hV1_lo
  -- Bound rem ≤ 2 * √N and K^2 * rem / (M * V₁^2) ≤ η / 16
  have hrem_le : rem ≤ 2 * Real.sqrt (N : ℝ) := by
    have h1 : (z : ℝ) ^ (8 * b + 16) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      have hexp : ((8 * b + 16 : ℕ) : ℝ) / (t : ℝ) ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (t : ℝ))]
        have : (32 * (b + 2) : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_rem
        push_cast; linarith
      calc (z : ℝ) ^ (8 * b + 16)
          ≤ ((N : ℝ) ^ ((1 : ℝ) / (t : ℝ))) ^ (8 * b + 16) :=
            pow_le_pow_left₀ (by positivity) hz_le_rpow _
        _ = (N : ℝ) ^ (((8 * b + 16 : ℕ) : ℝ) / (t : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; ring_nf
        _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) hexp
    have h2 : (z : ℝ) + 1 ≤ 2 * (N : ℝ) ^ (1 / 4 : ℝ) := by
      have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_pos
      have ht4 : (1 : ℝ) / (t : ℝ) ≤ 1 / 4 := by
        apply one_div_le_one_div_of_le (by norm_num)
        have : (32 * (b + 2) : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_rem
        linarith
      have hzp : (z : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
        hz_le_rpow.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) ht4)
      linarith
    calc rem = ((z : ℝ) + 1) * (z : ℝ) ^ (8 * b + 16) := rfl
      _ ≤ (2 * (N : ℝ) ^ (1 / 4 : ℝ)) * (N : ℝ) ^ (1 / 4 : ℝ) :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = 2 * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ = 2 * Real.sqrt (N : ℝ) := by
          rw [← Real.rpow_add hN_pos, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num,
            ← Real.sqrt_eq_rpow]
  have hMV_lo : 8 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤ (M : ℝ) * V₁ ^ 2 := by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_pos
    have hV1_ge : 4 / Real.log (N : ℝ) ≤ V₁ :=
      (div_le_div_of_nonneg_right (by linarith only [ht1]) hlogN_pos.le).trans hV1_lo
    have hsq : 16 / (Real.log (N : ℝ)) ^ 2 ≤ V₁ ^ 2 := by
      have := mul_le_mul hV1_ge hV1_ge (by positivity) (by positivity)
      calc 16 / (Real.log (N : ℝ)) ^ 2 = (4 / Real.log (N : ℝ)) * (4 / Real.log (N : ℝ)) := by ring
        _ ≤ V₁ * V₁ := this
        _ = V₁ ^ 2 := by ring
    calc 8 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2
        = ((N : ℝ) / 2) * (16 / (Real.log (N : ℝ)) ^ 2) := by ring
      _ ≤ (M : ℝ) * V₁ ^ 2 := mul_le_mul hM_lo hsq (by positivity) hM_pos.le
  have hrem_bd_tiny : rem ≤ (M : ℝ) * V₁ ^ 2 * (η / 100000) := by
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
    have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
    have hdiv : rem / ((M : ℝ) * V₁ ^ 2) ≤ η / 100000 := by
      calc rem / ((M : ℝ) * V₁ ^ 2)
          ≤ (2 * Real.sqrt (N : ℝ)) / (8 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) :=
            div_le_div₀ (by positivity) hrem_le (by positivity) hMV_lo
        _ = (Real.log (N : ℝ)) ^ 2 / (4 * Real.sqrt (N : ℝ)) := by
            have heq : (2 * Real.sqrt (N : ℝ)) / (8 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) =
                (2 * Real.sqrt (N : ℝ)) / (8 * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) / (Real.log (N : ℝ)) ^ 2) := by
              rw [hsq]
            rw [heq]; field_simp [hsqrt_pos.ne', hlogN_pos.ne']; ring
        _ ≤ (Real.log (N : ℝ)) ^ 4 / Real.sqrt (N : ℝ) := by
            have hl1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by linarith
            have hle : (Real.log (N : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 4 :=
              pow_le_pow_right₀ hl1 (by omega : 2 ≤ 4)
            calc (Real.log (N : ℝ)) ^ 2 / (4 * Real.sqrt (N : ℝ))
                ≤ (Real.log (N : ℝ)) ^ 2 / Real.sqrt (N : ℝ) := by gcongr; linarith
              _ ≤ (Real.log (N : ℝ)) ^ 4 / Real.sqrt (N : ℝ) := by gcongr
        _ ≤ η / 100000 := hN_decay
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (M : ℝ) * V₁ ^ 2)).mp hdiv |>.trans_eq (mul_comm _ _)
  have hKrem_le : (K : ℝ) * rem ≤ (M : ℝ) * (K : ℝ) * V₁ * η / 16 := by
    have hV1_le1 : V₁ ≤ 1 := by
      calc V₁ = ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)) := rfl
        _ ≤ ∏ _p ∈ P, (1 : ℝ) := Finset.prod_le_prod₀ (fun p hp => by
            have hp_gt : W < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
            have : (1 : ℝ) / (p : ℝ) ≤ 1 := (div_le_one (by exact_mod_cast (by omega : 0 < p))).mpr
              (by exact_mod_cast (by omega : 1 ≤ p))
            linarith) fun p _ => sub_le_self 1 (by positivity)
        _ = 1 := by simp
    have hV1_sq : V₁ ^ 2 ≤ V₁ := by
      simpa [sq] using mul_le_mul_of_nonneg_left hV1_le1 hV1_pos.le
    have hrem_le16 : rem ≤ (M : ℝ) * V₁ * (η / 16) := by
      have h1 : η / 100000 ≤ η / 16 := by linarith only [hη_pos]
      calc rem ≤ (M : ℝ) * V₁ ^ 2 * (η / 100000) := hrem_bd_tiny
        _ ≤ (M : ℝ) * V₁ * (η / 16) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hV1_sq hM_pos.le) h1 (by positivity) (by positivity)
    calc (K : ℝ) * rem ≤ (K : ℝ) * ((M : ℝ) * V₁ * (η / 16)) :=
          mul_le_mul_of_nonneg_left hrem_le16 (Nat.cast_nonneg K)
      _ = (M : ℝ) * (K : ℝ) * V₁ * η / 16 := by ring
  -- Lower bound on K * V₁: K * V₁ ≥ 1 / η
  have hKV1_ge : 1 / η ≤ (K : ℝ) * V₁ := by
    have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hK_ge : Real.log (N : ℝ) / 2 ≤ (K : ℝ) := by
      have h1 : Real.log (N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 :=
        (le_div_iff₀ (Real.log_pos (by norm_num))).mpr (by nlinarith)
      linarith
    calc 1 / η ≤ 2 * (t : ℝ) := by
          have : 0 < 1 / η := by positivity
          have h16 : 16 * (1 / η) = 16 / η := by ring
          linarith only [ht_mean, this, h16]
      _ = (Real.log (N : ℝ) / 2) * (4 * (t : ℝ) / Real.log (N : ℝ)) := by
          field_simp [hlogN_pos.ne']; ring
      _ ≤ (K : ℝ) * V₁ := mul_le_mul hK_ge hV1_lo (by positivity) (by linarith)
  -- Representation count Rep(m) for m ∈ A = Ioc (N / 2) N
  let A := Finset.Ioc (N / 2) N
  let Rep (m : ℕ) : ℝ :=
    ((Finset.range K).filter (fun k => ∀ p ∈ P, ¬ p ∣ m - 2 ^ k)).card
  let Good := A.filter (fun m => 0 < Rep m)
  have hGood_sub : Good ⊆ A.filter (fun m => m ∈ Erdos851.TwoPowAddSet r) := by
    intro m hm
    have ⟨hmA, hpos⟩ := Finset.mem_filter.mp hm
    have hcard_pos : 0 < ((Finset.range K).filter (fun k => ∀ p ∈ P, ¬ p ∣ m - 2 ^ k)).card := by
      dsimp only [Rep] at hpos
      exact_mod_cast hpos
    obtain ⟨k, hk⟩ := Finset.card_pos.mp hcard_pos
    have ⟨hk_lt, hsift⟩ := Finset.mem_filter.mp hk
    have hk_pow : 2 ^ k < m := by
      have := hK_pow k (Finset.mem_range.mp hk_lt)
      have := (Finset.mem_Ioc.mp hmA).1
      omega
    exact Finset.mem_filter.mpr ⟨hmA,
      sifted_mem_twoPowAddSet hz_gt hk_pow (Finset.mem_Ioc.mp hmA).2 hsift⟩
  -- 1st moment lower bound: ∑_{m ∈ A} Rep(m) ≥ M * K * V₁ * (1 - 2η)
  have hS1 : (M : ℝ) * (K : ℝ) * V₁ * (1 - 2 * η) ≤ ∑ m ∈ A, Rep m := by
    have hswap : ∑ m ∈ A, Rep m =
        ∑ k ∈ Finset.range K,
          ((A.filter (fun m => ∀ p ∈ P, ¬ p ∣ m - 2 ^ k)).card : ℝ) := by
      dsimp only [Rep]
      have h1 : ∀ m, (((Finset.range K).filter (fun k => ∀ p ∈ P, ¬ p ∣ m - 2 ^ k)).card : ℝ) =
          ∑ k ∈ Finset.range K, if (∀ p ∈ P, ¬ p ∣ m - 2 ^ k) then (1 : ℝ) else 0 := fun m => by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl fun m _ => h1 m, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hswap]
    have hsum_lo : ∑ k ∈ Finset.range K, ((M : ℝ) * V₁ * (1 - err) - rem) ≤
        ∑ k ∈ Finset.range K, ((A.filter (fun m => ∀ p ∈ P, ¬ p ∣ m - 2 ^ k)).card : ℝ) :=
      Finset.sum_le_sum fun k hk =>
        card_sifted_1d_lower hW_log hz_ge_W hb12 hη_small (hK_pow k (Finset.mem_range.mp hk))
    have hconst : ∑ _k ∈ Finset.range K, ((M : ℝ) * V₁ * (1 - err) - rem) =
        (M : ℝ) * (K : ℝ) * V₁ * (1 - err) - (K : ℝ) * rem := by
      simp [Finset.sum_const, nsmul_eq_mul]; ring
    have herr_cmp : (M : ℝ) * (K : ℝ) * V₁ * (1 - 2 * η) ≤
        (M : ℝ) * (K : ℝ) * V₁ * (1 - err) - (K : ℝ) * rem := by
      have hMVK_nn : 0 ≤ (M : ℝ) * (K : ℝ) * V₁ := by positivity
      nlinarith
    linarith
  -- 2nd moment upper bound: ∑_{m ∈ A} Rep(m)^2 ≤ M * K^2 * V₁^2 * (1 + 6η)
  have hS2 : ∑ m ∈ A, (Rep m) ^ 2 ≤ (M : ℝ) * (K : ℝ) ^ 2 * V₁ ^ 2 * (1 + 6 * η) := by
    have hsq_split : ∑ m ∈ A, (Rep m) ^ 2 =
        (∑ m ∈ A, Rep m) +
        2 * ∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p => p.1 < p.2),
          ((A.filter (fun m => (∀ q ∈ P, ¬ q ∣ m - 2 ^ p.1) ∧
                               (∀ q ∈ P, ¬ q ∣ m - 2 ^ p.2))).card : ℝ) := by
      have hpt : ∀ m, (Rep m) ^ 2 = Rep m +
          2 * ∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p => p.1 < p.2),
            if (∀ q ∈ P, ¬ q ∣ m - 2 ^ p.1) ∧ (∀ q ∈ P, ¬ q ∣ m - 2 ^ p.2)
            then (1 : ℝ) else 0 := by
        intro m
        let S := (Finset.range K).filter (fun k => ∀ q ∈ P, ¬ q ∣ m - 2 ^ k)
        have hS_eq : Rep m = (S.card : ℝ) := rfl
        have hpair : ∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p => p.1 < p.2),
            (if (∀ q ∈ P, ¬ q ∣ m - 2 ^ p.1) ∧ (∀ q ∈ P, ¬ q ∣ m - 2 ^ p.2)
              then (1 : ℝ) else 0) =
            (((S ×ˢ S).filter (fun p => p.1 < p.2)).card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext ⟨k₁, k₂⟩; simp [S, and_assoc, and_left_comm, and_comm]
        rw [hS_eq, hpair]
        have hpart_nat : S.card * S.card = S.card + 2 * ((S ×ˢ S).filter (fun p => p.1 < p.2)).card := by
          let diag := (S ×ˢ S).filter (fun p => p.1 = p.2)
          let lt_s := (S ×ˢ S).filter (fun p => p.1 < p.2)
          let gt_s := (S ×ˢ S).filter (fun p => p.2 < p.1)
          have hcard_eq : (S ×ˢ S).card = diag.card + lt_s.card + gt_s.card := by
            have h1 : S ×ˢ S = diag ∪ (lt_s ∪ gt_s) := by
              ext ⟨a, b⟩; simp only [diag, lt_s, gt_s, Finset.mem_union, Finset.mem_filter]
              constructor
              · intro h; rcases lt_trichotomy a b with hlt | heq | hgt
                · exact Or.inr (Or.inl ⟨h, hlt⟩)
                · exact Or.inl ⟨h, heq⟩
                · exact Or.inr (Or.inr ⟨h, hgt⟩)
              · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            have hd1 : Disjoint diag (lt_s ∪ gt_s) := Finset.disjoint_left.mpr fun p h1 h2 => by
              have he := (Finset.mem_filter.mp h1).2
              rcases Finset.mem_union.mp h2 with hlt | hgt
              · exact absurd he (Finset.mem_filter.mp hlt).2.ne
              · exact absurd he (Finset.mem_filter.mp hgt).2.ne'
            have hd2 : Disjoint lt_s gt_s := Finset.disjoint_left.mpr fun p h1 h2 =>
              Nat.lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
            rw [h1, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]; omega
          have hdiag : diag.card = S.card := by
            refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
            · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
            · intro p₁ hp₁ p₂ hp₂ h
              ext
              · exact h
              · rw [← (Finset.mem_filter.mp hp₁).2, ← (Finset.mem_filter.mp hp₂).2, h]
            · intro a ha; exact ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ha⟩, rfl⟩, rfl⟩
          have hsym : gt_s.card = lt_s.card := by
            refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
            · intro ⟨a, b⟩ hp
              have ⟨hpr, hlt⟩ := Finset.mem_filter.mp hp
              have ⟨ha, hb⟩ := Finset.mem_product.mp hpr
              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hlt⟩
            · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
              have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
              subst h1; subst h2; rfl
            · intro ⟨a, b⟩ hp
              have ⟨hpr, hlt⟩ := Finset.mem_filter.mp hp
              have ⟨ha, hb⟩ := Finset.mem_product.mp hpr
              exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hlt⟩, rfl⟩
          rw [Finset.card_product, hdiag, hsym] at hcard_eq
          dsimp only [lt_s] at hcard_eq
          omega
        have hr : ((S.card * S.card : ℕ) : ℝ) =
            (S.card : ℝ) + 2 * (((S ×ˢ S).filter (fun p => p.1 < p.2)).card : ℝ) := by
          exact_mod_cast hpart_nat
        push_cast at hr; linarith
      rw [Finset.sum_congr rfl fun m _ => hpt m, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_comm]
      congr 2; refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsq_split]
    -- Bound the diagonal sum ∑ Rep(m) ≤ M * K * V₁ * (1 + err) + K * rem
    have hdiag_up : ∑ m ∈ A, Rep m ≤ (M : ℝ) * (K : ℝ) * V₁ * (1 + err) + (K : ℝ) * rem := by
      have hswap : ∑ m ∈ A, Rep m =
          ∑ k ∈ Finset.range K, ((A.filter (fun m => ∀ p ∈ P, ¬ p ∣ m - 2 ^ k)).card : ℝ) := by
        dsimp only [Rep]
        have h1 : ∀ m, (((Finset.range K).filter (fun k => ∀ p ∈ P, ¬ p ∣ m - 2 ^ k)).card : ℝ) =
            ∑ k ∈ Finset.range K, if (∀ p ∈ P, ¬ p ∣ m - 2 ^ k) then (1 : ℝ) else 0 := fun m => by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [Finset.sum_congr rfl fun m _ => h1 m, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hswap]
      have hup_k : ∀ k ∈ Finset.range K,
          ((A.filter (fun m => ∀ p ∈ P, ¬ p ∣ m - 2 ^ k)).card : ℝ) ≤
            (M : ℝ) * V₁ * (1 + err) + rem := by
        intro k hk
        have hk_pow : 2 ^ k ≤ N / 2 := hK_pow k (Finset.mem_range.mp hk)
        have hrem1 : ∀ s : Finset ℕ, s ⊆ P →
            |((A.filter (fun m => (∏ p ∈ s, p) ∣ m - 2 ^ k)).card : ℝ) -
              (A.card : ℝ) * (∏ p ∈ s, ((1 : ℕ) : ℝ) / (p : ℝ))| ≤
            ∏ p ∈ s, ((1 : ℕ) : ℝ) := by
          intro s hs
          have hpr : ∀ p ∈ s, p.Prime := fun p hp => (Finset.mem_filter.mp (hs hp)).2
          let R (p : ℕ) : Finset ℕ := {(2 ^ k) % p}
          have hR : ∀ p ∈ s, R p ⊆ Finset.range p := fun p hp x hx => by
            rw [Finset.mem_singleton.mp hx]; exact Finset.mem_range.mpr (Nat.mod_lt _ (hpr p hp).pos)
          have hfilt : A.filter (fun m => (∏ p ∈ s, p) ∣ m - 2 ^ k) =
              A.filter (fun m => ∀ p ∈ s, m % p ∈ R p) := by
            ext m; simp only [Finset.mem_filter, R, Finset.mem_singleton]
            refine and_congr_right fun hm => ?_
            have hle : 2 ^ k ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
            constructor
            · intro hdvd p hp
              exact ((Nat.modEq_iff_dvd' hle).mpr (dvd_trans (Finset.dvd_prod_of_mem _ hp) hdvd)).symm
            · intro hall
              exact Finset.prod_primes_dvd (m - 2 ^ k) (fun p hp => (hpr p hp).prime)
                fun p hp => (Nat.modEq_iff_dvd' hle).mp (hall p hp).symm
          rw [hfilt]; simpa [R, A, Nat.card_Ioc] using card_Ioc_crt_sub_le (N / 2) N (Nat.div_le_self N 2) s hpr R hR
        have hb := (brun_sieve_bounds (A := A) (f := fun m => m - 2 ^ k)
          (ν := fun _ => 1) hW_log hz_ge_W hb12 (fun _ _ => by norm_num) hrem1 hη_small).1
        simpa [P, V₁, err, rem, A, Nat.card_Ioc] using hb
      calc ∑ k ∈ Finset.range K, ((A.filter (fun m => ∀ p ∈ P, ¬ p ∣ m - 2 ^ k)).card : ℝ)
          ≤ ∑ _k ∈ Finset.range K, ((M : ℝ) * V₁ * (1 + err) + rem) := Finset.sum_le_sum hup_k
        _ = (M : ℝ) * (K : ℝ) * V₁ * (1 + err) + (K : ℝ) * rem := by simp; ring
    have hdiag_final : ∑ m ∈ A, Rep m ≤ (M : ℝ) * (K : ℝ) ^ 2 * V₁ ^ 2 * (1.5 * η) := by
      have h1 : (M : ℝ) * (K : ℝ) * V₁ * (1 + err) ≤ (M : ℝ) * (K : ℝ) ^ 2 * V₁ ^ 2 * (1.1 * η) := by
        have h1_err : 1 + err ≤ 1.1 := by linarith only [herr_le, hη_lt]
        have hKV_inv : 1 ≤ η * ((K : ℝ) * V₁) := by
          have := (div_le_iff₀ hη_pos).mp hKV1_ge; linarith only [this]
        have hMVK_nn : 0 ≤ (M : ℝ) * (K : ℝ) * V₁ :=
          mul_nonneg (mul_nonneg hM_pos.le (Nat.cast_nonneg K)) hV1_pos.le
        calc (M : ℝ) * (K : ℝ) * V₁ * (1 + err)
            ≤ (M : ℝ) * (K : ℝ) * V₁ * 1.1 := mul_le_mul_of_nonneg_left h1_err hMVK_nn
          _ = ((M : ℝ) * (K : ℝ) * V₁ * 1.1) * 1 := by ring
          _ ≤ ((M : ℝ) * (K : ℝ) * V₁ * 1.1) * (η * ((K : ℝ) * V₁)) :=
              mul_le_mul_of_nonneg_left hKV_inv (mul_nonneg hMVK_nn (by norm_num))
          _ = (M : ℝ) * (K : ℝ) ^ 2 * V₁ ^ 2 * (1.1 * η) := by ring
      have h2 : (K : ℝ) * rem ≤ (M : ℝ) * (K : ℝ) ^ 2 * V₁ ^ 2 * (0.4 * η) := by
        have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge1
        have hK_le_K2 : (K : ℝ) ≤ (K : ℝ) ^ 2 := by
          simpa [sq] using mul_le_mul_of_nonneg_right hK1 (Nat.cast_nonneg K)
        have hc : η / 100000 ≤ 0.4 * η := by linarith only [hη_pos]
        calc (K : ℝ) * rem
            ≤ (K : ℝ) * ((M : ℝ) * V₁ ^ 2 * (η / 100000)) :=
              mul_le_mul_of_nonneg_left hrem_bd_tiny (Nat.cast_nonneg K)
          _ ≤ (K : ℝ) ^ 2 * ((M : ℝ) * V₁ ^ 2 * (0.4 * η)) :=
              mul_le_mul hK_le_K2 (mul_le_mul_of_nonneg_left hc (by positivity))
                (by positivity) (by positivity)
          _ = (M : ℝ) * (K : ℝ) ^ 2 * V₁ ^ 2 * (0.4 * η) := by ring
      linarith
    -- Bound the off-diagonal sum using card_sifted_2d_upper + Romanoff average!
    have hoff_up : 2 * ∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p => p.1 < p.2),
          ((A.filter (fun m => (∀ q ∈ P, ¬ q ∣ m - 2 ^ p.1) ∧
                               (∀ q ∈ P, ¬ q ∣ m - 2 ^ p.2))).card : ℝ) ≤
        (M : ℝ) * (K : ℝ) ^ 2 * V₁ ^ 2 * (1 + 4 * η) + (K : ℝ) ^ 2 * rem := by
      let f_rom (h : ℕ) : ℝ :=
        ∏ q ∈ (Finset.Ioc W z).filter (fun q => q.Prime ∧ q ∣ 2 ^ h - 1),
          (1 + (1 : ℝ) / ((q : ℝ) - 1))
      have hfrom_ge1 : ∀ h : ℕ, 1 ≤ f_rom h := fun h => by
        have h1 : (1 : ℝ) =
            ∏ _q ∈ (Finset.Ioc W z).filter (fun q => q.Prime ∧ q ∣ 2 ^ h - 1), (1 : ℝ) := by simp
        rw [h1]
        exact Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun q hq => by
          have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.1.two_le
          have : 0 ≤ (1 : ℝ) / ((q : ℝ) - 1) := div_nonneg zero_le_one (by linarith only [hq2])
          linarith only [this]
      have hrom_bd : ∑ h ∈ Finset.Ico 1 K, f_rom h ≤ (K : ℝ) * (1 + η) := by
        have := hrom W z K hW_ge_W0 hK_ge1
        exact (div_le_iff₀ (by positivity : (0 : ℝ) < (K : ℝ))).mp this |>.trans_eq (mul_comm _ _)
      have hrom_ex : ∑ h ∈ Finset.Ico 1 K, (f_rom h - 1) ≤ (K : ℝ) * η + 1 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
        have : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub hK_ge1]; norm_num
        linarith
      have hstep1 : ∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p => p.1 < p.2),
            ((A.filter (fun m => (∀ q ∈ P, ¬ q ∣ m - 2 ^ p.1) ∧
                                 (∀ q ∈ P, ¬ q ∣ m - 2 ^ p.2))).card : ℝ) ≤
          ∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p => p.1 < p.2),
            ((M : ℝ) * V₁ ^ 2 * f_rom (p.2 - p.1) * (1 + err) + rem) := by
        refine Finset.sum_le_sum fun ⟨k₁, k₂⟩ hp => ?_
        have ⟨hprod, h12⟩ := Finset.mem_filter.mp hp
        have ⟨_, hk₂⟩ := Finset.mem_product.mp hprod
        have h2d := card_sifted_2d_upper hW_log hz_ge_W hb12 hη_small h12 (hK_pow k₂ (Finset.mem_range.mp hk₂))
        have hfilt_eq : P.filter (fun q => q ∣ 2 ^ (k₂ - k₁) - 1) =
            (Finset.Ioc W z).filter (fun q => q.Prime ∧ q ∣ 2 ^ (k₂ - k₁) - 1) := by
          ext q; simp [P, and_assoc]
        simpa [P, V₁, err, rem, M, A, f_rom, hfilt_eq] using h2d
      have hrom_pairs_ex : ∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p => p.1 < p.2),
            (f_rom (p.2 - p.1) - 1) ≤ (K : ℝ) * ∑ h ∈ Finset.Ico 1 K, (f_rom h - 1) := by
        have hmap : ∀ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p => p.1 < p.2),
            (p.1, p.2 - p.1) ∈ Finset.range K ×ˢ Finset.Ico 1 K := by
          intro ⟨k₁, k₂⟩ hp
          have ⟨hpr, h12⟩ := Finset.mem_filter.mp hp
          have ⟨hk₁, hk₂⟩ := Finset.mem_product.mp hpr
          rw [Finset.mem_range] at hk₁ hk₂
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk₁, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
        have hinj : Set.InjOn (fun p : ℕ × ℕ => (p.1, p.2 - p.1))
            (((Finset.range K ×ˢ Finset.range K).filter (fun p => p.1 < p.2)) : Set (ℕ × ℕ)) := by
          intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
          have ha : a₁ = a₂ := congrArg Prod.fst heq
          have hd : b₁ - a₁ = b₂ - a₂ := congrArg Prod.snd heq
          have hl1 := (Finset.mem_filter.mp h₁).2
          have hl2 := (Finset.mem_filter.mp h₂).2
          subst ha; congr 1; omega
        calc ∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p => p.1 < p.2),
                (f_rom (p.2 - p.1) - 1)
            = ∑ q ∈ ((Finset.range K ×ˢ Finset.range K).filter (fun p => p.1 < p.2)).image
                (fun p => (p.1, p.2 - p.1)), (f_rom q.2 - 1) := by
              rw [Finset.sum_image hinj]
          _ ≤ ∑ q ∈ Finset.range K ×ˢ Finset.Ico 1 K, (f_rom q.2 - 1) :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => by
                obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq; exact hmap p hp) fun q _ _ => by
                linarith [hfrom_ge1 q.2]
          _ = (K : ℝ) * ∑ h ∈ Finset.Ico 1 K, (f_rom h - 1) := by
              rw [Finset.sum_product]; simp [Finset.sum_const, nsmul_eq_mul]; ring
      have hcard_pairs : 2 * (((Finset.range K ×ˢ Finset.range K).filter (fun p => p.1 < p.2)).card) ≤ K * K := by
        let lt_s := (Finset.range K ×ˢ Finset.range K).filter (fun p => p.1 < p.2)
        let gt_s := (Finset.range K ×ˢ Finset.range K).filter (fun p => p.2 < p.1)
        have hdisj : Disjoint lt_s gt_s := Finset.disjoint_left.mpr fun p h1 h2 =>
          Nat.lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hsym : gt_s.card = lt_s.card :=
          Finset.card_bij (fun p _ => (p.2, p.1))
            (fun ⟨a, b⟩ hp => by
              have ⟨hpr, hlt⟩ := Finset.mem_filter.mp hp
              have ⟨ha, hb⟩ := Finset.mem_product.mp hpr
              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hlt⟩)
            (fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h => by
              have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
              subst h1; subst h2; rfl)
            (fun ⟨a, b⟩ hp => by
              have ⟨hpr, hlt⟩ := Finset.mem_filter.mp hp
              have ⟨ha, hb⟩ := Finset.mem_product.mp hpr
              exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hlt⟩, rfl⟩)
        have hsub : lt_s ∪ gt_s ⊆ Finset.range K ×ˢ Finset.range K :=
          Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj, hsym, Finset.card_product, Finset.card_range] at hle
        dsimp only [lt_s] at hle
        omega
      have hcard_pairs_r :
          2 * ((((Finset.range K ×ˢ Finset.range K).filter (fun p => p.1 < p.2)).card) : ℝ) ≤ (K : ℝ) ^ 2 := by
        have hr : (2 * (((Finset.range K ×ˢ Finset.range K).filter (fun p => p.1 < p.2)).card) : ℕ) ≤
            (K * K : ℕ) := hcard_pairs
        have := (Nat.cast_le (α := ℝ)).mpr hr
        push_cast at this; linarith
      have h2_rom_sum : 2 * ∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p => p.1 < p.2),
            f_rom (p.2 - p.1) ≤ (K : ℝ) ^ 2 * (1 + 2.5 * η) := by
        have hsplit : ∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p => p.1 < p.2),
            f_rom (p.2 - p.1) =
            ((((Finset.range K ×ˢ Finset.range K).filter (fun p => p.1 < p.2)).card) : ℝ) +
            ∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p => p.1 < p.2),
              (f_rom (p.2 - p.1) - 1) := by
          rw [show (∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p => p.1 < p.2),
              f_rom (p.2 - p.1)) =
              ∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p => p.1 < p.2),
                ((1 : ℝ) + (f_rom (p.2 - p.1) - 1)) from Finset.sum_congr rfl fun _ _ => by ring,
            Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hK_bd : 4 ≤ (K : ℝ) * η := by
          have := (div_le_iff₀ hη_pos).mp hN_K; linarith only [this]
        have h2K : 2 * (K : ℝ) ≤ (K : ℝ) ^ 2 * (0.5 * η) := by
          have hmul := mul_le_mul_of_nonneg_left hK_bd (show 0 ≤ (K : ℝ) * 0.5 by positivity)
          linarith only [hmul]
        have h2ex : 2 * ∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p => p.1 < p.2),
              (f_rom (p.2 - p.1) - 1) ≤ (K : ℝ) ^ 2 * (2.5 * η) := by
          have h1 := mul_le_mul_of_nonneg_left hrom_ex (show 0 ≤ (K : ℝ) by positivity)
          have h2 : ∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p => p.1 < p.2),
              (f_rom (p.2 - p.1) - 1) ≤ (K : ℝ) * ((K : ℝ) * η + 1) :=
            hrom_pairs_ex.trans h1
          linarith only [h2, h2K]
        rw [hsplit]
        linarith only [hcard_pairs_r, h2ex]
      calc 2 * ∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p => p.1 < p.2),
              ((A.filter (fun m => (∀ q ∈ P, ¬ q ∣ m - 2 ^ p.1) ∧
                                   (∀ q ∈ P, ¬ q ∣ m - 2 ^ p.2))).card : ℝ)
          ≤ 2 * ∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p => p.1 < p.2),
              ((M : ℝ) * V₁ ^ 2 * f_rom (p.2 - p.1) * (1 + err) + rem) := by gcongr
        _ = ((M : ℝ) * V₁ ^ 2 * (1 + err)) *
              (2 * ∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p => p.1 < p.2), f_rom (p.2 - p.1)) +
            2 * ((((Finset.range K ×ˢ Finset.range K).filter (fun p => p.1 < p.2)).card) : ℝ) * rem := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
            have hfac : ∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p => p.1 < p.2),
                (M : ℝ) * V₁ ^ 2 * f_rom (p.2 - p.1) * (1 + err) =
                ((M : ℝ) * V₁ ^ 2 * (1 + err)) *
                  ∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p => p.1 < p.2), f_rom (p.2 - p.1) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            rw [hfac]; ring
        _ ≤ ((M : ℝ) * V₁ ^ 2 * (1 + err)) * ((K : ℝ) ^ 2 * (1 + 2.5 * η)) + (K : ℝ) ^ 2 * rem := by
            have h1 := mul_le_mul_of_nonneg_left h2_rom_sum (by positivity : 0 ≤ (M : ℝ) * V₁ ^ 2 * (1 + err))
            have h2 := mul_le_mul_of_nonneg_right hcard_pairs_r (by positivity : 0 ≤ rem)
            linarith only [h1, h2]
        _ ≤ (M : ℝ) * (K : ℝ) ^ 2 * V₁ ^ 2 * (1 + 4 * η) + (K : ℝ) ^ 2 * rem := by
            have hprod : (1 + err) * (1 + 2.5 * η) ≤ 1 + 4 * η := by
              nlinarith only [herr_le, hη_pos, hη_lt]
            have h1 := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ (M : ℝ) * (K : ℝ) ^ 2 * V₁ ^ 2)
            linarith only [h1]
    have hrem_sq_tiny : (K : ℝ) ^ 2 * rem ≤ (M : ℝ) * (K : ℝ) ^ 2 * V₁ ^ 2 * (0.5 * η) := by
      have hc : η / 100000 ≤ 0.5 * η := by linarith only [hη_pos]
      calc (K : ℝ) ^ 2 * rem
          ≤ (K : ℝ) ^ 2 * ((M : ℝ) * V₁ ^ 2 * (η / 100000)) :=
            mul_le_mul_of_nonneg_left hrem_bd_tiny (sq_nonneg _)
        _ = (M : ℝ) * (K : ℝ) ^ 2 * V₁ ^ 2 * (η / 100000) := by ring
        _ ≤ (M : ℝ) * (K : ℝ) ^ 2 * V₁ ^ 2 * (0.5 * η) :=
            mul_le_mul_of_nonneg_left hc (by positivity)
    linarith only [hdiag_final, hoff_up, hrem_sq_tiny]
  -- Cauchy–Schwarz: (∑_{m ∈ Good} Rep m)^2 ≤ Good.card * (∑_{m ∈ Good} Rep(m)^2)
  have hCS : (∑ m ∈ A, Rep m) ^ 2 ≤ (Good.card : ℝ) * ∑ m ∈ A, (Rep m) ^ 2 := by
    have heq1 : ∑ m ∈ A, Rep m = ∑ m ∈ Good, Rep m := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun m hmA hmG => ?_
      have hnp : ¬ (0 < Rep m) := fun h => hmG (Finset.mem_filter.mpr ⟨hmA, h⟩)
      have hnn : 0 ≤ Rep m := Nat.cast_nonneg _
      linarith only [hnp, hnn]
    have hle2 : ∑ m ∈ Good, (Rep m) ^ 2 ≤ ∑ m ∈ A, (Rep m) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    rw [heq1]
    have hcs : (∑ m ∈ Good, Rep m) ^ 2 ≤ (Good.card : ℝ) * ∑ m ∈ Good, (Rep m) ^ 2 := by
      have hnn : 0 ≤ ∑ i ∈ Good, ∑ j ∈ Good, (Rep i - Rep j) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ i ∈ Good, ∑ j ∈ Good, (Rep i - Rep j) ^ 2 =
          2 * ((Good.card : ℝ) * ∑ i ∈ Good, (Rep i) ^ 2 - (∑ i ∈ Good, Rep i) ^ 2) := by
        have h1 : ∀ i, ∑ j ∈ Good, (Rep i - Rep j) ^ 2 =
            (Good.card : ℝ) * (Rep i) ^ 2 - 2 * Rep i * (∑ j ∈ Good, Rep j) +
              ∑ j ∈ Good, (Rep j) ^ 2 := fun i => by
          have : ∑ j ∈ Good, (Rep i - Rep j) ^ 2 =
              ∑ j ∈ Good, ((Rep i) ^ 2 - 2 * Rep i * Rep j + (Rep j) ^ 2) :=
            Finset.sum_congr rfl fun _ _ => by ring
          rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            nsmul_eq_mul, ← Finset.mul_sum]
        rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
        ring
      linarith only [hnn, hexp]
    exact hcs.trans (mul_le_mul_of_nonneg_left hle2 (Nat.cast_nonneg _))
  -- Combine: Good.card ≥ (1 - ε/2) * M
  have hGood_ge : (1 - ε / 2) * (M : ℝ) ≤ (Good.card : ℝ) := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_ge1
    have hMKV : 0 < (M : ℝ) * (K : ℝ) ^ 2 * V₁ ^ 2 :=
      mul_pos (mul_pos hM_pos (pow_pos hK_pos 2)) (pow_pos hV1_pos 2)
    have hS2_pos : 0 < (M : ℝ) * (K : ℝ) ^ 2 * V₁ ^ 2 * (1 + 6 * η) :=
      mul_pos hMKV (by linarith only [hη_pos])
    have hS1_nn : 0 ≤ (M : ℝ) * (K : ℝ) * V₁ * (1 - 2 * η) :=
      mul_nonneg (mul_nonneg (mul_nonneg hM_pos.le hK_pos.le) hV1_pos.le)
        (by linarith only [hη_lt])
    have hS1_sq : ((M : ℝ) * (K : ℝ) * V₁ * (1 - 2 * η)) ^ 2 ≤
        (Good.card : ℝ) * ((M : ℝ) * (K : ℝ) ^ 2 * V₁ ^ 2 * (1 + 6 * η)) := by
      calc ((M : ℝ) * (K : ℝ) * V₁ * (1 - 2 * η)) ^ 2
          ≤ (∑ m ∈ A, Rep m) ^ 2 := pow_le_pow_left₀ hS1_nn hS1 2
        _ ≤ (Good.card : ℝ) * ∑ m ∈ A, (Rep m) ^ 2 := hCS
        _ ≤ (Good.card : ℝ) * ((M : ℝ) * (K : ℝ) ^ 2 * V₁ ^ 2 * (1 + 6 * η)) :=
            mul_le_mul_of_nonneg_left hS2 (Nat.cast_nonneg _)
    have hratio : (1 - ε / 2) * (1 + 6 * η) ≤ (1 - 2 * η) ^ 2 := by
      have hεη : ε = 32 * η := by dsimp only [η]; ring
      rw [hεη]; nlinarith only [hη_pos, hη_lt]
    have hstep : (1 - ε / 2) * (M : ℝ) * ((M : ℝ) * (K : ℝ) ^ 2 * V₁ ^ 2 * (1 + 6 * η)) ≤
        ((M : ℝ) * (K : ℝ) * V₁ * (1 - 2 * η)) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hratio (mul_nonneg hM_pos.le hMKV.le)
      linarith only [hmul]
    exact le_of_mul_le_mul_right (hstep.trans hS1_sq) hS2_pos
  exact hGood_ge.trans (by exact_mod_cast Finset.card_le_card hGood_sub)

/-! ### Strong induction to full-interval lower density -/

theorem erdos_851 (ε : ℝ) (hε : ε ∈ Set.Ioo 0 1) :
    ∃ r, 1 - ε ≤ (Erdos851.TwoPowAddSet r).lowerDensity := by
  obtain ⟨r, N₀, hN₀_ge2, hdyadic⟩ := dyadic_density_lower hε
  refine ⟨r, ?_⟩
  let S := Erdos851.TwoPowAddSet r
  -- 5-line strong induction: ∀ N, (1 - ε / 2) * N - N₀ ≤ #{m ∈ Icc 1 N | m ∈ S}
  have hind : ∀ N : ℕ, (1 - ε / 2) * (N : ℝ) - (N₀ : ℝ) ≤
      (((Finset.Icc 1 N).filter (fun m => m ∈ S)).card : ℝ) := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      by_cases hlt : N < N₀
      · have h1 : (1 - ε / 2) * (N : ℝ) ≤ (N : ℝ) := by nlinarith [hε.1]
        have h2 : (N : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hlt.le
        have hnn : 0 ≤ (((Finset.Icc 1 N).filter (fun m => m ∈ S)).card : ℝ) := by positivity
        linarith
      · push Not at hlt
        have hsplit : (Finset.Icc 1 N).filter (fun m => m ∈ S) =
            (Finset.Icc 1 (N / 2)).filter (fun m => m ∈ S) ∪
            (Finset.Ioc (N / 2) N).filter (fun m => m ∈ S) := by
          ext m; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hm⟩
            by_cases hd : m ≤ N / 2
            · exact Or.inl ⟨⟨h1, hd⟩, hm⟩
            · exact Or.inr ⟨⟨by omega, h2⟩, hm⟩
          · rintro (⟨⟨h1, h2⟩, hm⟩ | ⟨⟨h1, h2⟩, hm⟩)
            · exact ⟨⟨h1, by omega⟩, hm⟩
            · exact ⟨⟨by omega, h2⟩, hm⟩
        have hdisj : Disjoint ((Finset.Icc 1 (N / 2)).filter (fun m => m ∈ S))
            ((Finset.Ioc (N / 2) N).filter (fun m => m ∈ S)) :=
          Finset.disjoint_left.mpr fun m h1 h2 => by
            have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
            have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
            omega
        have hcard : (((Finset.Icc 1 N).filter (fun m => m ∈ S)).card : ℝ) =
            (((Finset.Icc 1 (N / 2)).filter (fun m => m ∈ S)).card : ℝ) +
            (((Finset.Ioc (N / 2) N).filter (fun m => m ∈ S)).card : ℝ) := by
          rw [hsplit, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
        have hih := ih (N / 2) (Nat.div_lt_self (by omega) (by norm_num))
        have hdy : (1 - ε / 2) * ((N - N / 2 : ℕ) : ℝ) ≤
            (((Finset.Ioc (N / 2) N).filter (fun m => m ∈ S)).card : ℝ) := by
          convert hdyadic N hlt
        have hadd : ((N / 2 : ℕ) : ℝ) + ((N - N / 2 : ℕ) : ℝ) = (N : ℝ) := by
          exact_mod_cast Nat.add_sub_of_le (Nat.div_le_self N 2)
        have hlin : (1 - ε / 2) * ((N / 2 : ℕ) : ℝ) + (1 - ε / 2) * ((N - N / 2 : ℕ) : ℝ) =
            (1 - ε / 2) * (N : ℝ) := by rw [← mul_add, hadd]
        rw [hcard]; linarith
  -- Convert to Set.partialDensity S Set.univ b ≥ 1 - ε for all large b
  have hpd_ge : ∀ᶠ b : ℕ in Filter.atTop, 1 - ε ≤ S.partialDensity Set.univ b := by
    have hB : ∃ B : ℕ, 2 ≤ B ∧ ((N₀ : ℝ) + 1) / (B : ℝ) ≤ ε / 2 := by
      refine ⟨max 2 ⌈2 * ((N₀ : ℝ) + 1) / ε⌉₊, le_max_left _ _, ?_⟩
      have hB_ge : 2 * ((N₀ : ℝ) + 1) / ε ≤ ((max 2 ⌈2 * ((N₀ : ℝ) + 1) / ε⌉₊ : ℕ) : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
      have hB_pos : (0 : ℝ) < ((max 2 ⌈2 * ((N₀ : ℝ) + 1) / ε⌉₊ : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < max 2 ⌈2 * ((N₀ : ℝ) + 1) / ε⌉₊)
      have h1 := (div_le_iff₀ hε.1).mp hB_ge
      rw [div_le_iff₀ hB_pos]; linarith
    obtain ⟨B, hB2, hB_bd⟩ := hB
    refine Filter.eventually_atTop.mpr ⟨B, fun b hb => ?_⟩
    have hb2 : 2 ≤ b := hB2.trans hb
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hden : (Set.univ ∩ Set.Iio b).ncard = b := by
      rw [Set.univ_inter, show Set.Iio b = ((Finset.range b : Finset ℕ) : Set ℕ) by ext x; simp,
        Set.ncard_coe_finset, Finset.card_range]
    have hnum_ge : ((Finset.Icc 1 (b - 1)).filter (fun m => m ∈ S)).card ≤
        ((S ∩ Set.univ) ∩ Set.Iio b).ncard := by
      rw [Set.inter_univ]
      have hsub : (((Finset.Icc 1 (b - 1)).filter (fun m => m ∈ S) : Finset ℕ) : Set ℕ) ⊆
          S ∩ Set.Iio b := by
        intro m hm
        have ⟨hI, hS⟩ := Finset.mem_filter.mp hm
        have ⟨_, hle⟩ := Finset.mem_Icc.mp hI
        exact ⟨hS, by change m < b; omega⟩
      have hfin : (S ∩ Set.Iio b).Finite := (Set.finite_Iio b).subset Set.inter_subset_right
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub hfin
    have hlo := hind (b - 1)
    have hnum_r : (1 - ε / 2) * ((b : ℝ) - 1) - (N₀ : ℝ) ≤
        (((S ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) := by
      have : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ b)]; norm_num
      rw [this] at hlo
      exact hlo.trans (by exact_mod_cast hnum_ge)
    have herr_b : ((N₀ : ℝ) + 1) / (b : ℝ) ≤ ε / 2 := by
      refine (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (by omega : 0 < B))
        (by exact_mod_cast hb)).trans hB_bd
    have hmul_b := (div_le_iff₀ hb_pos).mp herr_b
    dsimp only [Set.partialDensity]
    rw [hden, le_div_iff₀ hb_pos]
    nlinarith [hε.1]
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun b : ℕ => S.partialDensity Set.univ b) := by
    refine ⟨1, fun a ha => ?_⟩
    obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp ha
    have h1 : S.partialDensity Set.univ b ≤ 1 := by
      change (((S ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) / ((Set.univ ∩ Set.Iio b).ncard : ℝ) ≤ 1
      exact div_le_one_of_le₀
        (by exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_left _ Set.inter_subset_right))
        (Nat.cast_nonneg _)
    exact (hb b le_rfl).trans h1
  exact Filter.le_liminf_of_le hcobdd hpd_ge

end JSP000704

namespace Erdos851

theorem erdos_851 (ε : ℝ) (hε : ε ∈ Set.Ioo 0 1) : ∃ r,
    1 - ε ≤ (TwoPowAddSet r).lowerDensity :=
  JSP000704.erdos_851 ε hε

end Erdos851
