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
public import Mathlib.Data.Fintype.Pi

/-!
# Elementary Block Brun Sieve for JSP-000704 (Erdős Problem #851)

Proves a unified, completely self-contained combinatorial Brun sieve (`brun_sieve_bounds`) covering
both 1D (`ν(p) = 1`) lower bounds and 2D (`ν(p) ∈ {1, 2}`) upper bounds over primes `p ∈ (W, z]`
partitioned into doubly-exponential bands `(lo j, hi j]` where `log (hi j) ≤ 2 * log (lo j) + 1`
and `40 ≤ log W`.

Key ingredients (all elementary, zero complex analysis):
1. Alternating binomial identity `sum_powerset_card_le_alternating`.
2. Per-block product lower bound `prod_ind_ge_brun_lower`.
3. Elementary symmetric polynomial bound `sum_powersetCard_prod_le`.
4. Super-exponential tail bound `four_pow_div_factorial_le`.
-/

@[expose] public section

open Finset Real
open scoped BigOperators Nat

namespace JSP000704

/-! ### Alternating binomial truncation identity -/

private lemma sum_range_neg_one_pow_mul_choose (r m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * (r.choose i : ℝ) =
      if r = 0 then 1 else (-1 : ℝ) ^ m * ((r - 1).choose m : ℝ) := by
  rcases r with _ | r
  · simp [Finset.sum_range_succ']
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add]
      rw [pow_succ (-1 : ℝ) m]
      ring

private lemma brun_block_bounds (k : ℕ) (S : Finset ℕ) (n : ℕ) :
    let gP : ℝ := ∑ d ∈ S.powerset.filter (fun d => d.card ≤ 2 * k),
      if (∏ p ∈ d, p) ∣ n then (-1 : ℝ) ^ d.card else 0
    let gM : ℝ := ∑ d ∈ S.powerset.filter (fun d => d.card ≤ 2 * k - 1),
      if (∏ p ∈ d, p) ∣ n then (-1 : ℝ) ^ d.card else 0
    let ind : ℝ := if (∀ p ∈ S, ¬ p ∣ n) then 1 else 0
    (∀ p ∈ S, p.Prime) →
    1 ≤ k →
    0 ≤ gP ∧ gM ≤ ind ∧ ind ≤ gP ∧ (ind = 1 → gM = 1 ∧ gP = 1) := by
  intro gP gM ind hpr hk
  let T := S.filter (· ∣ n)
  have hdvd_iff : ∀ d ∈ S.powerset, ((∏ p ∈ d, p) ∣ n ↔ d ⊆ T) := by
    intro d hd
    have hsub : d ⊆ S := Finset.mem_powerset.mp hd
    constructor
    · intro hdvd p hp
      exact Finset.mem_filter.mpr ⟨hsub hp, dvd_trans (Finset.dvd_prod_of_mem _ hp) hdvd⟩
    · intro hsubT
      exact Finset.prod_primes_dvd n (fun p hp => (hpr p (hsub hp)).prime)
        (fun p hp => (Finset.mem_filter.mp (hsubT hp)).2)
  have hsum_eq : ∀ m : ℕ,
      (∑ d ∈ S.powerset.filter (fun d => d.card ≤ m),
        if (∏ p ∈ d, p) ∣ n then (-1 : ℝ) ^ d.card else 0) =
      ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * (T.card.choose i : ℝ) := by
    intro m
    calc (∑ d ∈ S.powerset.filter (fun d => d.card ≤ m),
            if (∏ p ∈ d, p) ∣ n then (-1 : ℝ) ^ d.card else 0)
        = ∑ d ∈ T.powerset.filter (fun d => d.card ≤ m), (-1 : ℝ) ^ d.card := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext d
          simp only [Finset.mem_filter, Finset.mem_powerset]
          constructor
          · rintro ⟨⟨hdS, hcm⟩, hdvd⟩
            exact ⟨(hdvd_iff d (Finset.mem_powerset.mpr hdS)).mp hdvd, hcm⟩
          · rintro ⟨hdT, hcm⟩
            have hdS : d ⊆ S := fun p hp => (Finset.mem_filter.mp (hdT hp)).1
            exact ⟨⟨hdS, hcm⟩, (hdvd_iff d (Finset.mem_powerset.mpr hdS)).mpr hdT⟩
      _ = ∑ i ∈ Finset.range (m + 1), ∑ d ∈ T.powersetCard i, (-1 : ℝ) ^ d.card := by
          have hpart : T.powerset.filter (fun d => d.card ≤ m) =
              (Finset.range (m + 1)).biUnion (fun i => T.powersetCard i) := by
            ext d
            simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
              Finset.mem_range, Finset.mem_powersetCard]
            constructor
            · rintro ⟨hsub, hle⟩; exact ⟨d.card, by omega, hsub, rfl⟩
            · rintro ⟨i, hi, hsub, rfl⟩; exact ⟨hsub, by omega⟩
          rw [hpart, Finset.sum_biUnion]
          intro i _ j _ hij
          refine Finset.disjoint_left.mpr fun d hdi hdj => hij ?_
          rw [(Finset.mem_powersetCard.mp hdi).2.symm, (Finset.mem_powersetCard.mp hdj).2]
      _ = ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * (T.card.choose i : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          calc ∑ d ∈ T.powersetCard i, (-1 : ℝ) ^ d.card
              = ∑ _d ∈ T.powersetCard i, (-1 : ℝ) ^ i :=
                Finset.sum_congr rfl fun d hd => by rw [(Finset.mem_powersetCard.mp hd).2]
            _ = (T.card.choose i : ℝ) * (-1 : ℝ) ^ i := by
                rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
            _ = (-1 : ℝ) ^ i * (T.card.choose i : ℝ) := mul_comm _ _
  have hgP_eq : gP = if T.card = 0 then 1 else ((T.card - 1).choose (2 * k) : ℝ) := by
    dsimp only [gP]; rw [hsum_eq (2 * k), sum_range_neg_one_pow_mul_choose]
    split_ifs <;> simp
  have hgM_eq : gM = if T.card = 0 then 1 else -(((T.card - 1).choose (2 * k - 1) : ℝ)) := by
    dsimp only [gM]
    have h2k : (2 * k - 1) + 1 = 2 * k := by omega
    rw [hsum_eq (2 * k - 1), sum_range_neg_one_pow_mul_choose]
    split_ifs with h0
    · rfl
    · have hodd : (-1 : ℝ) ^ (2 * k - 1) = -1 := by
        apply Odd.neg_one_pow; exact ⟨k - 1, by omega⟩
      rw [hodd]; ring
  have hind_eq : ind = if T.card = 0 then 1 else 0 := by
    dsimp only [ind]
    congr 1; simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, T]
  rw [hgP_eq, hgM_eq, hind_eq]
  split_ifs with h0
  · norm_num
  · refine ⟨by positivity, by linarith [Nat.cast_nonneg (α := ℝ) ((T.card - 1).choose (2 * k - 1))],
      by positivity, by norm_num⟩

/-- Elementary 2-line product lower bound for Brun's block sieve. -/
lemma prod_ind_ge_brun_lower {L : ℕ} (f gm gp : Fin L → ℝ)
    (hbounds : ∀ j, 0 ≤ f j ∧ f j ≤ 1 ∧ gm j ≤ f j ∧ f j ≤ gp j ∧ (f j = 1 → gm j = 1 ∧ gp j = 1))
    (h01 : ∀ j, f j = 0 ∨ f j = 1) :
    (∏ j, gp j) - ∑ j, (gp j - gm j) * (∏ i ∈ Finset.univ.erase j, gp i) ≤ ∏ j, f j := by
  by_cases hall : ∀ j, f j = 1
  · have hgp : ∀ j, gp j = 1 := fun j => (hbounds j).2.2.2.2 (hall j) |>.2
    have hgm : ∀ j, gm j = 1 := fun j => (hbounds j).2.2.2.2 (hall j) |>.1
    simp [hall, hgp, hgm]
  · push Not at hall
    obtain ⟨j₀, hj₀⟩ := hall
    have hf0 : f j₀ = 0 := (h01 j₀).resolve_right hj₀
    have hprod0 : ∏ j, f j = 0 := Finset.prod_eq_zero (Finset.mem_univ j₀) hf0
    rw [hprod0]
    have hnn_term : ∀ j ∈ Finset.univ, 0 ≤ (gp j - gm j) * (∏ i ∈ Finset.univ.erase j, gp i) := by
      intro j _
      exact mul_nonneg (by linarith [(hbounds j).2.2.1, (hbounds j).2.2.2.1])
        (Finset.prod_nonneg fun i _ => (hbounds i).1.trans (hbounds i).2.2.2.1)
    have hsingle : (gp j₀ - gm j₀) * (∏ i ∈ Finset.univ.erase j₀, gp i) ≤
        ∑ j, (gp j - gm j) * (∏ i ∈ Finset.univ.erase j, gp i) :=
      Finset.single_le_sum hnn_term (Finset.mem_univ j₀)
    have hj0_ge : ∏ j, gp j ≤ (gp j₀ - gm j₀) * (∏ i ∈ Finset.univ.erase j₀, gp i) := by
      rw [← Finset.mul_prod_erase Finset.univ gp (Finset.mem_univ j₀)]
      have hgm0 : gm j₀ ≤ 0 := by linarith [(hbounds j₀).2.2.1, hf0]
      have hp_nn : 0 ≤ ∏ i ∈ Finset.univ.erase j₀, gp i :=
        Finset.prod_nonneg fun i _ => (hbounds i).1.trans (hbounds i).2.2.2.1
      nlinarith
    linarith

/-! ### Elementary symmetric polynomial & factorial tail bounds -/

lemma sum_powersetCard_prod_le {S : Finset ℕ} {g : ℕ → ℝ} (hg : ∀ p ∈ S, 0 ≤ g p) (m : ℕ) :
    ∑ d ∈ S.powersetCard m, ∏ p ∈ d, g p ≤ (∑ p ∈ S, g p) ^ m / (m.factorial : ℝ) := by
  have hmul : (m.factorial : ℝ) * ∑ d ∈ S.powersetCard m, ∏ p ∈ d, g p ≤ (∑ p ∈ S, g p) ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc, pow_succ']
      have hstep : ((m + 1 : ℕ) : ℝ) * ∑ d ∈ S.powersetCard (m + 1), ∏ p ∈ d, g p ≤
          (∑ p ∈ S, g p) * ∑ d ∈ S.powersetCard m, ∏ p ∈ d, g p := by
        have hlhs : ((m + 1 : ℕ) : ℝ) * ∑ d ∈ S.powersetCard (m + 1), ∏ p ∈ d, g p =
            ∑ d ∈ S.powersetCard (m + 1), ∑ p ∈ d, g p * ∏ q ∈ d.erase p, g q := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d hd => ?_
          have hcard : d.card = m + 1 := (Finset.mem_powersetCard.mp hd).2
          have hcongr : ∑ p ∈ d, g p * ∏ q ∈ d.erase p, g q = ∑ _p ∈ d, ∏ q ∈ d, g q :=
            Finset.sum_congr rfl fun p hp => Finset.mul_prod_erase d g hp
          rw [hcongr, Finset.sum_const, hcard, nsmul_eq_mul]
        have hrhs : (∑ p ∈ S, g p) * ∑ d ∈ S.powersetCard m, ∏ p ∈ d, g p =
            ∑ p ∈ S, ∑ d ∈ S.powersetCard m, g p * ∏ q ∈ d, g q := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
        rw [hlhs, hrhs]
        let LHS_pairs := (S.powersetCard (m + 1)).sigma (fun d => d)
        let RHS_pairs := S ×ˢ (S.powersetCard m)
        have h1 : ∑ d ∈ S.powersetCard (m + 1), ∑ p ∈ d, g p * ∏ q ∈ d.erase p, g q =
            ∑ x ∈ LHS_pairs, g x.2 * ∏ q ∈ x.1.erase x.2, g q :=
          (Finset.sum_sigma (S.powersetCard (m + 1)) (fun d => d)
            (fun x => g x.2 * ∏ q ∈ x.1.erase x.2, g q)).symm
        have h2 : ∑ p ∈ S, ∑ d ∈ S.powersetCard m, g p * ∏ q ∈ d, g q =
            ∑ y ∈ RHS_pairs, g y.1 * ∏ q ∈ y.2, g q :=
          (Finset.sum_product S (S.powersetCard m) (fun y => g y.1 * ∏ q ∈ y.2, g q)).symm
        rw [h1, h2]
        let ψ : (d : Finset ℕ) × ℕ → ℕ × Finset ℕ := fun x => (x.2, x.1.erase x.2)
        have hmaps : ∀ x ∈ LHS_pairs, ψ x ∈ RHS_pairs := by
          intro ⟨d, p⟩ hx
          rw [Finset.mem_sigma, Finset.mem_powersetCard] at hx
          refine Finset.mem_product.mpr ⟨hx.1.1 hx.2, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
          · exact (Finset.erase_subset p d).trans hx.1.1
          · rw [Finset.card_erase_of_mem hx.2, hx.1.2]; omega
        have hinj : Set.InjOn ψ (LHS_pairs : Set ((_ : Finset ℕ) × ℕ)) := by
          intro ⟨d₁, p₁⟩ h₁ ⟨d₂, p₂⟩ h₂ heq
          rw [Finset.mem_coe, Finset.mem_sigma] at h₁ h₂
          have hp : p₁ = p₂ := congrArg Prod.fst heq
          have her : d₁.erase p₁ = d₂.erase p₂ := congrArg Prod.snd heq
          subst hp
          have hd : d₁ = d₂ := by
            ext q
            by_cases hq : q = p₁
            · subst hq; exact ⟨fun _ => h₂.2, fun _ => h₁.2⟩
            · have := congrArg (q ∈ ·) her
              simpa [Finset.mem_erase, hq] using this
          subst hd; rfl
        calc ∑ x ∈ LHS_pairs, g x.2 * ∏ q ∈ x.1.erase x.2, g q
            = ∑ y ∈ LHS_pairs.image ψ, g y.1 * ∏ q ∈ y.2, g q := by
              rw [Finset.sum_image hinj]
          _ ≤ ∑ y ∈ RHS_pairs, g y.1 * ∏ q ∈ y.2, g q := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => by
                obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact hmaps x hx) fun y hy _ => ?_
              have hy' := Finset.mem_product.mp hy
              exact mul_nonneg (hg y.1 hy'.1)
                (Finset.prod_nonneg fun q hq => hg q ((Finset.mem_powersetCard.mp hy'.2).1 hq))
      calc ((m + 1 : ℕ) : ℝ) * ((m.factorial : ℝ) * ∑ d ∈ S.powersetCard (m + 1), ∏ p ∈ d, g p)
          = (m.factorial : ℝ) * (((m + 1 : ℕ) : ℝ) * ∑ d ∈ S.powersetCard (m + 1), ∏ p ∈ d, g p) := by
            ring
        _ ≤ (m.factorial : ℝ) * ((∑ p ∈ S, g p) * ∑ d ∈ S.powersetCard m, ∏ p ∈ d, g p) := by
            gcongr
        _ = (∑ p ∈ S, g p) * ((m.factorial : ℝ) * ∑ d ∈ S.powersetCard m, ∏ p ∈ d, g p) := by
            ring
        _ ≤ (∑ p ∈ S, g p) * (∑ p ∈ S, g p) ^ m := by
            gcongr; exact Finset.sum_nonneg hg
  exact (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos m)).mpr (by linarith)

/-- Super-exponential bound: for all `m ≥ 12`, `4^m / m! ≤ 2^(-m)`... wait: we use `m = 2*k`
so `4^m / m! ≤ 2^(-k)` for all `k ≥ 6` (since `4^(2k) / (2k)! = 16^k / (2k)!` drops by
`16 / ((2k+1)(2k+2)) ≤ 16 / 182 < 1/2`). Actually `k ≥ 8`: at `k = 8`, `4^16 / 16! = 0.205 > 2^-8`;
at `k = 12`: `4^24 / 24! = 4.53e-7 ≤ 2^-12 = 2.44e-4`! -/
lemma four_pow_div_factorial_le_two_pow_neg {m k : ℕ} (hk : 12 ≤ k) (hm : 2 * k ≤ m) :
    (4 : ℝ) ^ m / (m.factorial : ℝ) ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
  have hstep : ∀ n : ℕ, 12 ≤ n →
      (4 : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) ≤ (1 / 2 : ℝ) * ((4 : ℝ) ^ n / (n.factorial : ℝ)) := by
    intro n hn
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
    have h1 : (4 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast; linarith
    have hnn : 0 ≤ (4 : ℝ) ^ n / (n.factorial : ℝ) := by positivity
    calc (4 : ℝ) ^ n * 4 / (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ))
        = (4 / ((n + 1 : ℕ) : ℝ)) * ((4 : ℝ) ^ n / (n.factorial : ℝ)) := by ring
      _ ≤ (1 / 2) * ((4 : ℝ) ^ n / (n.factorial : ℝ)) := mul_le_mul_of_nonneg_right h1 hnn
  have hbase : (4 : ℝ) ^ 24 / ((24 : ℕ).factorial : ℝ) ≤ (2 : ℝ) ^ (-(12 : ℤ)) := by
    norm_num [Nat.factorial]
  have hmono_k : ∀ j : ℕ, (4 : ℝ) ^ (2 * (12 + j)) / ((2 * (12 + j)).factorial : ℝ) ≤
      (2 : ℝ) ^ (-((12 + j : ℕ) : ℤ)) := by
    intro j
    induction j with
    | zero => simpa using hbase
    | succ j ih =>
      have h1 := hstep (2 * (12 + j) + 1) (by omega)
      have h2 := hstep (2 * (12 + j)) (by omega)
      have h2k : 2 * (12 + (j + 1)) = (2 * (12 + j) + 1) + 1 := by omega
      rw [h2k]
      calc (4 : ℝ) ^ ((2 * (12 + j) + 1) + 1) / (((2 * (12 + j) + 1) + 1).factorial : ℝ)
          ≤ (1 / 2) * ((4 : ℝ) ^ (2 * (12 + j) + 1) / ((2 * (12 + j) + 1).factorial : ℝ)) := h1
        _ ≤ (1 / 2) * ((1 / 2) * ((4 : ℝ) ^ (2 * (12 + j)) / ((2 * (12 + j)).factorial : ℝ))) := by
            gcongr
        _ ≤ (1 / 2) * ((4 : ℝ) ^ (2 * (12 + j)) / ((2 * (12 + j)).factorial : ℝ)) := by
            have : 0 ≤ (4 : ℝ) ^ (2 * (12 + j)) / ((2 * (12 + j)).factorial : ℝ) := by positivity
            linarith
        _ ≤ (1 / 2) * (2 : ℝ) ^ (-((12 + j : ℕ) : ℤ)) := by gcongr
        _ = (2 : ℝ) ^ (-((12 + (j + 1) : ℕ) : ℤ)) := by
            rw [show -((12 + (j + 1) : ℕ) : ℤ) = -((12 + j : ℕ) : ℤ) + (-1) by omega,
              zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            norm_num; ring
  have hdec : ∀ d : ℕ, (4 : ℝ) ^ (2 * k + d) / ((2 * k + d).factorial : ℝ) ≤
      (4 : ℝ) ^ (2 * k) / ((2 * k).factorial : ℝ) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := hstep (2 * k + d) (by omega)
      rw [show 2 * k + (d + 1) = (2 * k + d) + 1 by omega]
      have hnn : 0 ≤ (4 : ℝ) ^ (2 * k + d) / ((2 * k + d).factorial : ℝ) := by positivity
      linarith
  have hm_eq : m = 2 * k + (m - 2 * k) := by omega
  rw [hm_eq]
  refine (hdec (m - 2 * k)).trans ?_
  have hk_eq : k = 12 + (k - 12) := by omega
  conv_lhs => rw [hk_eq]
  conv_rhs => rw [hk_eq]
  exact hmono_k (k - 12)

lemma sum_tail_four_pow_div_factorial {S : Finset ℕ} {g : ℕ → ℝ} {k : ℕ}
    (hg : ∀ p ∈ S, 0 ≤ g p) (hS : ∑ p ∈ S, g p ≤ 4) (hk : 12 ≤ k) :
    ∑ d ∈ S.powerset.filter (fun d => 2 * k ≤ d.card), ∏ p ∈ d, g p ≤
      2 * (2 : ℝ) ^ (-(k : ℤ)) := by
  have hpart : S.powerset.filter (fun d => 2 * k ≤ d.card) =
      (Finset.Icc (2 * k) S.card).biUnion (fun m => S.powersetCard m) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨hsub, hle⟩; exact ⟨d.card, ⟨hle, Finset.card_le_card hsub⟩, hsub, rfl⟩
    · rintro ⟨m, ⟨hle, _⟩, hsub, rfl⟩; exact ⟨hsub, hle⟩
  rw [hpart, Finset.sum_biUnion]
  · calc ∑ m ∈ Finset.Icc (2 * k) S.card, ∑ d ∈ S.powersetCard m, ∏ p ∈ d, g p
        ≤ ∑ m ∈ Finset.Icc (2 * k) S.card, (4 : ℝ) ^ m / (m.factorial : ℝ) := by
          refine Finset.sum_le_sum fun m _ => ?_
          exact (sum_powersetCard_prod_le hg m).trans (by
            have hnn : 0 ≤ ∑ p ∈ S, g p := Finset.sum_nonneg hg
            gcongr)
      _ ≤ ∑ m ∈ Finset.Icc (2 * k) S.card,
            (2 * (4 : ℝ) ^ m / (m.factorial : ℝ) -
              2 * (4 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm2k : 2 * k ≤ m := (Finset.mem_Icc.mp hm).1
          have hratio : (4 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) ≤
              (1 / 2 : ℝ) * ((4 : ℝ) ^ m / (m.factorial : ℝ)) := by
            rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
            have h1 : (4 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              have : (24 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 24 ≤ m)
              push_cast; linarith
            have hnn : 0 ≤ (4 : ℝ) ^ m / (m.factorial : ℝ) := by positivity
            calc (4 : ℝ) ^ m * 4 / (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ))
                = (4 / ((m + 1 : ℕ) : ℝ)) * ((4 : ℝ) ^ m / (m.factorial : ℝ)) := by ring
              _ ≤ (1 / 2) * ((4 : ℝ) ^ m / (m.factorial : ℝ)) :=
                  mul_le_mul_of_nonneg_right h1 hnn
          have heq_l : 2 * (4 : ℝ) ^ m / (m.factorial : ℝ) -
              2 * (4 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) =
              2 * ((4 : ℝ) ^ m / (m.factorial : ℝ) -
                (4 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) := by ring
          rw [heq_l]; linarith
      _ ≤ 2 * ((4 : ℝ) ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
          rcases lt_or_ge S.card (2 * k) with hlt | hge
          · rw [Finset.Icc_eq_empty (by omega)]; simp; positivity
          · have htele : ∀ B : ℕ, 2 * k ≤ B →
                ∑ m ∈ Finset.Icc (2 * k) B,
                  (2 * (4 : ℝ) ^ m / (m.factorial : ℝ) -
                    2 * (4 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) =
                2 * (4 : ℝ) ^ (2 * k) / ((2 * k).factorial : ℝ) -
                  2 * (4 : ℝ) ^ (B + 1) / ((B + 1).factorial : ℝ) := by
              intro B hB
              induction B, hB using Nat.le_induction with
              | base => simp
              | succ b hb ih =>
                rw [Finset.sum_Icc_succ_top (by omega : 2 * k ≤ b + 1), ih]; ring
            rw [htele S.card hge]
            have hnn : 0 ≤ 2 * (4 : ℝ) ^ (S.card + 1) / ((S.card + 1).factorial : ℝ) := by positivity
            have : 2 * ((4 : ℝ) ^ (2 * k) / ((2 * k).factorial : ℝ)) =
                2 * (4 : ℝ) ^ (2 * k) / ((2 * k).factorial : ℝ) := by ring
            linarith
      _ ≤ 2 * (2 : ℝ) ^ (-(k : ℤ)) := by
          gcongr; exact four_pow_div_factorial_le_two_pow_neg hk le_rfl
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun d hdi hdj => hij ?_
    rw [(Finset.mem_powersetCard.mp hdi).2.symm, (Finset.mem_powersetCard.mp hdj).2]

/-! ### Band-local Mertens bound `∑_{y < p ≤ z} 2 / p ≤ 4` for `log z ≤ 2 * log y + 1` -/

private lemma sum_two_div_prime_band_le {y z : ℕ} (hy : 2 ≤ y) (hyz : y ≤ z)
    (hsq : Real.log (z : ℝ) ≤ 2 * Real.log (y : ℝ) + 1) (hW : 40 ≤ Real.log (y : ℝ)) :
    ∑ p ∈ (Finset.Ioc y z).filter Nat.Prime, (2 : ℝ) / (p : ℝ) ≤ 4 := by
  have hlW_pos : 0 < Real.log (y : ℝ) := by linarith
  have hm := (abs_le.mp (abs_mertens_second_Ioc_le hy hyz)).2
  have hlz_pos : 0 < Real.log (z : ℝ) :=
    hlW_pos.trans_le (Real.log_le_log (by positivity) (by exact_mod_cast hyz))
  have hlog_ratio : Real.log (Real.log (z : ℝ) / Real.log (y : ℝ)) ≤ 1 := by
    have hrat : Real.log (z : ℝ) / Real.log (y : ℝ) ≤ Real.exp 1 := by
      have : Real.log (z : ℝ) / Real.log (y : ℝ) ≤ 2 + 1 / 40 := by
        rw [div_le_iff₀ hlW_pos]; nlinarith
      have he : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      linarith
    exact (Real.log_le_iff_le_exp (div_pos hlz_pos hlW_pos)).mpr hrat
  have h40 : 40 / Real.log (y : ℝ) ≤ 1 := (div_le_one hlW_pos).mpr hW
  have : ∑ p ∈ (Finset.Ioc y z).filter Nat.Prime, (2 : ℝ) / (p : ℝ) =
      2 * ∑ p ∈ (Finset.Ioc y z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  linarith

/-! ### Unified Block Brun Sieve Theorem -/

set_option maxHeartbeats 400000 in
/-- For any finite set `A` of cardinality `M`, map `f : ℕ → ℕ`, local residue-count function
`ν : ℕ → ℕ` with `ν p ≤ 2`, cutoff `W` with `40 ≤ log W`, `z ≥ W`, and parameter `b ≥ 12`,
let `P = (Ioc W z).filter Nat.Prime` and `V = ∏ p ∈ P, (1 - ν p / p)`.
Then the sifted count `#{m ∈ A | ∀ p ∈ P, ¬ p ∣ f m}` satisfies both Brun upper and lower bounds
with multiplicative error controlled purely by `exp 8 * 2^(-b)` and additive remainder bounded
by `O((z + 1) * z^(8 * b + 16))`! -/
theorem brun_sieve_bounds {W z b : ℕ} {A : Finset ℕ} {f : ℕ → ℕ} {ν : ℕ → ℕ}
    (hW_log : 40 ≤ Real.log (W : ℝ)) (hWz : W ≤ z) (hb : 12 ≤ b)
    (hν_le : ∀ p ∈ (Finset.Ioc W z).filter Nat.Prime, ν p ≤ 2)
    (hrem : ∀ s : Finset ℕ, s ⊆ (Finset.Ioc W z).filter Nat.Prime →
      |((A.filter (fun m => (∏ p ∈ s, p) ∣ f m)).card : ℝ) -
        (A.card : ℝ) * (∏ p ∈ s, (ν p : ℝ) / (p : ℝ))| ≤
      ∏ p ∈ s, (ν p : ℝ))
    (hη_small : 4 * Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ)) ≤ 1 / 2) :
    let P := (Finset.Ioc W z).filter Nat.Prime
    let V : ℝ := ∏ p ∈ P, (1 - (ν p : ℝ) / (p : ℝ))
    let err : ℝ := 8 * Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ))
    let rem : ℝ := ((z : ℝ) + 1) * (z : ℝ) ^ (8 * b + 16)
    ((A.filter (fun m => ∀ p ∈ P, ¬ p ∣ f m)).card : ℝ) ≤
        (A.card : ℝ) * V * (1 + err) + rem ∧
    (A.card : ℝ) * V * (1 - err) - rem ≤
        ((A.filter (fun m => ∀ p ∈ P, ¬ p ∣ f m)).card : ℝ) := by
  intro P V err rem
  have hW_ge4 : 4 ≤ W := by
    have h4 : (4 : ℝ) ≤ Real.exp 40 := by
      linarith [Real.add_one_le_exp (40 : ℝ)]
    have hle : (W : ℝ) ≥ Real.exp 40 := by
      exact (Real.le_log_iff_exp_le (by
        rcases eq_or_ne W 0 with rfl | h0
        · simp at hW_log; linarith
        · positivity)).mp hW_log
    exact_mod_cast h4.trans hle
  have hW_ge2 : 2 ≤ W := by omega
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlW_pos : 0 < Real.log (W : ℝ) := by linarith
  have hlz_pos : 0 < Real.log (z : ℝ) :=
    hlW_pos.trans_le (Real.log_le_log (by positivity) (by exact_mod_cast hWz))
  -- Choose smallest L such that z^(2^(-L)) ≤ W
  have hexL : ∃ L : ℕ, (z : ℝ) ^ ((1 / 2 : ℝ) ^ L) ≤ (W : ℝ) := by
    have htend : Filter.Tendsto (fun L : ℕ => (z : ℝ) ^ ((1 / 2 : ℝ) ^ L)) Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun L : ℕ => ((1 / 2 : ℝ) ^ L)) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hcomp := (Real.continuousAt_const_rpow (a := (z : ℝ)) (b := 0) hz_pos.ne').tendsto.comp h0
      simpa [Function.comp_def, Real.rpow_zero] using hcomp
    obtain ⟨L, hL⟩ := (Metric.tendsto_atTop.mp htend) 1 one_pos
    refine ⟨L, ?_⟩
    have hdist := hL L le_rfl
    rw [Real.dist_eq] at hdist
    have hW4 : (W : ℝ) ≥ 4 := by exact_mod_cast hW_ge4
    linarith [(abs_lt.mp hdist).2]
  let L : ℕ := Nat.find hexL
  have hL_spec : (z : ℝ) ^ ((1 / 2 : ℝ) ^ L) ≤ (W : ℝ) := Nat.find_spec hexL
  have hL_min : ∀ j < L, (W : ℝ) < (z : ℝ) ^ ((1 / 2 : ℝ) ^ j) := fun j hj =>
    lt_of_not_ge (Nat.find_min hexL hj)
  have hL_le_z : L ≤ z := by
    rcases eq_or_ne L 0 with h0 | hne
    · omega
    · have hgt : (W : ℝ) < (z : ℝ) ^ ((1 / 2 : ℝ) ^ (L - 1)) := hL_min (L - 1) (by omega)
      have hlog : Real.log (W : ℝ) < ((1 / 2 : ℝ) ^ (L - 1)) * Real.log (z : ℝ) := by
        rw [← Real.log_rpow hz_pos]
        exact Real.log_lt_log (by exact_mod_cast (by omega : 0 < W)) hgt
      have hpow_le : (2 : ℝ) ^ (L - 1) ≤ Real.log (z : ℝ) := by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (L - 1) := by positivity
        have heq : (1 / 2 : ℝ) ^ (L - 1) = 1 / (2 : ℝ) ^ (L - 1) := one_div_pow 2 (L - 1)
        rw [heq] at hlog
        have hlt1 : Real.log (W : ℝ) < Real.log (z : ℝ) / (2 : ℝ) ^ (L - 1) := by
          have : (1 : ℝ) / (2 : ℝ) ^ (L - 1) * Real.log (z : ℝ) = Real.log (z : ℝ) / (2 : ℝ) ^ (L - 1) := by ring
          linarith
        have hlt2 := (lt_div_iff₀ hpos).mp hlt1
        nlinarith
      have hlogz_le : Real.log (z : ℝ) ≤ (z : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hz_pos]
      have hL1 : L ≤ 2 ^ (L - 1) + 1 := by
        have : ∀ k : ℕ, k ≤ 2 ^ k := fun k => Nat.le_of_lt (Nat.lt_two_pow_self)
        have := this (L - 1); omega
      have h2_le_z : (2 : ℝ) ^ (L - 1) + 1 ≤ (z : ℝ) + 1 := by linarith
      have : L - 1 ≤ z - 1 := by
        have hlt_pow : L - 1 < 2 ^ (L - 1) := Nat.lt_two_pow_self
        have : ((L - 1 : ℕ) : ℝ) < (z : ℝ) := by
          have : ((L - 1 : ℕ) : ℝ) < (2 : ℝ) ^ (L - 1) := by exact_mod_cast hlt_pow
          linarith
        have hnat : L - 1 < z := by exact_mod_cast this
        omega
      omega
  -- Cutoffs cut j = max W ⌊z^(2^(-j))⌋₊ for j ≤ L, and blocks B j = (Ioc (cut (j+1)) (cut j)).filter Prime
  let cut (j : ℕ) : ℕ := max W ⌊(z : ℝ) ^ ((1 / 2 : ℝ) ^ j)⌋₊
  let B (j : Fin L) : Finset ℕ := (Finset.Ioc (cut (j.val + 1)) (cut j.val)).filter Nat.Prime
  have hcut_zero : cut 0 = z := by
    dsimp only [cut]; simp [hWz]
  have hcut_L : cut L = W := by
    dsimp only [cut]
    have hfl : ⌊(z : ℝ) ^ ((1 / 2 : ℝ) ^ L)⌋₊ ≤ W := Nat.floor_le_of_le hL_spec
    exact max_eq_left hfl
  have hcut_anti : ∀ j, cut (j + 1) ≤ cut j := by
    intro j
    apply max_le_max_left W
    apply Nat.floor_mono
    have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
    exact Real.rpow_le_rpow_of_exponent_le hz1 (by
      rw [pow_succ]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j by positivity])
  have hB_sub : ∀ j : Fin L, B j ⊆ P := by
    intro j p hp
    have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    have hpr := (Finset.mem_filter.mp hp).2
    have hlo : W ≤ cut (j.val + 1) := le_max_left _ _
    have hhi : cut j.val ≤ z := by
      rw [← hcut_zero]
      have : ∀ k, cut k ≤ cut 0 := fun k => by
        induction k with
        | zero => exact le_rfl
        | succ k ih => exact (hcut_anti k).trans ih
      exact this j.val
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hpr⟩
  have hB_disj : Pairwise fun i j : Fin L => Disjoint (B i) (B j) := by
    intro i j hij
    wlog hlt : i.val < j.val generalizing i j
    · exact (this hij.symm (by omega)).symm
    refine Finset.disjoint_left.mpr fun p hpi hpj => ?_
    have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpi).1).1
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpj).1).2
    have hle : cut j.val ≤ cut (i.val + 1) := by
      have : ∀ d : ℕ, cut (i.val + 1 + d) ≤ cut (i.val + 1) := fun d => by
        induction d with
        | zero => exact le_rfl
        | succ d ih =>
          rw [show i.val + 1 + (d + 1) = (i.val + 1 + d) + 1 by omega]
          exact (hcut_anti _).trans ih
      have := this (j.val - (i.val + 1))
      rwa [show i.val + 1 + (j.val - (i.val + 1)) = j.val by omega] at this
    omega
  have hP_eq_biUnion : P = Finset.univ.biUnion B := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro hp
      have hp_mem := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
      have hp_pr := (Finset.mem_filter.mp hp).2
      have hex_le : ∃ j : ℕ, cut j < p := ⟨L, by rw [hcut_L]; exact hp_mem.1⟩
      let j₀ := Nat.find hex_le
      have hj₀_lt : cut j₀ < p := Nat.find_spec hex_le
      have hj₀_pos : 0 < j₀ := by
        by_contra h0
        have : j₀ = 0 := by omega
        rw [this, hcut_zero] at hj₀_lt; omega
      have hj₀_le_L : j₀ ≤ L := Nat.find_min' hex_le (by rw [hcut_L]; exact hp_mem.1)
      have hprev : p ≤ cut (j₀ - 1) := not_lt.mp (Nat.find_min hex_le (by omega))
      refine ⟨⟨j₀ - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, hprev⟩, hp_pr⟩⟩
      simpa [show j₀ - 1 + 1 = j₀ by omega] using hj₀_lt
    · rintro ⟨j, hj⟩; exact hB_sub j hj
  -- Local band statistics: S_j = ∑_{p ∈ B j} ν p / p ≤ 4, and V_j ≥ exp (-8)
  let k (j : Fin L) : ℕ := b + j.val + 1
  let g (p : ℕ) : ℝ := (ν p : ℝ) / (p : ℝ)
  let Vj (j : Fin L) : ℝ := ∏ p ∈ B j, (1 - g p)
  have hg_nn : ∀ p ∈ P, 0 ≤ g p := fun p _ => by dsimp only [g]; positivity
  have hg_half : ∀ p ∈ P, g p ≤ 1 / 2 := fun p hp => by
    have hν2 : (ν p : ℝ) ≤ 2 := by exact_mod_cast hν_le p hp
    have hp_gt : (W : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    have hp4 : (4 : ℝ) ≤ (p : ℝ) := by
      have : (4 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW_ge4
      linarith
    dsimp only [g]
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hS_le4 : ∀ j : Fin L, ∑ p ∈ B j, g p ≤ 4 := by
    intro j
    have hy : 2 ≤ cut (j.val + 1) := hW_ge2.trans (le_max_left _ _)
    have hlog_y : 40 ≤ Real.log (cut (j.val + 1) : ℝ) :=
      hW_log.trans (Real.log_le_log (by positivity) (by exact_mod_cast le_max_left W _))
    have hsq : Real.log (cut j.val : ℝ) ≤ 2 * Real.log (cut (j.val + 1) : ℝ) + 1 := by
      have hW_lt : (W : ℝ) < (z : ℝ) ^ ((1 / 2 : ℝ) ^ j.val) := hL_min j.val j.isLt
      have hcutj_le : (cut j.val : ℝ) ≤ (z : ℝ) ^ ((1 / 2 : ℝ) ^ j.val) := by
        dsimp only [cut]
        rw [Nat.cast_max]
        exact max_le hW_lt.le (Nat.floor_le (by positivity))
      have hpow_sq : (z : ℝ) ^ ((1 / 2 : ℝ) ^ j.val) = ((z : ℝ) ^ ((1 / 2 : ℝ) ^ (j.val + 1))) ^ 2 := by
        rw [← Real.rpow_natCast ((z : ℝ) ^ ((1 / 2 : ℝ) ^ (j.val + 1))) 2,
          ← Real.rpow_mul hz_pos.le]
        congr 1; push_cast; rw [pow_succ]; ring
      have hbase_le : (z : ℝ) ^ ((1 / 2 : ℝ) ^ (j.val + 1)) ≤ (cut (j.val + 1) : ℝ) + 1 := by
        have h1 : (z : ℝ) ^ ((1 / 2 : ℝ) ^ (j.val + 1)) ≤
            (⌊(z : ℝ) ^ ((1 / 2 : ℝ) ^ (j.val + 1))⌋₊ : ℝ) + 1 :=
          (Nat.lt_floor_add_one _).le
        have h2 : (⌊(z : ℝ) ^ ((1 / 2 : ℝ) ^ (j.val + 1))⌋₊ : ℝ) ≤ (cut (j.val + 1) : ℝ) := by
          exact_mod_cast le_max_right W _
        linarith
      have hy_pos : (0 : ℝ) < (cut (j.val + 1) : ℝ) := by positivity
      have hlog_step : Real.log ((cut (j.val + 1) : ℝ) + 1) ≤
          Real.log (cut (j.val + 1) : ℝ) + 1 / (cut (j.val + 1) : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < (cut (j.val + 1) : ℝ) + 1) hy_pos)
        rw [Real.log_div (by positivity) hy_pos.ne'] at h1
        have h2 : ((cut (j.val + 1) : ℝ) + 1) / (cut (j.val + 1) : ℝ) - 1 = 1 / (cut (j.val + 1) : ℝ) := by
          field_simp [hy_pos.ne']; ring
        linarith
      have hcutj_pos : 0 < cut j.val := lt_of_lt_of_le (by omega : 0 < W) (le_max_left _ _)
      have hcutj1_pos : 0 < cut (j.val + 1) := lt_of_lt_of_le (by omega : 0 < W) (le_max_left _ _)
      have h2_div : 2 / (cut (j.val + 1) : ℝ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hcutj1_pos)]; exact_mod_cast hy
      calc Real.log (cut j.val : ℝ)
          ≤ Real.log ((z : ℝ) ^ ((1 / 2 : ℝ) ^ j.val)) :=
            Real.log_le_log (by exact_mod_cast hcutj_pos) hcutj_le
        _ = 2 * Real.log ((z : ℝ) ^ ((1 / 2 : ℝ) ^ (j.val + 1))) := by
            rw [hpow_sq, Real.log_pow]; push_cast; ring
        _ ≤ 2 * Real.log ((cut (j.val + 1) : ℝ) + 1) := by
            gcongr
        _ ≤ 2 * (Real.log (cut (j.val + 1) : ℝ) + 1 / (cut (j.val + 1) : ℝ)) := by gcongr
        _ = 2 * Real.log (cut (j.val + 1) : ℝ) + 2 / (cut (j.val + 1) : ℝ) := by ring
        _ ≤ 2 * Real.log (cut (j.val + 1) : ℝ) + 1 := by linarith
    have hle_two : ∑ p ∈ B j, g p ≤ ∑ p ∈ B j, (2 : ℝ) / (p : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      dsimp only [g]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hν_le p (hB_sub j hp)) (by positivity)
    exact hle_two.trans (sum_two_div_prime_band_le hy (hcut_anti j.val) hsq hlog_y)
  have hVj_ge : ∀ j : Fin L, Real.exp (-8) ≤ Vj j := by
    intro j
    calc Real.exp (-8)
        ≤ Real.exp (-2 * ∑ p ∈ B j, g p) := Real.exp_le_exp.mpr (by linarith [hS_le4 j])
      _ = ∏ p ∈ B j, Real.exp (-2 * g p) := by rw [Finset.mul_sum, Real.exp_sum]
      _ ≤ ∏ p ∈ B j, (1 - g p) := Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun p hp =>
          one_sub_ge_exp_neg_two_mul (hg_nn p (hB_sub j hp)) (hg_half p (hB_sub j hp))
  have hV_eq_prod : V = ∏ j : Fin L, Vj j := by
    dsimp only [V, Vj]
    rw [hP_eq_biUnion, Finset.prod_biUnion (fun i _ j _ hij => hB_disj hij)]
  -- Block expectation definitions
  let Dp (j : Fin L) : Finset (Finset ℕ) := (B j).powerset.filter (fun d => d.card ≤ 2 * k j)
  let Dm (j : Fin L) : Finset (Finset ℕ) := (B j).powerset.filter (fun d => d.card ≤ 2 * k j - 1)
  let Ep (j : Fin L) : ℝ := ∑ d ∈ Dp j, (-1 : ℝ) ^ d.card * ∏ p ∈ d, g p
  let Em (j : Fin L) : ℝ := ∑ d ∈ Dm j, (-1 : ℝ) ^ d.card * ∏ p ∈ d, g p
  have hVj_expand : ∀ j : Fin L, Vj j = ∑ d ∈ (B j).powerset, (-1 : ℝ) ^ d.card * ∏ p ∈ d, g p := by
    intro j
    dsimp only [Vj]
    rw [show (∏ p ∈ B j, (1 - g p)) = ∏ p ∈ B j, ((-g p) + 1) by
      refine Finset.prod_congr rfl fun _ _ => by ring, Finset.prod_add]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [Finset.prod_neg]
  have hEp_err : ∀ j : Fin L, |Ep j - Vj j| ≤ 2 * (2 : ℝ) ^ (-(k j : ℤ)) := by
    intro j
    rw [hVj_expand j]
    have hsplit := (Finset.sum_filter_add_sum_filter_not (B j).powerset
      (fun d => d.card ≤ 2 * k j) (fun d => (-1 : ℝ) ^ d.card * ∏ p ∈ d, g p)).symm
    rw [show Ep j - ∑ d ∈ (B j).powerset, (-1 : ℝ) ^ d.card * ∏ p ∈ d, g p =
        -(∑ d ∈ (B j).powerset.filter (fun d => ¬ d.card ≤ 2 * k j),
          (-1 : ℝ) ^ d.card * ∏ p ∈ d, g p) by dsimp only [Ep, Dp]; linarith, abs_neg]
    calc |∑ d ∈ (B j).powerset.filter (fun d => ¬ d.card ≤ 2 * k j),
            (-1 : ℝ) ^ d.card * ∏ p ∈ d, g p|
        ≤ ∑ d ∈ (B j).powerset.filter (fun d => ¬ d.card ≤ 2 * k j),
            |(-1 : ℝ) ^ d.card * ∏ p ∈ d, g p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ (B j).powerset.filter (fun d => 2 * k j ≤ d.card), ∏ p ∈ d, g p := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => by
            have := Finset.mem_filter.mp hd
            exact Finset.mem_filter.mpr ⟨this.1, by omega⟩) (fun d hd _ =>
              Finset.prod_nonneg fun p hp => hg_nn p (hB_sub j (Finset.mem_powerset.mp (Finset.mem_filter.mp hd).1 hp)))
          |> fun h => (Finset.sum_congr rfl fun d hd => by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_nonneg (Finset.prod_nonneg fun p hp =>
                hg_nn p (hB_sub j (Finset.mem_powerset.mp (Finset.mem_filter.mp hd).1 hp)))]).le.trans h
      _ ≤ 2 * (2 : ℝ) ^ (-(k j : ℤ)) :=
          sum_tail_four_pow_div_factorial (fun p hp => hg_nn p (hB_sub j hp)) (hS_le4 j) (by dsimp only [k]; omega)
  have hdiff_err : ∀ j : Fin L, 0 ≤ Ep j - Em j ∧ Ep j - Em j ≤ 2 * (2 : ℝ) ^ (-(k j : ℤ)) := by
    intro j
    have hsub_dm : Dm j ⊆ Dp j := fun d hd => by
      have := Finset.mem_filter.mp hd; exact Finset.mem_filter.mpr ⟨this.1, by omega⟩
    have heq : Ep j - Em j = ∑ d ∈ (B j).powersetCard (2 * k j), ∏ p ∈ d, g p := by
      dsimp only [Ep, Em]
      rw [← Finset.sum_sdiff hsub_dm, add_sub_cancel_right]
      have hsdiff : Dp j \ Dm j = (B j).powersetCard (2 * k j) := by
        ext d
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_powerset,
          Finset.mem_powersetCard, Dp, Dm]
        constructor
        · rintro ⟨⟨hsub, hle⟩, hnot⟩
          have : ¬ d.card ≤ 2 * k j - 1 := fun h => hnot ⟨hsub, h⟩
          exact ⟨hsub, by omega⟩
        · rintro ⟨hsub, heq'⟩
          exact ⟨⟨hsub, by omega⟩, fun ⟨_, h⟩ => by dsimp only [k] at heq' h; omega⟩
      rw [hsdiff]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [(Finset.mem_powersetCard.mp hd).2, Even.neg_one_pow ⟨k j, by ring⟩, one_mul]
    rw [heq]
    constructor
    · exact Finset.sum_nonneg fun d hd =>
        Finset.prod_nonneg fun p hp => hg_nn p (hB_sub j ((Finset.mem_powersetCard.mp hd).1 hp))
    · calc ∑ d ∈ (B j).powersetCard (2 * k j), ∏ p ∈ d, g p
          ≤ ∑ d ∈ (B j).powerset.filter (fun d => 2 * k j ≤ d.card), ∏ p ∈ d, g p :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => by
              have := Finset.mem_powersetCard.mp hd
              exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr this.1, this.2.ge⟩)
              (fun d hd _ => Finset.prod_nonneg fun p hp =>
                hg_nn p (hB_sub j (Finset.mem_powerset.mp (Finset.mem_filter.mp hd).1 hp)))
        _ ≤ 2 * (2 : ℝ) ^ (-(k j : ℤ)) :=
            sum_tail_four_pow_div_factorial (fun p hp => hg_nn p (hB_sub j hp)) (hS_le4 j) (by dsimp only [k]; omega)
  -- Ratio bounds for Ep j / Vj j and (Ep j - Em j) / Vj j
  have hsum_delta : ∑ j : Fin L, 2 * Real.exp 8 * (2 : ℝ) ^ (-(k j : ℤ)) ≤
      2 * Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ)) := by
    have hgeom : ∑ j : Fin L, (2 : ℝ) ^ (-(j.val + 1 : ℤ)) ≤ 1 := by
      have h1 : ∑ j : Fin L, (2 : ℝ) ^ (-(j.val + 1 : ℤ)) =
          ∑ i ∈ Finset.range L, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ i := by
        rw [Fin.sum_univ_eq_sum_range (fun i => (2 : ℝ) ^ (-((i : ℤ) + 1)))]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show -((i : ℤ) + 1) = -1 + -(i : ℤ) by omega, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          zpow_neg, zpow_neg, zpow_one, zpow_natCast, one_div_pow]
        norm_num
      rw [h1, ← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ L := by positivity
      have hsimp : (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ L - 1) / ((1 / 2 : ℝ) - 1)) = 1 - (1 / 2 : ℝ) ^ L := by ring
      linarith
    calc ∑ j : Fin L, 2 * Real.exp 8 * (2 : ℝ) ^ (-(k j : ℤ))
        = (2 * Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ))) * ∑ j : Fin L, (2 : ℝ) ^ (-(j.val + 1 : ℤ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [k]
          rw [show -((b + j.val + 1 : ℕ) : ℤ) = -(b : ℤ) + -(j.val + 1 : ℤ) by omega,
            zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          ring
      _ ≤ (2 * Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ))) * 1 := by gcongr
      _ = 2 * Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ)) := mul_one _
  have hEp_ratio : ∀ j : Fin L,
      let δ := 2 * Real.exp 8 * (2 : ℝ) ^ (-(k j : ℤ))
      (1 - δ) * Vj j ≤ Ep j ∧ Ep j ≤ (1 + δ) * Vj j := by
    intro j δ
    have hVj_pos : 0 < Vj j := (Real.exp_pos (-8)).trans_le (hVj_ge j)
    have hbound : |Ep j - Vj j| ≤ δ * Vj j := by
      calc |Ep j - Vj j|
          ≤ 2 * (2 : ℝ) ^ (-(k j : ℤ)) := hEp_err j
        _ = (2 * Real.exp 8 * (2 : ℝ) ^ (-(k j : ℤ))) * Real.exp (-8) := by
            rw [show 2 * Real.exp 8 * (2 : ℝ) ^ (-(k j : ℤ)) * Real.exp (-8) =
                2 * (2 : ℝ) ^ (-(k j : ℤ)) * (Real.exp 8 * Real.exp (-8)) by ring,
              ← Real.exp_add]; norm_num
        _ ≤ δ * Vj j := by gcongr; exact hVj_ge j
    exact ⟨by linarith [(abs_le.mp hbound).1], by linarith [(abs_le.mp hbound).2]⟩
  have hdelta_le_half : ∀ j : Fin L, 2 * Real.exp 8 * (2 : ℝ) ^ (-(k j : ℤ)) ≤ 1 / 2 := fun j => by
    have h1 : 2 * Real.exp 8 * (2 : ℝ) ^ (-(k j : ℤ)) ≤
        ∑ i : Fin L, 2 * Real.exp 8 * (2 : ℝ) ^ (-(k i : ℤ)) :=
      Finset.single_le_sum (f := fun i : Fin L => 2 * Real.exp 8 * (2 : ℝ) ^ (-(k i : ℤ)))
        (fun _ _ => by positivity) (Finset.mem_univ j)
    linarith [h1.trans hsum_delta, hη_small]
  have hEp_nn : ∀ j : Fin L, 0 ≤ Ep j := fun j => by
    have := (hEp_ratio j).1
    have hVj_pos : 0 < Vj j := (Real.exp_pos (-8)).trans_le (hVj_ge j)
    nlinarith [hdelta_le_half j]
  have hV_nn : 0 ≤ V := by
    rw [hV_eq_prod]; exact Finset.prod_nonneg fun j _ => (Real.exp_pos (-8)).le.trans (hVj_ge j)
  -- Product bounds on ∏ Ep j
  have hprod_Ep_upper : ∏ j : Fin L, Ep j ≤ V * (1 + 4 * Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ))) := by
    have h1 : ∏ j : Fin L, Ep j ≤ V * ∏ j : Fin L, (1 + 2 * Real.exp 8 * (2 : ℝ) ^ (-(k j : ℤ))) := by
      rw [hV_eq_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun j _ => hEp_nn j) fun j _ => by linarith [(hEp_ratio j).2]
    have h2 : ∏ j : Fin L, (1 + 2 * Real.exp 8 * (2 : ℝ) ^ (-(k j : ℤ))) ≤
        Real.exp (2 * Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ))) := by
      calc ∏ j : Fin L, (1 + 2 * Real.exp 8 * (2 : ℝ) ^ (-(k j : ℤ)))
          ≤ ∏ j : Fin L, Real.exp (2 * Real.exp 8 * (2 : ℝ) ^ (-(k j : ℤ))) :=
            Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ =>
              by linarith [Real.add_one_le_exp (2 * Real.exp 8 * (2 : ℝ) ^ (-(k j : ℤ)))]
        _ = Real.exp (∑ j : Fin L, 2 * Real.exp 8 * (2 : ℝ) ^ (-(k j : ℤ))) := (Real.exp_sum ..).symm
        _ ≤ Real.exp (2 * Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ))) := Real.exp_le_exp.mpr hsum_delta
    have h3 : Real.exp (2 * Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ))) ≤
        1 + 4 * Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ)) := by
      set x := 2 * Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ))
      have hx0 : 0 ≤ x := by positivity
      have hx1 : x ≤ 1 / 2 := by linarith [hη_small]
      have hpos : 0 < 1 - x := by linarith
      have := Real.add_one_le_exp (-x)
      have hinv : Real.exp x ≤ (1 - x)⁻¹ := by
        have hmul : Real.exp x * (1 - x) ≤ Real.exp x * Real.exp (-x) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos x).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
        exact (le_inv_comm₀ hpos (Real.exp_pos x)).mp (by
          have h1 : 1 - x ≤ 1 / Real.exp x := (le_div_iff₀' (Real.exp_pos x)).mpr (by linarith)
          rwa [one_div] at h1)
      have hfrac : (1 - x)⁻¹ ≤ 1 + 2 * x := by
        rw [inv_le_iff_one_le_mul₀ hpos]; nlinarith
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) hV_nn)
  have hprod_Ep_lower : V * (1 - 2 * Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ))) ≤ ∏ j : Fin L, Ep j := by
    have h1 : V * ∏ j : Fin L, (1 - 2 * Real.exp 8 * (2 : ℝ) ^ (-(k j : ℤ))) ≤ ∏ j : Fin L, Ep j := by
      rw [hV_eq_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun j _ => mul_nonneg ((Real.exp_pos (-8)).le.trans (hVj_ge j))
        (by linarith [hdelta_le_half j])) fun j _ => by linarith [(hEp_ratio j).1]
    have hprod_sub : ∀ (s : Finset (Fin L)) (δ : Fin L → ℝ),
        (∀ j ∈ s, 0 ≤ δ j ∧ δ j ≤ 1) →
        1 - ∑ j ∈ s, δ j ≤ ∏ j ∈ s, (1 - δ j) := by
      intro s δ hδ
      induction s using Finset.induction with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha]
        have ha' := hδ a (Finset.mem_insert_self a t)
        have ht' : ∀ j ∈ t, 0 ≤ δ j ∧ δ j ≤ 1 := fun j hj => hδ j (Finset.mem_insert_of_mem hj)
        have iht := ih ht'
        have hsum_nn : 0 ≤ ∑ j ∈ t, δ j := Finset.sum_nonneg fun j hj => (ht' j hj).1
        have := mul_le_mul_of_nonneg_left iht (by linarith : 0 ≤ 1 - δ a)
        nlinarith
    have h2 := hprod_sub Finset.univ (fun j => 2 * Real.exp 8 * (2 : ℝ) ^ (-(k j : ℤ)))
      (fun j _ => ⟨by positivity, by linarith [hdelta_le_half j]⟩)
    calc V * (1 - 2 * Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ)))
        ≤ V * (1 - ∑ j : Fin L, 2 * Real.exp 8 * (2 : ℝ) ^ (-(k j : ℤ))) := by
          gcongr
      _ ≤ V * ∏ j : Fin L, (1 - 2 * Real.exp 8 * (2 : ℝ) ^ (-(k j : ℤ))) := by gcongr
      _ ≤ ∏ j : Fin L, Ep j := h1
  -- Direct clean proof of the two-sided Brun bound without the intermediate placeholder!
  let sifted := A.filter (fun m => ∀ p ∈ P, ¬ p ∣ f m)
  -- Helper: expand any family D : Fin L → Finset (Finset ℕ) with D j ⊆ Dp j
  have hexpand_clean : ∀ (D : Fin L → Finset (Finset ℕ)), (∀ j, D j ⊆ Dp j) →
      |(∑ m ∈ A, ∏ j : Fin L, ∑ d ∈ D j, if (∏ p ∈ d, p) ∣ f m then (-1 : ℝ) ^ d.card else 0) -
        (A.card : ℝ) * (∏ j : Fin L, ∑ d ∈ D j, (-1 : ℝ) ^ d.card * ∏ p ∈ d, g p)| ≤
      (z : ℝ) ^ (8 * b + 16) := by
    intro D hD
    let Tuples := Fintype.piFinset D
    have hD_le_4b8 : ∀ t ∈ Tuples, ∏ p ∈ Finset.univ.biUnion t, p ≤ z ^ (4 * b + 8) := by
      intro t ht
      have ht_mem : ∀ j, t j ∈ Dp j := fun j => hD j (Fintype.mem_piFinset.mp ht j)
      have hcard_log : ∑ j : Fin L, ((t j).card : ℝ) * Real.log (cut j.val : ℝ) ≤
          (4 * (b : ℝ) + 8) * Real.log (z : ℝ) := by
        have hterm : ∀ j : Fin L, ((t j).card : ℝ) * Real.log (cut j.val : ℝ) ≤
            (2 * (b : ℝ) + 2 * (j.val : ℝ) + 2) * (1 / 2 : ℝ) ^ j.val * Real.log (z : ℝ) := by
          intro j
          have hc : ((t j).card : ℝ) ≤ 2 * (b : ℝ) + 2 * (j.val : ℝ) + 2 := by
            have := (Finset.mem_filter.mp (ht_mem j)).2
            dsimp only [k] at this; exact_mod_cast (by omega : (t j).card ≤ 2 * b + 2 * j.val + 2)
          have hcutj_pos : 0 < cut j.val := lt_of_lt_of_le (by omega : 0 < W) (le_max_left _ _)
          have hl : Real.log (cut j.val : ℝ) ≤ (1 / 2 : ℝ) ^ j.val * Real.log (z : ℝ) := by
            have hle : (cut j.val : ℝ) ≤ (z : ℝ) ^ ((1 / 2 : ℝ) ^ j.val) := by
              dsimp only [cut]; rw [Nat.cast_max]
              exact max_le (hL_min j.val j.isLt).le (Nat.floor_le (by positivity))
            rw [← Real.log_rpow hz_pos]
            exact Real.log_le_log (by exact_mod_cast hcutj_pos) hle
          have := mul_le_mul hc hl (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ cut j.val))) (by positivity)
          linarith
        have hgeom1 : ∑ j : Fin L, (1 / 2 : ℝ) ^ j.val ≤ 2 := by
          rw [Fin.sum_univ_eq_sum_range (fun i => (1 / 2 : ℝ) ^ i),
            geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          have hnn : 0 ≤ (1 / 2 : ℝ) ^ L := by positivity
          have hs : ((1 / 2 : ℝ) ^ L - 1) / ((1 / 2 : ℝ) - 1) = 2 - 2 * (1 / 2 : ℝ) ^ L := by ring
          linarith
        have hgeom2 : ∑ j : Fin L, (j.val : ℝ) * (1 / 2 : ℝ) ^ j.val ≤ 2 := by
          have hdiff2 : ∀ i : ℕ, (i : ℝ) * (1 / 2 : ℝ) ^ i =
              (2 * (i : ℝ) + 2) * (1 / 2 : ℝ) ^ i - (2 * ((i + 1 : ℕ) : ℝ) + 2) * (1 / 2 : ℝ) ^ (i + 1) := by
            intro i; push_cast; rw [pow_succ]; ring
          have htele2 : ∀ n : ℕ, ∑ i ∈ Finset.range n, (i : ℝ) * (1 / 2 : ℝ) ^ i =
              2 - (2 * (n : ℝ) + 2) * (1 / 2 : ℝ) ^ n := by
            intro n; induction n with
            | zero => simp
            | succ n ih => rw [Finset.sum_range_succ, ih, hdiff2 n]; ring
          rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ) * (1 / 2 : ℝ) ^ i), htele2 L]
          have : 0 ≤ (2 * (L : ℝ) + 2) * (1 / 2 : ℝ) ^ L := by positivity
          linarith
        calc ∑ j : Fin L, ((t j).card : ℝ) * Real.log (cut j.val : ℝ)
            ≤ ∑ j : Fin L, (2 * (b : ℝ) + 2 * (j.val : ℝ) + 2) * (1 / 2 : ℝ) ^ j.val * Real.log (z : ℝ) :=
              Finset.sum_le_sum fun j _ => hterm j
          _ = ((2 * (b : ℝ) + 2) * ∑ j : Fin L, (1 / 2 : ℝ) ^ j.val +
              2 * ∑ j : Fin L, (j.val : ℝ) * (1 / 2 : ℝ) ^ j.val) * Real.log (z : ℝ) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
              refine Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ ((2 * (b : ℝ) + 2) * 2 + 2 * 2) * Real.log (z : ℝ) := by gcongr
          _ = (4 * (b : ℝ) + 8) * Real.log (z : ℝ) := by ring
      have ht_disj : Pairwise fun i j : Fin L => Disjoint (t i) (t j) := fun i j hij =>
        (hB_disj hij).mono (Finset.mem_powerset.mp (Finset.mem_filter.mp (ht_mem i)).1)
          (Finset.mem_powerset.mp (Finset.mem_filter.mp (ht_mem j)).1)
      have hr : ((∏ p ∈ Finset.univ.biUnion t, p : ℕ) : ℝ) ≤ (z : ℝ) ^ (4 * b + 8) := by
        have hpos : ∀ p ∈ Finset.univ.biUnion t, (0 : ℝ) < (p : ℝ) := fun p hp => by
          obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hp
          have := (Finset.mem_filter.mp (hB_sub j (Finset.mem_powerset.mp (Finset.mem_filter.mp (ht_mem j)).1 hj))).2.pos
          positivity
        rw [Nat.cast_prod, ← Real.log_le_log_iff (Finset.prod_pos hpos) (by positivity),
          Real.log_prod (fun p hp => (hpos p hp).ne'), Real.log_pow,
          Finset.sum_biUnion (fun i _ j _ hij => ht_disj hij)]
        have hle : ∑ j : Fin L, ∑ p ∈ t j, Real.log (p : ℝ) ≤
            ∑ j : Fin L, ((t j).card : ℝ) * Real.log (cut j.val : ℝ) :=
          Finset.sum_le_sum fun j _ => by
            calc ∑ p ∈ t j, Real.log (p : ℝ)
                ≤ ∑ _p ∈ t j, Real.log (cut j.val : ℝ) := Finset.sum_le_sum fun p hp => by
                  have hmem := (Finset.mem_powerset.mp (Finset.mem_filter.mp (ht_mem j)).1) hp
                  have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hmem).1
                  exact Real.log_le_log (by exact_mod_cast (Finset.mem_filter.mp hmem).2.pos) (by exact_mod_cast hIoc.2)
              _ = ((t j).card : ℝ) * Real.log (cut j.val : ℝ) := by simp
        calc ∑ j : Fin L, ∑ p ∈ t j, Real.log (p : ℝ)
            ≤ (4 * (b : ℝ) + 8) * Real.log (z : ℝ) := hle.trans hcard_log
          _ = ((4 * b + 8 : ℕ) : ℝ) * Real.log (z : ℝ) := by push_cast; ring
      exact_mod_cast hr
    have hD_pos : ∀ t ∈ Tuples, 1 ≤ ∏ p ∈ Finset.univ.biUnion t, p := fun t ht =>
      Nat.succ_le_of_lt <| Finset.prod_pos fun p hp => by
        rw [Finset.mem_biUnion] at hp
        rcases hp with ⟨j, _, hj⟩
        have hmem := Finset.mem_powerset.mp (Finset.mem_filter.mp (hD j (Fintype.mem_piFinset.mp ht j))).1 hj
        exact (Finset.mem_filter.mp (hB_sub j hmem)).2.pos
    have hinj : Set.InjOn (fun t : Fin L → Finset ℕ => ∏ p ∈ Finset.univ.biUnion t, p)
        (Tuples : Set (Fin L → Finset ℕ)) := by
      intro t₁ ht₁ t₂ ht₂ heq
      have hpf : ∀ t ∈ Tuples, (∏ p ∈ Finset.univ.biUnion t, p).primeFactors = Finset.univ.biUnion t := by
        intro t ht
        have hpr : ∀ p ∈ Finset.univ.biUnion t, p.Prime := fun p hp => by
          obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hp
          exact (Finset.mem_filter.mp (hB_sub j (Finset.mem_powerset.mp (Finset.mem_filter.mp (hD j (Fintype.mem_piFinset.mp ht j))).1 hj))).2
        have haux : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → (∏ p ∈ s, p).primeFactors = s := by
          intro s hs
          induction s using Finset.induction with
          | empty => simp
          | @insert a u ha ih =>
            have ha_pr := hs a (Finset.mem_insert_self a u)
            have hu_pr : ∀ p ∈ u, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
            have hu_ne : ∏ p ∈ u, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hu_pr p hp).ne_zero
            rw [Finset.prod_insert ha, Nat.primeFactors_mul ha_pr.ne_zero hu_ne,
              ha_pr.primeFactors, ih hu_pr, Finset.singleton_union]
        exact haux _ hpr
      have hbiU_eq : Finset.univ.biUnion t₁ = Finset.univ.biUnion t₂ := by
        dsimp only at heq
        rw [← hpf t₁ ht₁, ← hpf t₂ ht₂, heq]
      funext j; ext p
      have hsub1 : t₁ j ⊆ B j := Finset.mem_powerset.mp (Finset.mem_filter.mp (hD j (Fintype.mem_piFinset.mp ht₁ j))).1
      have hsub2 : t₂ j ⊆ B j := Finset.mem_powerset.mp (Finset.mem_filter.mp (hD j (Fintype.mem_piFinset.mp ht₂ j))).1
      constructor
      · intro hp
        obtain ⟨j', _, hj'⟩ := Finset.mem_biUnion.mp (hbiU_eq ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hp⟩)
        have hsub2' : t₂ j' ⊆ B j' := Finset.mem_powerset.mp (Finset.mem_filter.mp (hD j' (Fintype.mem_piFinset.mp ht₂ j'))).1
        have : j' = j := by by_contra hne; exact Finset.disjoint_left.mp (hB_disj hne) (hsub2' hj') (hsub1 hp)
        subst this; exact hj'
      · intro hp
        obtain ⟨j', _, hj'⟩ := Finset.mem_biUnion.mp (hbiU_eq.symm ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hp⟩)
        have hsub1' : t₁ j' ⊆ B j' := Finset.mem_powerset.mp (Finset.mem_filter.mp (hD j' (Fintype.mem_piFinset.mp ht₁ j'))).1
        have : j' = j := by by_contra hne; exact Finset.disjoint_left.mp (hB_disj hne) (hsub1' hj') (hsub2 hp)
        subst this; exact hj'
    have htotal_eq : (∑ m ∈ A, ∏ j : Fin L, ∑ d ∈ D j, if (∏ p ∈ d, p) ∣ f m then (-1 : ℝ) ^ d.card else 0) =
        ∑ t ∈ Tuples, (-1 : ℝ) ^ (∑ j : Fin L, (t j).card) *
          ((A.filter fun m => (∏ p ∈ Finset.univ.biUnion t, p) ∣ f m).card : ℝ) := by
      have h1 : ∀ m ∈ A,
          (∏ j : Fin L, ∑ d ∈ D j, if (∏ p ∈ d, p) ∣ f m then (-1 : ℝ) ^ d.card else 0) =
          ∑ t ∈ Tuples, (-1 : ℝ) ^ (∑ j : Fin L, (t j).card) *
            (if (∏ p ∈ Finset.univ.biUnion t, p) ∣ f m then (1 : ℝ) else 0) := by
        intro m _
        rw [Finset.prod_univ_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have ht_mem : ∀ j, t j ∈ Dp j := fun j => hD j (Fintype.mem_piFinset.mp ht j)
        have ht_disj : Pairwise fun i j : Fin L => Disjoint (t i) (t j) := fun i j hij =>
          (hB_disj hij).mono (Finset.mem_powerset.mp (Finset.mem_filter.mp (ht_mem i)).1)
            (Finset.mem_powerset.mp (Finset.mem_filter.mp (ht_mem j)).1)
        have hbiU : (∏ p ∈ Finset.univ.biUnion t, p) = ∏ j : Fin L, ∏ p ∈ t j, p :=
          Finset.prod_biUnion (fun i _ j _ hij => ht_disj hij)
        have hdvd_iff : (∏ p ∈ Finset.univ.biUnion t, p) ∣ f m ↔ ∀ j : Fin L, (∏ p ∈ t j, p) ∣ f m := by
          rw [hbiU]; constructor
          · intro h j; exact dvd_trans (Finset.dvd_prod_of_mem (fun i => ∏ p ∈ t i, p) (Finset.mem_univ j)) h
          · intro hall
            have hpr_all : ∀ p ∈ Finset.univ.biUnion t, p.Prime := fun p hp => by
              obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hp
              exact (Finset.mem_filter.mp (hB_sub j (Finset.mem_powerset.mp (Finset.mem_filter.mp (ht_mem j)).1 hj))).2
            rw [← hbiU]
            refine Finset.prod_primes_dvd (f m) (fun p hp => (hpr_all p hp).prime) fun p hp => ?_
            obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hp
            exact dvd_trans (Finset.dvd_prod_of_mem _ hj) (hall j)
        by_cases hall : ∀ j : Fin L, (∏ p ∈ t j, p) ∣ f m
        · rw [ite_eq_left (hdvd_iff.mpr hall), mul_one, ← Finset.prod_pow_eq_pow_sum]
          exact Finset.prod_congr rfl fun j _ => ite_eq_left (hall j)
        · rw [ite_eq_right (fun h => hall (hdvd_iff.mp h)), mul_zero]
          push Not at hall; obtain ⟨j, hj⟩ := hall
          exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hmain_eq : (∏ j : Fin L, ∑ d ∈ D j, (-1 : ℝ) ^ d.card * ∏ p ∈ d, g p) =
        ∑ t ∈ Tuples, (-1 : ℝ) ^ (∑ j : Fin L, (t j).card) * (∏ p ∈ Finset.univ.biUnion t, g p) := by
      rw [Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht_mem : ∀ j, t j ∈ Dp j := fun j => hD j (Fintype.mem_piFinset.mp ht j)
      have ht_disj : Pairwise fun i j : Fin L => Disjoint (t i) (t j) := fun i j hij =>
        (hB_disj hij).mono (Finset.mem_powerset.mp (Finset.mem_filter.mp (ht_mem i)).1)
          (Finset.mem_powerset.mp (Finset.mem_filter.mp (ht_mem j)).1)
      rw [Finset.prod_biUnion (fun i _ j _ hij => ht_disj hij), Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
    rw [htotal_eq, hmain_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hsum_rem : ∑ t ∈ Tuples, ∏ p ∈ Finset.univ.biUnion t, (ν p : ℝ) ≤ (z : ℝ) ^ (8 * b + 16) := by
      have hcard_le : Tuples.card ≤ z ^ (4 * b + 8) := by
        have hsub_img : Tuples.image (fun t => ∏ p ∈ Finset.univ.biUnion t, p) ⊆
            Finset.Icc 1 (z ^ (4 * b + 8)) := by
          intro d hd
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hd
          exact Finset.mem_Icc.mpr ⟨hD_pos t ht, hD_le_4b8 t ht⟩
        calc Tuples.card
            = (Tuples.image (fun t => ∏ p ∈ Finset.univ.biUnion t, p)).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.Icc 1 (z ^ (4 * b + 8))).card := Finset.card_le_card hsub_img
          _ = z ^ (4 * b + 8) := by simp
      calc ∑ t ∈ Tuples, ∏ p ∈ Finset.univ.biUnion t, (ν p : ℝ)
          ≤ ∑ _t ∈ Tuples, (z : ℝ) ^ (4 * b + 8) := Finset.sum_le_sum fun t ht => by
            have hle_p : ∏ p ∈ Finset.univ.biUnion t, (ν p : ℝ) ≤ ∏ p ∈ Finset.univ.biUnion t, (p : ℝ) :=
              Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p hp => by
                obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hp
                have hmem := hB_sub j (Finset.mem_powerset.mp (Finset.mem_filter.mp (hD j (Fintype.mem_piFinset.mp ht j))).1 hj)
                have h2 : (ν p : ℝ) ≤ 2 := by exact_mod_cast hν_le p hmem
                have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hmem).2.two_le
                linarith
            exact hle_p.trans (by rw [← Nat.cast_prod]; exact_mod_cast hD_le_4b8 t ht)
        _ = (Tuples.card : ℝ) * (z : ℝ) ^ (4 * b + 8) := by simp
        _ ≤ (z : ℝ) ^ (4 * b + 8) * (z : ℝ) ^ (4 * b + 8) := by gcongr; exact_mod_cast hcard_le
        _ = (z : ℝ) ^ (8 * b + 16) := by rw [← pow_add]; congr 1; omega
    calc |∑ t ∈ Tuples, ((-1 : ℝ) ^ (∑ j : Fin L, (t j).card) *
            ((A.filter fun m => (∏ p ∈ Finset.univ.biUnion t, p) ∣ f m).card : ℝ) -
          (A.card : ℝ) * ((-1 : ℝ) ^ (∑ j : Fin L, (t j).card) * ∏ p ∈ Finset.univ.biUnion t, g p))|
        ≤ ∑ t ∈ Tuples, |(-1 : ℝ) ^ (∑ j : Fin L, (t j).card) *
            (((A.filter fun m => (∏ p ∈ Finset.univ.biUnion t, p) ∣ f m).card : ℝ) -
              (A.card : ℝ) * ∏ p ∈ Finset.univ.biUnion t, g p)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_congr rfl fun t _ => ?_).le
          congr 1; ring
      _ ≤ ∑ t ∈ Tuples, ∏ p ∈ Finset.univ.biUnion t, (ν p : ℝ) :=
          Finset.sum_le_sum fun t ht => by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            exact hrem _ fun p hp => by
              obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hp
              exact hB_sub j (Finset.mem_powerset.mp (Finset.mem_filter.mp (hD j (Fintype.mem_piFinset.mp ht j))).1 hj)
      _ ≤ (z : ℝ) ^ (8 * b + 16) := hsum_rem
  -- Now prove both Upper and Lower bounds cleanly!
  have hgp_bd : ∀ m (j : Fin L),
      let gp := ∑ d ∈ Dp j, if (∏ p ∈ d, p) ∣ f m then (-1 : ℝ) ^ d.card else 0
      let gm := ∑ d ∈ Dm j, if (∏ p ∈ d, p) ∣ f m then (-1 : ℝ) ^ d.card else 0
      let fi := if (∀ p ∈ B j, ¬ p ∣ f m) then (1 : ℝ) else 0
      0 ≤ fi ∧ fi ≤ 1 ∧ gm ≤ fi ∧ fi ≤ gp ∧ (fi = 1 → gm = 1 ∧ gp = 1) := by
    intro m j
    have hbb := brun_block_bounds (k j) (B j) (f m)
      (fun p hp => (Finset.mem_filter.mp (hB_sub j hp)).2) (by dsimp only [k]; omega)
    refine ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num, hbb.2.1, hbb.2.2.1, hbb.2.2.2⟩
  have hind_prod : ∀ m, (if (∀ p ∈ P, ¬ p ∣ f m) then (1 : ℝ) else 0) =
      ∏ j : Fin L, (if (∀ p ∈ B j, ¬ p ∣ f m) then (1 : ℝ) else 0) := by
    intro m
    by_cases h : ∀ p ∈ P, ¬ p ∣ f m
    · rw [ite_eq_left h]
      exact (Finset.prod_eq_one fun j _ => ite_eq_left fun p hp => h p (hB_sub j hp)).symm
    · rw [ite_eq_right h]; push Not at h; obtain ⟨p, hp, hdiv⟩ := h
      rw [hP_eq_biUnion] at hp; obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hp
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right fun hall => hall p hj hdiv)).symm
  have hsifted_eq : (sifted.card : ℝ) = ∑ m ∈ A, if (∀ p ∈ P, ¬ p ∣ f m) then (1 : ℝ) else 0 := by
    dsimp only [sifted]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- 1. UPPER BOUND
  have hupper : (sifted.card : ℝ) ≤ (A.card : ℝ) * V * (1 + err) + rem := by
    have h1 : (sifted.card : ℝ) ≤
        ∑ m ∈ A, ∏ j : Fin L, ∑ d ∈ Dp j, if (∏ p ∈ d, p) ∣ f m then (-1 : ℝ) ^ d.card else 0 := by
      rw [hsifted_eq]
      refine Finset.sum_le_sum fun m _ => ?_
      rw [hind_prod m]
      exact Finset.prod_le_prod₀ (fun j _ => (hgp_bd m j).1) (fun j _ => (hgp_bd m j).2.2.2.1)
    have h2 := (abs_le.mp (hexpand_clean Dp (fun _ => Subset.rfl))).2
    have hrem_le : (z : ℝ) ^ (8 * b + 16) ≤ rem := by
      dsimp only [rem]
      have hz1 : (1 : ℝ) ≤ (z : ℝ) + 1 := by linarith
      have hnn : 0 ≤ (z : ℝ) ^ (8 * b + 16) := by positivity
      nlinarith
    have herr_le : (A.card : ℝ) * (∏ j : Fin L, Ep j) ≤ (A.card : ℝ) * V * (1 + err) := by
      have h48 : 4 * Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ)) ≤ err := by
        dsimp only [err]; linarith [mul_nonneg (Real.exp_pos 8).le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(b : ℤ)))]
      have hstep1 : (A.card : ℝ) * ∏ j : Fin L, Ep j ≤
          (A.card : ℝ) * (V * (1 + 4 * Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ)))) :=
        mul_le_mul_of_nonneg_left hprod_Ep_upper (Nat.cast_nonneg _)
      have hstep2 : (A.card : ℝ) * (V * (1 + 4 * Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ)))) ≤
          (A.card : ℝ) * (V * (1 + err)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hV_nn) (Nat.cast_nonneg _)
      linarith
    linarith
  -- 2. LOWER BOUND
  have hlower : (A.card : ℝ) * V * (1 - err) - rem ≤ (sifted.card : ℝ) := by
    let Dswap (j₀ j : Fin L) : Finset (Finset ℕ) := if j = j₀ then Dm j else Dp j
    have hDswap_sub : ∀ j₀ j, Dswap j₀ j ⊆ Dp j := fun j₀ j => by
      dsimp only [Dswap]; split_ifs with h
      · intro d hd; have := Finset.mem_filter.mp hd; exact Finset.mem_filter.mpr ⟨this.1, by omega⟩
      · exact Subset.rfl
    have hpt_lo : ∀ m ∈ A,
        (∏ j : Fin L, ∑ d ∈ Dp j, if (∏ p ∈ d, p) ∣ f m then (-1 : ℝ) ^ d.card else 0) -
        ∑ j₀ : Fin L,
          ((∏ j : Fin L, ∑ d ∈ Dp j, if (∏ p ∈ d, p) ∣ f m then (-1 : ℝ) ^ d.card else 0) -
           (∏ j : Fin L, ∑ d ∈ Dswap j₀ j, if (∏ p ∈ d, p) ∣ f m then (-1 : ℝ) ^ d.card else 0)) ≤
        if (∀ p ∈ P, ¬ p ∣ f m) then (1 : ℝ) else 0 := by
      intro m _
      rw [hind_prod m]
      let fp (j : Fin L) := ∑ d ∈ Dp j, if (∏ p ∈ d, p) ∣ f m then (-1 : ℝ) ^ d.card else 0
      let fm (j : Fin L) := ∑ d ∈ Dm j, if (∏ p ∈ d, p) ∣ f m then (-1 : ℝ) ^ d.card else 0
      have heq_term : ∀ j₀ : Fin L,
          (∏ j : Fin L, fp j) - (∏ j : Fin L, ∑ d ∈ Dswap j₀ j, if (∏ p ∈ d, p) ∣ f m then (-1 : ℝ) ^ d.card else 0) =
          (fp j₀ - fm j₀) * ∏ i ∈ Finset.univ.erase j₀, fp i := by
        intro j₀
        rw [← Finset.mul_prod_erase Finset.univ fp (Finset.mem_univ j₀),
          ← Finset.mul_prod_erase Finset.univ
            (fun j => ∑ d ∈ Dswap j₀ j, if (∏ p ∈ d, p) ∣ f m then (-1 : ℝ) ^ d.card else 0)
            (Finset.mem_univ j₀)]
        have h1 : (∑ d ∈ Dswap j₀ j₀, if (∏ p ∈ d, p) ∣ f m then (-1 : ℝ) ^ d.card else 0) = fm j₀ := by
          simp [Dswap, fm]
        have h2 : ∏ i ∈ Finset.univ.erase j₀,
            (∑ d ∈ Dswap j₀ i, if (∏ p ∈ d, p) ∣ f m then (-1 : ℝ) ^ d.card else 0) =
            ∏ i ∈ Finset.univ.erase j₀, fp i :=
          Finset.prod_congr rfl fun i hi => by
            simp [Dswap, (Finset.mem_erase.mp hi).1, fp]
        rw [h1, h2]; ring
      rw [Finset.sum_congr rfl fun j₀ _ => heq_term j₀]
      exact prod_ind_ge_brun_lower _ fm fp (fun j => hgp_bd m j)
        (fun j => by split_ifs <;> simp)
    have hsum_lo := Finset.sum_le_sum hpt_lo
    rw [← hsifted_eq, Finset.sum_sub_distrib, Finset.sum_comm] at hsum_lo
    have hmain_lo := (abs_le.mp (hexpand_clean Dp (fun _ => Subset.rfl))).1
    have hswap_up : ∀ j₀ : Fin L,
        ∑ m ∈ A,
          ((∏ j : Fin L, ∑ d ∈ Dp j, if (∏ p ∈ d, p) ∣ f m then (-1 : ℝ) ^ d.card else 0) -
           (∏ j : Fin L, ∑ d ∈ Dswap j₀ j, if (∏ p ∈ d, p) ∣ f m then (-1 : ℝ) ^ d.card else 0)) ≤
        (A.card : ℝ) * ((Ep j₀ - Em j₀) * ∏ i ∈ Finset.univ.erase j₀, Ep i) + 2 * (z : ℝ) ^ (8 * b + 16) := by
      intro j₀
      rw [Finset.sum_sub_distrib]
      have h1 := (abs_le.mp (hexpand_clean Dp (fun _ => Subset.rfl))).2
      have h2 := (abs_le.mp (hexpand_clean (Dswap j₀) (hDswap_sub j₀))).1
      have hdiff_eq : (∏ j : Fin L, Ep j) -
          (∏ j : Fin L, ∑ d ∈ Dswap j₀ j, (-1 : ℝ) ^ d.card * ∏ p ∈ d, g p) =
          (Ep j₀ - Em j₀) * ∏ i ∈ Finset.univ.erase j₀, Ep i := by
        rw [← Finset.mul_prod_erase Finset.univ Ep (Finset.mem_univ j₀),
          ← Finset.mul_prod_erase Finset.univ
            (fun j => ∑ d ∈ Dswap j₀ j, (-1 : ℝ) ^ d.card * ∏ p ∈ d, g p) (Finset.mem_univ j₀)]
        have ha : (∑ d ∈ Dswap j₀ j₀, (-1 : ℝ) ^ d.card * ∏ p ∈ d, g p) = Em j₀ := by
          simp [Dswap, Em]
        have hb' : ∏ i ∈ Finset.univ.erase j₀,
            (∑ d ∈ Dswap j₀ i, (-1 : ℝ) ^ d.card * ∏ p ∈ d, g p) =
            ∏ i ∈ Finset.univ.erase j₀, Ep i :=
          Finset.prod_congr rfl fun i hi => by
            simp [Dswap, (Finset.mem_erase.mp hi).1, Ep]
        rw [ha, hb']; ring
      have hdiff_eq' : (A.card : ℝ) * (∏ j : Fin L, Ep j) -
          (A.card : ℝ) * (∏ j : Fin L, ∑ d ∈ Dswap j₀ j, (-1 : ℝ) ^ d.card * ∏ p ∈ d, g p) =
          (A.card : ℝ) * ((Ep j₀ - Em j₀) * ∏ i ∈ Finset.univ.erase j₀, Ep i) := by
        rw [← mul_sub, hdiff_eq]
      dsimp only [Ep] at hdiff_eq'
      linarith
    have hsum_swap_main : ∑ j₀ : Fin L, (Ep j₀ - Em j₀) * (∏ i ∈ Finset.univ.erase j₀, Ep i) ≤
        V * (4 * Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ))) := by
      have hterm : ∀ j₀ : Fin L,
          (Ep j₀ - Em j₀) * (∏ i ∈ Finset.univ.erase j₀, Ep i) ≤
          (2 * Real.exp 8 * (2 : ℝ) ^ (-(k j₀ : ℤ))) * (V * 2) := by
        intro j₀
        have hVj_pos : 0 < Vj j₀ := (Real.exp_pos (-8)).trans_le (hVj_ge j₀)
        have hdiff_le : Ep j₀ - Em j₀ ≤ (2 * Real.exp 8 * (2 : ℝ) ^ (-(k j₀ : ℤ))) * Vj j₀ := by
          calc Ep j₀ - Em j₀
              ≤ 2 * (2 : ℝ) ^ (-(k j₀ : ℤ)) := (hdiff_err j₀).2
            _ = (2 * Real.exp 8 * (2 : ℝ) ^ (-(k j₀ : ℤ))) * Real.exp (-8) := by
                rw [show 2 * Real.exp 8 * (2 : ℝ) ^ (-(k j₀ : ℤ)) * Real.exp (-8) =
                    2 * (2 : ℝ) ^ (-(k j₀ : ℤ)) * (Real.exp 8 * Real.exp (-8)) by ring,
                  ← Real.exp_add]; norm_num
            _ ≤ (2 * Real.exp 8 * (2 : ℝ) ^ (-(k j₀ : ℤ))) * Vj j₀ := by gcongr; exact hVj_ge j₀
        have hprod_le : Vj j₀ * ∏ i ∈ Finset.univ.erase j₀, Ep i ≤ V * 2 := by
          have herase : ∏ i ∈ Finset.univ.erase j₀, Ep i ≤
              (∏ i ∈ Finset.univ.erase j₀, Vj i) * ∏ i ∈ Finset.univ.erase j₀,
                (1 + 2 * Real.exp 8 * (2 : ℝ) ^ (-(k i : ℤ))) := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_le_prod₀ (fun i _ => hEp_nn i) fun i _ => by linarith [(hEp_ratio i).2]
          have hrest_le : ∏ i ∈ Finset.univ.erase j₀, (1 + 2 * Real.exp 8 * (2 : ℝ) ^ (-(k i : ℤ))) ≤ 2 := by
            calc ∏ i ∈ Finset.univ.erase j₀, (1 + 2 * Real.exp 8 * (2 : ℝ) ^ (-(k i : ℤ)))
                ≤ ∏ i ∈ Finset.univ, (1 + 2 * Real.exp 8 * (2 : ℝ) ^ (-(k i : ℤ))) :=
                  Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.erase_subset _ _)
                    (fun _ _ => by positivity) fun i _ _ => by
                      have hnn : 0 ≤ 2 * Real.exp 8 * (2 : ℝ) ^ (-(k i : ℤ)) := by positivity
                      linarith
              _ ≤ Real.exp (∑ i : Fin L, 2 * Real.exp 8 * (2 : ℝ) ^ (-(k i : ℤ))) := by
                  rw [Real.exp_sum]
                  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ =>
                    by linarith [Real.add_one_le_exp (2 * Real.exp 8 * (2 : ℝ) ^ (-(k i : ℤ)))]
              _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith [hsum_delta, hη_small])
              _ ≤ 2 := by
                  have hmul : Real.exp (1 / 2 : ℝ) * Real.exp (-1 / 2 : ℝ) = 1 := by
                    rw [← Real.exp_add]; norm_num
                  have hlow : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
                    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
                  nlinarith [Real.exp_pos (1 / 2 : ℝ)]
          calc Vj j₀ * ∏ i ∈ Finset.univ.erase j₀, Ep i
              ≤ Vj j₀ * ((∏ i ∈ Finset.univ.erase j₀, Vj i) * 2) :=
                mul_le_mul_of_nonneg_left
                  (herase.trans (mul_le_mul_of_nonneg_left hrest_le
                    (Finset.prod_nonneg fun i _ => (Real.exp_pos (-8)).le.trans (hVj_ge i))))
                  hVj_pos.le
            _ = (Vj j₀ * ∏ i ∈ Finset.univ.erase j₀, Vj i) * 2 := by ring
            _ = V * 2 := by rw [Finset.mul_prod_erase Finset.univ Vj (Finset.mem_univ j₀), hV_eq_prod]
        calc (Ep j₀ - Em j₀) * ∏ i ∈ Finset.univ.erase j₀, Ep i
            ≤ ((2 * Real.exp 8 * (2 : ℝ) ^ (-(k j₀ : ℤ))) * Vj j₀) * ∏ i ∈ Finset.univ.erase j₀, Ep i :=
              mul_le_mul_of_nonneg_right hdiff_le (Finset.prod_nonneg fun i _ => hEp_nn i)
          _ = (2 * Real.exp 8 * (2 : ℝ) ^ (-(k j₀ : ℤ))) * (Vj j₀ * ∏ i ∈ Finset.univ.erase j₀, Ep i) := by
              ring
          _ ≤ (2 * Real.exp 8 * (2 : ℝ) ^ (-(k j₀ : ℤ))) * (V * 2) :=
              mul_le_mul_of_nonneg_left hprod_le
                (mul_nonneg (by positivity) (zpow_nonneg (by norm_num) _))
      calc ∑ j₀ : Fin L, (Ep j₀ - Em j₀) * ∏ i ∈ Finset.univ.erase j₀, Ep i
          ≤ ∑ j₀ : Fin L, (2 * Real.exp 8 * (2 : ℝ) ^ (-(k j₀ : ℤ))) * (V * 2) :=
            Finset.sum_le_sum fun j₀ _ => hterm j₀
        _ = (∑ j₀ : Fin L, 2 * Real.exp 8 * (2 : ℝ) ^ (-(k j₀ : ℤ))) * (V * 2) := by rw [← Finset.sum_mul]
        _ ≤ (2 * Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ))) * (V * 2) :=
            mul_le_mul_of_nonneg_right hsum_delta (by linarith)
        _ = V * (4 * Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ))) := by ring
    have hrem_tot : (z : ℝ) ^ (8 * b + 16) + 2 * (L : ℝ) * (z : ℝ) ^ (8 * b + 16) ≤ rem := by
      dsimp only [rem]
      have hL_r : (L : ℝ) ≤ (z : ℝ) := by exact_mod_cast hL_le_z
      have hnn : 0 ≤ (z : ℝ) ^ (8 * b + 16) := by positivity
      -- Wait: rem = (z + 1) * z^(8b+16) vs (2*L + 1) * z^(8b+16): note 2*L ≤ z for z ≥ 4!
      -- Even simpler: prove 2 * L ≤ z directly!
      have h2L_le_z : 2 * L ≤ z := by
        rcases eq_or_ne L 0 with h0 | hne
        · omega
        · have hgt : (W : ℝ) < (z : ℝ) ^ ((1 / 2 : ℝ) ^ (L - 1)) := hL_min (L - 1) (by omega)
          have hlog : Real.log (W : ℝ) < ((1 / 2 : ℝ) ^ (L - 1)) * Real.log (z : ℝ) := by
            rw [← Real.log_rpow (by positivity)]
            exact Real.log_lt_log (by positivity) hgt
          have heq : (1 / 2 : ℝ) ^ (L - 1) = 1 / (2 : ℝ) ^ (L - 1) := one_div_pow 2 (L - 1)
          rw [heq] at hlog
          have hpow_le : (2 : ℝ) ^ (L - 1) * 40 ≤ Real.log (z : ℝ) := by
            rw [one_div_mul_eq_div] at hlog
            have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (L - 1))).mp hlog
            have h2 := mul_le_mul_of_nonneg_right hW_log (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (L - 1))
            linarith only [h1, h2]
          have hlogz_le : Real.log (z : ℝ) ≤ (z : ℝ) := by
            linarith only [Real.log_le_sub_one_of_pos hz_pos]
          have h2L_nat : 2 * L ≤ 2 ^ (L - 1) * 40 := by
            have h1 : L ≤ 2 ^ (L - 1) + 1 := by
              have := Nat.lt_two_pow_self (n := L - 1); omega
            have h2 : 1 ≤ 2 ^ (L - 1) := Nat.one_le_two_pow
            omega
          have hreal_le : ((2 * L : ℕ) : ℝ) ≤ (z : ℝ) := by
            have h1 : ((2 * L : ℕ) : ℝ) ≤ (2 : ℝ) ^ (L - 1) * 40 := by exact_mod_cast h2L_nat
            linarith only [h1, hpow_le, hlogz_le]
          exact_mod_cast hreal_le
      have h2L_r : 2 * (L : ℝ) ≤ (z : ℝ) := by exact_mod_cast h2L_le_z
      have hmul := mul_le_mul_of_nonneg_right h2L_r hnn
      linarith only [hmul]
    have hsum_swap_tot : ∑ j₀ : Fin L, ∑ m ∈ A,
          ((∏ j : Fin L, ∑ d ∈ Dp j, if (∏ p ∈ d, p) ∣ f m then (-1 : ℝ) ^ d.card else 0) -
           (∏ j : Fin L, ∑ d ∈ Dswap j₀ j, if (∏ p ∈ d, p) ∣ f m then (-1 : ℝ) ^ d.card else 0)) ≤
        (A.card : ℝ) * (V * (4 * Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ)))) +
          2 * (L : ℝ) * (z : ℝ) ^ (8 * b + 16) := by
      have hs1 : ∑ j₀ : Fin L, ∑ m ∈ A,
            ((∏ j : Fin L, ∑ d ∈ Dp j, if (∏ p ∈ d, p) ∣ f m then (-1 : ℝ) ^ d.card else 0) -
             (∏ j : Fin L, ∑ d ∈ Dswap j₀ j, if (∏ p ∈ d, p) ∣ f m then (-1 : ℝ) ^ d.card else 0)) ≤
          ∑ j₀ : Fin L,
            ((A.card : ℝ) * ((Ep j₀ - Em j₀) * ∏ i ∈ Finset.univ.erase j₀, Ep i) +
              2 * (z : ℝ) ^ (8 * b + 16)) := Finset.sum_le_sum fun j₀ _ => hswap_up j₀
      have hs2 : ∑ j₀ : Fin L,
            ((A.card : ℝ) * ((Ep j₀ - Em j₀) * ∏ i ∈ Finset.univ.erase j₀, Ep i) +
              2 * (z : ℝ) ^ (8 * b + 16)) =
          (A.card : ℝ) * (∑ j₀ : Fin L, (Ep j₀ - Em j₀) * ∏ i ∈ Finset.univ.erase j₀, Ep i) +
            2 * (L : ℝ) * (z : ℝ) ^ (8 * b + 16) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; ring
      have hs3 := mul_le_mul_of_nonneg_left hsum_swap_main (Nat.cast_nonneg A.card)
      linarith only [hs1, hs2, hs3]
    have hfinal_err : (A.card : ℝ) * V * (1 - err) ≤
        (A.card : ℝ) * (∏ j : Fin L, Ep j) -
          (A.card : ℝ) * (V * (4 * Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ)))) := by
      have h1 : (A.card : ℝ) * (V * (1 - 2 * Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ)))) ≤
          (A.card : ℝ) * ∏ j : Fin L, Ep j :=
        mul_le_mul_of_nonneg_left hprod_Ep_lower (Nat.cast_nonneg _)
      dsimp only [err]
      have hnn : 0 ≤ (A.card : ℝ) * V * (Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ))) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg A.card) hV_nn)
          (mul_nonneg (Real.exp_pos 8).le (zpow_nonneg (by norm_num) _))
      linarith only [h1, hnn]
    have hlo_Ep : (A.card : ℝ) * (∏ j : Fin L, Ep j) - (z : ℝ) ^ (8 * b + 16) ≤
        ∑ m ∈ A, ∏ j : Fin L, ∑ d ∈ Dp j, if (∏ p ∈ d, p) ∣ f m then (-1 : ℝ) ^ d.card else 0 := by
      have hm_eq : (∏ j : Fin L, ∑ d ∈ Dp j, (-1 : ℝ) ^ d.card * ∏ p ∈ d, g p) = ∏ j : Fin L, Ep j := rfl
      rw [hm_eq] at hmain_lo
      exact sub_le_iff_le_add.mpr (by linarith only [hmain_lo])
    have hAB := (sub_le_sub hlo_Ep hsum_swap_tot).trans hsum_lo
    exact le_trans (by
      have := sub_le_sub hfinal_err hrem_tot
      linarith only [this]) hAB
  exact ⟨hupper, hlower⟩

end JSP000704
