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

public import JSP000704

/-!
# Independent Pure-Mathlib Semantic Bridge for JSP-000704 (Erdős Problem #851)

Translates `Erdos851.erdos_851` into a completely unfolded pure-`Mathlib` statement whose
signature references zero `JSP000704`, `Erdos851`, or `FormalConjectures` definitions.
-/

@[expose] public section

namespace JSP000704Audit

/-- Pure-`Mathlib` unfolded statement of Erdős Problem #851 (JSP-000704):
for every `ε ∈ (0, 1)`, there exists `r : ℕ` such that the lower natural density of integers of
the form `2^k + n` (`k, n : ℕ`, `n.primeFactors.card ≤ r`) is at least `1 - ε`. -/
theorem ambient_erdos_851_pure_mathlib (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ r : ℕ, 1 - ε ≤
      Filter.atTop.liminf (fun b : ℕ =>
        ((({m : ℕ | ∃ k n : ℕ, n.primeFactors.card ≤ r ∧ 2 ^ k + n = m} ∩ Set.Iio b).ncard : ℕ) : ℝ) /
          (b : ℝ)) := by
  obtain ⟨r, hr⟩ := Erdos851.erdos_851 ε hε
  refine ⟨r, hr.trans_eq ?_⟩
  change Filter.atTop.liminf (fun b : ℕ =>
      (((Erdos851.TwoPowAddSet r ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) /
        ((Set.univ ∩ Set.Iio b).ncard : ℝ)) = _
  congr 1; funext b
  have hset : Erdos851.TwoPowAddSet r =
      {m : ℕ | ∃ k n : ℕ, n.primeFactors.card ≤ r ∧ 2 ^ k + n = m} := by
    ext m
    simp only [Erdos851.TwoPowAddSet, Set.mem_ofPred_eq, exists_prop]
  have hden : (Set.univ ∩ Set.Iio b).ncard = b := by
    rw [Set.univ_inter, show Set.Iio b = ((Finset.range b : Finset ℕ) : Set ℕ) by ext x; simp,
      Set.ncard_coe_finset, Finset.card_range]
  rw [Set.inter_univ, hset, hden]

/-- info: 'Erdos851.erdos_851' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos851.erdos_851

/-- info: 'JSP000704Audit.ambient_erdos_851_pure_mathlib' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ambient_erdos_851_pure_mathlib

end JSP000704Audit
