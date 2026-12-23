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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Set.Card
public import Mathlib.Order.LiminfLimsup
public import verification.SemanticBridge

/-!
# Palomar Solution Module for JSP-000704 (Erdős Problem #851)

Proves `JSP000704Palomar.ambient_erdos_851_pure_mathlib` cleanly with zero `sorry` by delegating
directly to `JSP000704Audit.ambient_erdos_851_pure_mathlib`.
-/

@[expose] public section

namespace JSP000704Palomar

/-- Pure-`Mathlib` unfolded statement of Erdős Problem #851 (JSP-000704):
for every `ε ∈ (0, 1)`, there exists `r : ℕ` such that the lower natural density of integers of
the form `2^k + n` (`k, n : ℕ`, `n.primeFactors.card ≤ r`) is at least `1 - ε`. -/
theorem ambient_erdos_851_pure_mathlib (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ r : ℕ, 1 - ε ≤
      Filter.atTop.liminf (fun b : ℕ =>
        ((({m : ℕ | ∃ k n : ℕ, n.primeFactors.card ≤ r ∧ 2 ^ k + n = m} ∩ Set.Iio b).ncard : ℕ) : ℝ) /
          (b : ℝ)) :=
  JSP000704Audit.ambient_erdos_851_pure_mathlib ε hε

end JSP000704Palomar
