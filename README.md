# JSP-000704 — Formal Proof of Erdős Problem #851

A complete, clean-room, zero-`sorry` Lean 4 formalization of **Erdős Problem #851** (`JSP-000704`):

> For every $\varepsilon \in (0, 1)$, there exists $r \in \mathbb{N}$ such that the lower natural density of integers of the form $2^k + n$ ($k, n \in \mathbb{N}$, where $n$ has at most $r$ distinct prime factors) is at least $1 - \varepsilon$.

The problem was resolved affirmatively in 2026 by D. Price and GPT-5.2 Pro ([Pr26]). This formalization proves the result unconditionally using **pure Mathlib4** (`leanprover/lean4:v4.36.0`, `mathlib@fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, zero vendored third-party proof libraries).

## Main Theorems

In [`JSP000704/Main.lean`](JSP000704/Main.lean) (re-exported by [`JSP000704.lean`](JSP000704.lean)), matching `FormalConjectures/ErdosProblems/851.lean` and `FormalConjecturesForMathlib/Data/Set/Density.lean`:

```lean
namespace Erdos851

def TwoPowAddSet (r : ℕ) := {(2 ^ k + n) | (k : ℕ) (n : ℕ) (_ : n.primeFactors.card ≤ r)}

def twoPowAddPrimeSet : Set ℕ := {(2 ^ k + p) | (k : ℕ) (p : ℕ) (_ : p.Prime)}

end Erdos851

theorem Erdos851.erdos_851 (ε : ℝ) (hε : ε ∈ Set.Ioo 0 1) :
    ∃ r, 1 - ε ≤ (Erdos851.TwoPowAddSet r).lowerDensity
```

In [`verification/SemanticBridge.lean`](verification/SemanticBridge.lean) and [`Solution.lean`](Solution.lean) (matching [`Challenge.lean`](Challenge.lean) verbatim):

```lean
theorem ambient_erdos_851_pure_mathlib (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ r : ℕ, 1 - ε ≤
      Filter.atTop.liminf (fun b : ℕ =>
        ((({m : ℕ | ∃ k n : ℕ, n.primeFactors.card ≤ r ∧ 2 ^ k + n = m} ∩ Set.Iio b).ncard : ℕ) : ℝ) /
          (b : ℝ))
```

## Proof Architecture

| Module | Role |
|---|---|
| `JSP000704/Mertens.lean` | Elementary factorial bounds, Mertens' first and second estimates, prime-product lower bounds, and `n / φ(n) ≤ exp 65 * (log (log n + 3) + 1)`. |
| `JSP000704/Romanoff.lean` | Multiplicative-order divisibility `p ∣ 2^h - 1 ↔ orderOf (2 : ZMod p) ∣ h`, Romanoff block sum bounds, and uniform Romanoff tail cutoff (`exists_romanoff_tail_cutoff`). |
| `JSP000704/BrunSieve.lean` | Unified block Brun sieve (`brun_sieve_bounds`) with explicit tail-error and remainder bounds applicable to both 1D and 2D residue-exclusion sieves. |
| `JSP000704/Main.lean` | CRT residue counting, 1D/2D sifted bounds, Cauchy–Schwarz second moment on dyadic intervals `(N/2, N]`, and strong induction to lower natural density (`Erdos851.erdos_851`). |
| `verification/SemanticBridge.lean` | Pure-Mathlib unfolded statement `JSP000704Audit.ambient_erdos_851_pure_mathlib` plus `#guard_msgs in #print axioms` checks. |
| `Challenge.lean` / `Solution.lean` | Palomar comparator pair (`comparator.json`) targeting `JSP000704Palomar.ambient_erdos_851_pure_mathlib`. |

*(Minor doc-comment note: line 34 of frozen Commit A `JSP000704/Main.lean` mentions `η = ε / 16` in prose while the formal proof uses `η = ε / 32`.)*

## Build & Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Dependencies**: pure 9-package `mathlib4` pinned to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Immutable Proof Commit A**: `7188ccb12a6b1f9f198019d4f1a6f309c6a8309f` (PR #1 server-signed merge `b914f2d635f94d96114d27d680cf9f5cbd765f51`, born-immutable release [`v1.0.0-proof`](https://github.com/haoruilee/jsp-000704-lean/releases/tag/v1.0.0-proof))
- **Reports**: [`verification/lean-verify-report.md`](verification/lean-verify-report.md) and [`verification/multi-kernel-report.md`](verification/multi-kernel-report.md)

```bash
lake build JSP000704 verification.SemanticBridge Challenge Solution
lake env lean --trust=0 -DwarningAsError=true JSP000704.lean verification/SemanticBridge.lean Solution.lean
```

All three target/bridge declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, and passed `leanchecker` (6/6 leaf modules), `audit.py` (`standard_axioms_only`), `con-ron --verified --jobs=8` (`30,380` declarations, `7.15s`), and `nanoda_bin 0.4.17` (`31,949` declarations, `8.96s`).

## Attribution

- **Mathematical proof**: D. Price and GPT-5.2 Pro (2026), *Erdős problem 851*; background multiplicative-order bound by N. P. Romanoff, Math. Ann. 109 (1934), 668–678.
- **Lean 4 formalization**: `@haoruilee` (clean-room pure-Mathlib formalization).
- **License**: Apache-2.0 (see [`LICENSE`](LICENSE) and [`THIRD_PARTY.md`](THIRD_PARTY.md)).
