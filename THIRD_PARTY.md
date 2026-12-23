# Third-Party Notices and Attribution

This repository contains an original, clean-room Lean 4 formalization of **JSP-000704** (Erdős Problem #851).

## Mathematical Sources

1. **[Pr26]** D. Price and GPT-5.2 Pro, *Erdős problem 851* (2026), https://www.overleaf.com/read/svgbjzpxxppv#4eea7e (affirmative resolution of Erdős Problem #851).
2. **[Ro34]** N. P. Romanoff, *Über einige Sätze der additiven Zahlentheorie*, Math. Ann. 109 (1934), 668–678 (Romanoff's multiplicative-order sum bound).
3. Elementary block Brun sieve + Romanoff second-moment proof strategy (public discussion at https://www.erdosproblems.com/851). Our Lean 4 proof is completely self-contained and clean-room: elementary Mertens first and second estimates (`JSP000704/Mertens.lean`), explicit Romanoff tail cutoff (`JSP000704/Romanoff.lean`), unified block Brun sieve (`JSP000704/BrunSieve.lean`), and CRT + Cauchy–Schwarz + induction (`JSP000704/Main.lean`).

## Upstream Lean Libraries

1. **`leanprover-community/mathlib4`** (pinned via Lake in `lakefile.toml` and `lake-manifest.json`)
   - URL: https://github.com/leanprover-community/mathlib4
   - Commit: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`leanprover/lean4:v4.36.0`)
   - License: Apache License 2.0

No other third-party Lean libraries are imported (`FormalPapers` and `TauCeti` are not used).

## Statement Alignment Reference

- **`google-deepmind/formal-conjectures`** (`FormalConjectures/ErdosProblems/851.lean`, `FormalConjecturesForMathlib/Data/Set/Density.lean`)
  - URL: https://github.com/google-deepmind/formal-conjectures
  - License: Apache License 2.0
  - Matched definitions and theorem signature:
    - `Set.partialDensity`, `Set.lowerDensity`
    - `Erdos851.TwoPowAddSet`, `Erdos851.twoPowAddPrimeSet`
    - `Erdos851.erdos_851 (ε : ℝ) (hε : ε ∈ Set.Ioo 0 1) : ∃ r, 1 - ε ≤ (TwoPowAddSet r).lowerDensity`
  - Independent pure-Mathlib unfolded target:
    - `JSP000704Audit.ambient_erdos_851_pure_mathlib` / `JSP000704Palomar.ambient_erdos_851_pure_mathlib`

## License

This repository's original Lean source code is licensed under the Apache License 2.0 (`LICENSE`).
