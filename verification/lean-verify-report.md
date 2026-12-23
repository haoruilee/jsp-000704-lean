# Pre-Submission `lean-verify` Report — JSP-000704 (Erdős Problem #851)

## Verdict

**Verification passed.**

At immutable proof commit **`7188ccb12a6b1f9f198019d4f1a6f309c6a8309f`** (`https://github.com/haoruilee/jsp-000704-lean`, PR #1 server-signed merge `b914f2d635f94d96114d27d680cf9f5cbd765f51`, born-immutable release tag `v1.0.0-proof`), the pure-Mathlib Lean 4 (`v4.36.0`) formalization completely and unconditionally proves **Erdős Problem #851** (`JSP-000704`, resolved affirmatively in 2026 by D. Price & GPT-5.2 Pro):

1. **Exact `FormalConjectures` main theorem (`FormalConjectures/ErdosProblems/851.lean`)**:
   - `Erdos851.erdos_851 (ε : ℝ) (hε : ε ∈ Set.Ioo 0 1) : ∃ r, 1 - ε ≤ (Erdos851.TwoPowAddSet r).lowerDensity`
2. **Pure-Mathlib Semantic Bridge (`verification/SemanticBridge.lean`)**:
   - `JSP000704Audit.ambient_erdos_851_pure_mathlib`: unfolds `Erdos851.TwoPowAddSet` and `Set.lowerDensity` directly to pure Mathlib definitions (zero `JSP000704`, `Erdos851`, or `FormalConjectures` identifiers in its signature).
3. **Palomar Verification Target (`Challenge.lean` / `Solution.lean`)**:
   - `JSP000704Palomar.ambient_erdos_851_pure_mathlib`: matches `Challenge.lean` verbatim (44 lines / 1,649 bytes) with zero `sorry` in `Solution.lean`, delegating directly to `JSP000704Audit.ambient_erdos_851_pure_mathlib`.

All targets build cleanly (`lake build JSP000704 verification.SemanticBridge Challenge Solution`, 5,968 jobs; zero errors, zero warnings outside the intended `Challenge.lean:37:8: declaration uses sorry`), pass `lake env lean --trust=0 -DwarningAsError=true` across all 7 non-Challenge `.lean` files, pass independent `leanchecker` replay across all 6 non-Challenge leaf modules (`JSP000704.Mertens`, `JSP000704.Romanoff`, `JSP000704.BrunSieve`, `JSP000704.Main`, `verification.SemanticBridge`, `Solution`, exit code 0), pass the official `skills/lean-verify/scripts/audit.py` target-scoped audit (`exit_code = 0`, `mechanical_status = "standard_axioms_only"`, `inputs_stable = true` across all 3 declarations), and depend strictly on `[propext, Classical.choice, Quot.sound]`.

*(Note: commits on `main` after `b914f2d635f94d96114d27d680cf9f5cbd765f51` add only documentation, verification reports, CI workflow, and `formalization.yaml` enum alignment; every proof, library, bridge, `Challenge.lean`, `Solution.lean`, `comparator.json`, toolchain, and manifest file remains bit-for-bit identical to immutable Proof Commit A `7188ccb12a6b1f9f198019d4f1a6f309c6a8309f`.)*

## Explicit Conclusions

1. **Does the proof address the specified original problem?** **Yes.**
   - Catalog entry `JSP-000704` (`problems/catalog-0701-0800.md`) records Erdős Problem #851 (*"Can a density-one set of integers be represented as a power of two plus a number with few prime factors?"*, proposed no later than 1985, solved affirmatively in 2026 by Liam Price using GPT-5.2 Pro).
   - `JSP000704/Main.lean` reproduces `Set.partialDensity`, `Set.lowerDensity`, `Erdos851.TwoPowAddSet`, `Erdos851.twoPowAddPrimeSet`, and `Erdos851.erdos_851` verbatim from `FormalConjectures/ErdosProblems/851.lean` and `FormalConjecturesForMathlib/Data/Set/Density.lean`.
   - `verification/SemanticBridge.lean` (`#guard_msgs in #print axioms`, frozen in Commit A) machine-checks the pure-Mathlib unfolded theorem with zero custom identifiers in its type.
2. **Did the specified commit actually pass verification?** **Yes.**
   - Checked exact proof commit: `7188ccb12a6b1f9f198019d4f1a6f309c6a8309f` (`2026-12-23T06:43:34+00:00`).
   - `lake build JSP000704 verification.SemanticBridge Challenge Solution` (5,968 jobs) succeeded with 0 errors and only the intended `Challenge.lean` `sorry` warning (no `manifest out of date` warnings).
   - `lake env lean --trust=0 -DwarningAsError=true` exited with code 0 on all 7 non-Challenge `.lean` files.
   - `leanchecker` exited with code 0 on all 6 non-Challenge leaf modules (`Mertens`, `Romanoff`, `BrunSieve`, `Main`, `verification.SemanticBridge`, `Solution`; `JSP000704.lean` itself declares no constants and only re-exports `JSP000704.Main`).
   - `skills/lean-verify/scripts/audit.py` (`script_sha256: 5db45dddcb4d588bc27e7c7161fbca5cedaa3e73e1c40843d21f5a214323cd07`, `manifest_sha256: d18bd1129abaed31242b48485f9f42d30d6f6c02c4b70e3e27eb14d950800842`) passed (`exit_code = 0`, `mechanical_status = "standard_axioms_only"`, `inputs_stable = true`) for all 3 declarations.
   - Independent 3-kernel replay (`con-ron --verified --jobs=8` and `nanoda_bin 0.4.17`) also passed; see [`multi-kernel-report.md`](multi-kernel-report.md).
3. **Does it fully prove the target theorem?** **Yes.**
   - Zero `sorry`, zero `admit`, zero custom `axiom` declarations, and zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` dependencies exist anywhere outside `Challenge.lean`.
4. **Does it meet the Lean completeness requirements for this verification?** **Meets.**

## Verification Levels Completed & Provenance

- **Static & statement review**: Completed against `JSP-000704` (`problems/catalog-0701-0800.md`), `[Pr26]`, `[Ro34]`, `FormalConjectures/ErdosProblems/851.lean`, and `FormalConjecturesForMathlib/Data/Set/Density.lean`.
- **Actual Lean execution & transitive axiom audit**: Completed with `leanprover/lean4:v4.36.0`, `lake build`, `#guard_msgs in #print axioms` inside `verification/SemanticBridge.lean`, and `skills/lean-verify/scripts/audit.py`.
- **Trust-zero check & external kernel replay**: `lake env lean --trust=0 -DwarningAsError=true` passed (exit code 0) on all 7 non-Challenge `.lean` files, `leanchecker` passed on all 6 leaf modules, and both `con-ron` and `nanoda_bin` accepted the exported environment.
- **Cache provenance**: Pure 9-package `mathlib4` dependency (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, zero vendored third-party proof libraries) used standard upstream Mathlib `.olean` artifacts; all `JSP000704.*`, `verification.*`, `Challenge`, and `Solution` modules were compiled locally from clean source.

## Target & File Hashes (Commit `7188ccb12a6b1f9f198019d4f1a6f309c6a8309f`)

- `lean-toolchain` (`leanprover/lean4:v4.36.0`): `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a`
- `lakefile.toml`: `d4e34300599709a782a246e1fea43f43a641db591bb504e9b6ca5c2937b4a111`
- `lake-manifest.json`: `10e67abf03b874e2f3f149a0cca3fad848edd86b96d228c3235d09c9152762b1`
- `JSP000704.lean`: `456b720c4088bbe5616ff5b8e3dbb2e55b980723ce3eee39136413a6e6052517`
- `JSP000704/Mertens.lean`: `66e5873106072afd2018a93a64e362d06afabcba169233d86cf056d34cd312d9`
- `JSP000704/Romanoff.lean`: `2f701ca963a9f179f63dcb4afe0078d8bcddd71f6666e227f2ae22645ededd22`
- `JSP000704/BrunSieve.lean`: `ab03ea32e9a761eb66d89bbe7ff6135d1a99655c8bffada3057e1215ab5243b6`
- `JSP000704/Main.lean`: `c30e97ffd39dc1bb6bddb8e01cc038d4e7547d018c2de6e92b2fdebec285633c`
- `verification/SemanticBridge.lean`: `9c1f3b2c49df9ba5924cccd0a032b97b1e99acbd42ea4ae3a5e53d023c38e8cd`
- `Challenge.lean`: `f8152d2e4c293e7ce2588cfacbcab1ae1b2e056482c090d91291ac28b35ac873`
- `Solution.lean`: `d14d36ce436e714fa8e94863a8f0eba95726053eda2eec57415fd38733fdbf79`
- `comparator.json`: `07279a595be0b0753dc9ef617be8df46390f3e17267e56a0cac64da687cd3a47`

| Target Declaration | Role | Status | Transitive Axioms |
| --- | --- | --- | --- |
| `Erdos851.erdos_851` | `theorem` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000704Audit.ambient_erdos_851_pure_mathlib` | `bridge` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000704Palomar.ambient_erdos_851_pure_mathlib` | `bridge` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
