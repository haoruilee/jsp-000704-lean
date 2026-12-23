# Independent 3-Kernel Verification Report — JSP-000704 (Exact Commit `7188ccb12a6b`)

This report records independent multi-kernel verification of **exact, unmodified Proof Commit A** (`7188ccb12a6b1f9f198019d4f1a6f309c6a8309f`, born-immutable release `v1.0.0-proof`, Lean `v4.36.0`, `JSP-000704` / Erdős Problem #851).

- **Proof Commit A**: `7188ccb12a6b1f9f198019d4f1a6f309c6a8309f`
- **Exporter**: `lean4export` `3.1.0` built on `leanprover/lean4:v4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
- **Export format**: `3.1.0` NDJSON (`Solution`, transitively importing `verification.SemanticBridge` and `JSP000704`, **3/3** target and bridge declarations present)
- **Export artifact**: `188,254,116` bytes (`3,507,645` lines), deterministic SHA-256 `7c367825acf5fe1fc53640c4e4ee55f39237ab50f2cc9395c236a1e8440f56b0` (verified identical across repeated exports), exported in `6s`
- **All axioms in export**: `['Classical.choice', 'Quot.sound', 'propext']`
- **Kernel 1 (`Lean v4.36.0` + `leanchecker`)**: **PASS** — `lake env lean --trust=0 -DwarningAsError=true` exit `0` (`0` warnings) on all **7/7** non-Challenge `.lean` files; `leanchecker` exit `0` on all **6/6** leaf modules (`JSP000704.Mertens` `2.31s` / `2.88 GB`, `JSP000704.Romanoff` `2.12s` / `2.92 GB`, `JSP000704.BrunSieve` `2.39s` / `2.88 GB`, `JSP000704.Main` `2.45s` / `2.96 GB`, `verification.SemanticBridge` `1.95s` / `2.91 GB`, `Solution` `1.94s` / `2.91 GB`). Note: umbrella `JSP000704.lean` declares zero constants (only `public import JSP000704.Main`) and passes `--trust=0 -DwarningAsError=true`; invoking `leanchecker` on the prefix `JSP000704` triggers a parallel prefix-replay segfault (`exit 139`, `8.59 GB` RSS), so replay is run per leaf module.
- **Kernel 2 (`con-ron --verified --jobs=8`)**: **PASS** — exit `0`, **`7.15s`**, peak RSS **`820,976 KB` (~802 MiB)**, **`con-ron: accepted 30380 declarations (--verified)`**.
- **Kernel 3 (`nanoda_bin 0.4.17`)**: **PASS** — exit `0`, **`8.96s`**, peak RSS **`218,560 KB` (~213 MiB)**, **`Checked 31949 declarations with no typechecker errors`** (`nat_extension: true`, `string_extension: true`, `unpermitted_axiom_hard_error: true`, `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`).

## Verified Declarations (3/3 Present in Export)

1. `Erdos851.erdos_851`
2. `JSP000704Audit.ambient_erdos_851_pure_mathlib`
3. `JSP000704Palomar.ambient_erdos_851_pure_mathlib`

## Raw External Kernel Outputs

```text
con-ron: 1 inductive blocks modelled in-process: Lean.Syntax (30 generated records, checked by the fold as declarations and not counted as records of the file)
con-ron: accepted 30380 declarations (--verified)
con_ron_time=7.15s rss=820976KB
```

```text
Checked 31949 declarations with no typechecker errors, 1 pretty printer errors: [
    "Unable to print axioms",
]
nanoda_time=8.96s rss=218560KB
```
