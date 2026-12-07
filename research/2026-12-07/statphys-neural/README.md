# Statistical physics and neural formalization archive

Place under `research/2026-12-07/statphys-neural/`. Keep the repository root Lean 4.37 pin unchanged. These proofs target a separate Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 checkout.

Run `python3 verify.py --mathlib /path/to/independent/mathlib4 --lake /path/to/lake`. All local dependencies are under verified/, output/logs go to a new temporary directory. No credentials, model requests, or source mutations. verified/ includes an unchanged user RGUniversality dependency snapshot, not a newly authored theorem. SoftmaxAndLossVerified is a combined file and duplicates some archive lemmas; compile modules individually.

manifest.json classifies every archived source conservatively by exact recorded hash. archive/ contains older individual modules, unfinished mathematical drafts and failure logs; do not import all files or call model prose a proof. archive/CLOSEOUT.md contains public URLs and limitations. Full TauCeti integration remains separate work.
