# Woomou discrete dynamics / ADC research export

Intended repository location: `research/2026-12-07/discrete-adc/`. This is an independent Lean4.33.1 research package; do not change newMath root Lean4.37.0-rc1 pin. No paid model requests are needed or started.

## Scope

- Erdos827: 63-point component under supplied circumcircle labels; integer seven-point certificates. **Not the requested37 bound.** Standalone component files overlap declarations: compile separately, do not indiscriminately import all Erdos files together.
- Rumor: exact coalescence, prime reduction, concrete all-seed certificates and arithmetic/analytic components. **Not universal termination or a full Lean entropy theorem.**
- Ideal ADC/DAC: quantizer cells/errors, clipping, SAR, binary DAC monotonicity, sigma-delta, scalar errors and normal forms. No hardware certification.
- Quantized dynamics: eventual period dividing2 for negative contractive gain; rational N16 cycle window; complete91-cell rational transition-map certificate. This is not a continuum-chaos or attractor classification.
- User research extensions reuse existing PeriodDoubling definitions. The compatibility baseline is in `prior/`, explicitly not a new contribution. Original user tree was not edited.

`verified/` contains canonical checked source once; duplicated public bundles and the overlapping newly-generated logistic baseline are not counted again. `unfinished/` is excluded from validation and publication claims. `support/` holds reproducible exact data/generators. Authors remain Woomou; baseline author/license metadata is retained without relicensing.

## Portable verification

Requirements: Python3.9+, git, elan/lake, a checkout and matching Mathlib cache at **0df444a360eaa60ab8c11dca51a86af692955474**, Lean **4.33.1**.

```sh
python3 verify.py --mathlib /path/to/pinned/mathlib
```

The checker verifies the exact pin/toolchain, resolves bundled local dependencies, copies sources to a temporary package, and writes all olean/log/report outputs into a temporary directory. It does not write into the export or the Mathlib checkout. Its output manifest lists only modules that actually passed; prior work is marked `prior: true`. A nonzero exit means an expected module failed. `manifest.json` records the fresh successful parent-worktree run (45/45;44 contribution-source units plus1 explicitly marked prior dependency); machine-specific log paths are excluded. It is the captured successful run; `inventory.json` is the expected source/dependency catalog, not a success claim.

## Public provenance

- https://gist.github.com/Woomou/81dc35dd5e07dfeac7adcbf22558a5cf
- https://gist.github.com/Woomou/1a72657d989ca6a50879882346146a36
- https://gist.github.com/Woomou/c612eb9229dc8b44cd7332a74cacf77d
- https://gist.github.com/Woomou/bd015c49e6c836761e1e24b81372810a
- https://gist.github.com/Woomou/9ac3f755f2dc4f819a6561dbbd66c933

Public owner and source bytes/hashes were checked during publication. These are source publications, not claims that an external solution PR was accepted. See `PR-READINESS.md`.

Current archive/integration PR: https://github.com/asymmachine/newMath/pull/1 (parent-created). This is separate from any external theorem-solution PR. `SHA256SUMS` and `manifest.json` list only the45 modules that passed the fresh run, not unfinished candidates or support documents.
