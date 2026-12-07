# control-rg research export — 2026-12-07

Independent Lean4.33.1 / Mathlib0df444a bundle for research/2026-12-07/control-rg in newMath. The root project4.37 pin is NOT changed. No credentials, private CA, paid-request scripts, model dispatchers, .olean files or caches are included.

## Layout and claims

- verified/control/:12 checked distributed/neural-control modules: mixing, residual/small-gain, delay, switched matrices, weighted Schur/Lyapunov, asynchronous updates and invariant balls.
- verified/rg/:4 direct extensions of the actual prior owner RG interface: bounded defects, vanishing defects/continuous observables, moving equilibria and geometric/resonant defect rates.
- verified/oeis/: elementary arithmetic/series/curve results, finite certificates and supporting standalone reproductions. OEIS full conjecture is NOT solved. Its prime trace is unfinished; prior R1/H2 are explicitly credited. Many standalone files repeat declarations: compile individually, do NOT import or concatenate them all.
- fixtures/prior/: verbatim owner/upstream dependencies/references, NOT new contributions. Original OEIS fixture main intentionally contains sorry; only target types are used by the checked conditional reduction. Its main theorem is not a verified artifact.
- unfinished/: uncompiled candidates, errors, goals and superseded work, separate from the passing manifest.
- verified/manifest.json: historically passed artifacts and audit targets; portable replay emits a report whose passed list contains only actual successful compilations/allowed axiom audits.
- evidence/: historical reports (local source-path prefix normalized). These document prior runs; the portable replay is authoritative for this checkout.

No physical Feigenbaum contraction, actual hardware/ADC-DAC implementation, measured neural performance or PvsNP theorem is claimed. Existing contraction/stable-manifold assumptions remain required. See NOTICE.md for original authors/licences; no blanket reattribution.

## Portable validation

Install Lean4.33.1 and fetch a FULL cache in a separate Mathlib checkout at commit0df444a360eaa60ab8c11dca51a86af692955474. Then run:

```sh
python3 verify.py --mathlib /path/to/pinned/mathlib --report /tmp/control-rg-report.json --keep-temp
# Or set MATHLIB_DIR and optionally LEAN_BIN; no host paths are hardcoded.
python3 verify.py --check-hashes-only
# A quick subset, with prerequisite modules staged automatically:
python3 verify.py --mathlib /path/to/pinned/mathlib --only RobustRGUniversality --only VanishingNoiseRG
```

The script invokes Lean directly (not lake setup), checks compiler/Mathlib pins, sets an isolated import path, and writes all compilation objects/logs to a fresh OS temporary directory. It NEVER modifies the supplied Mathlib checkout or the root newMath project. Without --keep-temp temporary outputs are removed. --report is optional; choose a temporary/CI artifact path. It performs no network/model calls and does not install dependencies.

## Direct newMath extension integration (separate future port/review)

Use dependencies.json. Keep the existing Mathmatica.RGUniversality module (PRIOR). Copy BoundedFeedbackError to Mathmatica/BoundedFeedbackError.lean, then the four verified/rg files to matching Mathmatica paths in order: RobustRGUniversality, VanishingNoiseRG, MovingEquilibriumRG, GeometricNoiseRG. Add imports only after separately testing the root4.37 environment. This export verifies4.33.1, not an unperformed whole-project4.37 replay. No root file was edited.

Public checked snapshots: https://gist.github.com/Woomou/f86a5c659d204f8871a9c5d222118d0e and https://gist.github.com/Woomou/d52f851da28486684923bca6debc4673 . This repository export is the unified source package; unfinished notes are not published as proved results.
