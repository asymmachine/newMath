# Exact dependencies and attribution

| Dependency | Version / identity | Treatment |
|---|---|---|
| Lean | leanprover/lean4:v4.33.1 | Required via elan/lake; leaf toolchain only, root newMath pin unchanged |
| Mathlib contributors | commit0df444a360eaa60ab8c11dca51a86af692955474 | Not vendored; provide pinned checkout/cache with --mathlib. Apache2.0 LICENSE copied verbatim to licenses/mathlib-LICENSE |
| Woomou existing PeriodDoubling | original source SHA25649b49a7c9ca5d16db82345ddb506e856a743f547ce499132f365ce7a90571850 | prior/Mathmatica/PeriodDoubling.lean is compatibility dependency, NOT a new contribution; original author/header retained |
| Python | 3.9+ standard library | No third-party Python packages or API credentials needed |

The baseline repository LICENSE is retained verbatim at prior/LICENSE. Its GPLv3 text and its source header referring to Apache2.0 disagree in the existing user repository; this export records that fact without relicensing either. Parent maintainer must resolve attribution/license metadata before treating it as a new upstream library contribution.

## Bootstrap outside the newMath root

```sh
git clone https://github.com/leanprover-community/mathlib4.git /path/to/pinned/mathlib
git -C /path/to/pinned/mathlib checkout 0df444a360eaa60ab8c11dca51a86af692955474
cd /path/to/pinned/mathlib
lake exe cache get
python3 /path/to/discrete-adc/verify.py --mathlib /path/to/pinned/mathlib
```

Local imports are bundled and resolved from inventory.json. Every module lists direct Mathlib imports there. Verified standalone Erdos components intentionally expose overlapping declarations; they are independently compiled, not jointly imported. No credentials, private env files, paid-model runners, task leases or olean caches are part of the export.

## Data regeneration

```sh
python3 support/generate_phase91.py support/cells91.json > /tmp/WoomouPhase91.lean
cmp verified/WoomouPhase91.lean /tmp/WoomouPhase91.lean
```

The verifier performs this exact-byte regeneration check without writing into the source tree.
