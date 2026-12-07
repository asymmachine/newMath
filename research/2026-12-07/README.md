# Mathematics formalization — 2026-12-07

Owner and public contributor: **Woomou**. The work was assisted by language
models and independently checked with Lean where explicitly marked verified.
Existing owner research and upstream dependencies retain their attribution.

## Collections

| Directory | Scope |
|---|---|
| [control-rg](control-rg/README.md) | Distributed/neural control, robust RG and partial OEIS work |
| [discrete-adc](discrete-adc/README.md) | Finite dynamics, quantization, SAR/DAC, finite phase certificates and partial arithmetic work |
| [statphys-neural](statphys-neural/README.md) | Finite Ising models, softmax, loss and Gaussian attention |

Each collection separates verified source from unfinished drafts. Its manifest
and validation script identify the precise sources and dependencies. Dependency
fixtures, combined imports and duplicate snapshots are not additional results.

## Reproduce

These collections use **Lean 4.33.1** and Mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474`, independently of the root project.
Obtain a checkout of that Mathlib commit, install its dependencies and cache,
then run from this directory:

```sh
python3 control-rg/verify.py --mathlib /path/to/mathlib4
python3 discrete-adc/verify.py --mathlib /path/to/mathlib4
python3 statphys-neural/verify.py --mathlib /path/to/mathlib4
```

No model API, credential or paid inference is required. Compilation outputs
are temporary; the repository sources and original iCloud archive are not mutated.
The dedicated research CI repeats these checks; the original project CI remains
separate. Passing one is not evidence that the other toolchain accepts all sources.

## Claims and limits

The completed work includes precise model theorems and finite certificates.
It does not prove P≠NP, a general Feigenbaum universality theorem, infinite-volume
phase transitions, the unresolved OEIS/Erdos targets, unrestricted attention
stability or correctness of physical ADC/DAC hardware.

Unfinished conjectures, generated candidates and failure logs are retained for
future work, excluded from successful build targets. Historical review comments
and Gists provide provenance; their presence does not imply upstream acceptance.
Formal pull requests and their current status are recorded separately in
`UPSTREAM.md`.
