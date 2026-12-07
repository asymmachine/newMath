# Upstream contributions and attribution

This collection is authored under the GitHub identity **Woomou**, with AI
assistance disclosed. Existing owner sources are prior work. Copies of upstream
definitions and dependencies do not become new Woomou contributions.

## Published review and proof material

Fifteen Woomou comments were verified to exist on TauCeti PRs. The principal
theme-related comments are:

- [Softmax derivative, sharp Lipschitz bound, rank and loss](https://github.com/TauCetiProject/TauCeti/pull/54047#issuecomment-7478711661)
- [Exact finite Ising decimation](https://github.com/TauCetiProject/TauCeti/pull/54519#issuecomment-7478488262)
- [Sharp Ising heat-bath influence](https://github.com/TauCetiProject/TauCeti/pull/54694#issuecomment-7478433048)

Comments and public Gists establish publication, not upstream code acceptance.
The original PR authors retain credit for their PRs. A queue bot announcing that
one of those PRs landed is not evidence that it incorporated our comment source.

## Unresolved targets

The OEIS A366417 prime-trace obligation and the original Erdos827 target remain
unresolved by this collection. Rumor universal termination remains unresolved.
Existing upstream reductions and multiplicativity proofs were checked for
duplication; they must not be resubmitted as new contributions. Finite
certificates and partial component theorems are documented under their actual
scope, not presented as complete solutions.

## Formal pull requests

- [newMath PR #1](https://github.com/asymmachine/newMath/pull/1): repository
  source organization, reproducible validation and separate unfinished archive.
- [TauCeti PR #55337](https://github.com/TauCetiProject/TauCeti/pull/55337):
  Woomou's complete roadmap §2.4 Gaussian softmax moment bound, actual attainment
  and dimension-zero case. It reuses upstream `softWeight`/`expPartition` rather
  than creating a duplicate softmax API. Submitted head:
  `bbef8fb848704db604f26f5ad3b28188715ca3d9`.

The TauCeti change passed the current project's `--iofail` build, local axiom
checks for 36 compiled declarations (zero violations), and official `lake lint`
with Bash 5. Full `lake test` was attempted but its repository-wide module scan
could not run without the remaining upstream build cache; this limitation is
disclosed in the PR. Upstream CI/review determines acceptance. This document
does not claim the change has been merged.
