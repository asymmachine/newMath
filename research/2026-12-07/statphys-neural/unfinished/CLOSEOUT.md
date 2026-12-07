# Tau Ceti research closeout — 2026-12-07

## Stop state

No further model requests, proof tasks, retries or public edits will be initiated. The final accepted request completed: `eighteenth-followup-usage.json`, HTTP 200, gpt-6.1-sol/high, 35,643 tokens (9,023 input + 26,620 output). Its result `neural-scalar-l2-attention-global-stability.md` is research output, not Lean validated. Own in-flight model requests: **0**. Prior executor sessions have exited. No original Mathmatica source was edited by this stream.

## Public contributions attributed to Woomou

These are comments, not merged PRs or formal Approve reviews. Thirteen contain checked standalone Lean source; PR55014 and PR55006 are mathematical audits. Full TauCeti project integration/build was not performed. Latest comment payloads and exact reviewed heads are retained in `public*.json`, `public*.md`, and source metadata.

- https://github.com/TauCetiProject/TauCeti/pull/55023#issuecomment-7476627032
- https://github.com/TauCetiProject/TauCeti/pull/55014#issuecomment-7476727490
- https://github.com/TauCetiProject/TauCeti/pull/55024#issuecomment-7476728233
- https://github.com/TauCetiProject/TauCeti/pull/55006#issuecomment-7476810828
- https://github.com/TauCetiProject/TauCeti/pull/55012#issuecomment-7477729664
- https://github.com/TauCetiProject/TauCeti/pull/55007#issuecomment-7477774128
- https://github.com/TauCetiProject/TauCeti/pull/55036#issuecomment-7477869265
- https://github.com/TauCetiProject/TauCeti/pull/55032#issuecomment-7477869703
- https://github.com/TauCetiProject/TauCeti/pull/55034#issuecomment-7477969664
- https://github.com/TauCetiProject/TauCeti/pull/55035#issuecomment-7477978441
- https://github.com/TauCetiProject/TauCeti/pull/55029#issuecomment-7478180033
- https://github.com/TauCetiProject/TauCeti/pull/55026#issuecomment-7478183573
- https://github.com/TauCetiProject/TauCeti/pull/54694#issuecomment-7478433048
- https://github.com/TauCetiProject/TauCeti/pull/54519#issuecomment-7478488262
- https://github.com/TauCetiProject/TauCeti/pull/54047#issuecomment-7478711661

Principal checked public results: finite Gibbs reversibility/independence and exact two-state TV mixing; finite interpolation and evaluation-kernel cores; finite polydisc hull; Frobenius diagram reconstruction cores; exact Ising heat-bath tanh influence; Ising decimation/block composition; actual softmax derivative, sharp Euclidean 1/2 Lipschitz bound, Jacobian rank/kernel and finite cross-entropy minimizer characterization. Each comment describes integration limits. In particular no infinite-volume phase-transition, P≠NP, full self-attention global Lipschitz or hardware validation claim is made.

## Checked local additions ready for review

- `newmath-ready/Mathmatica/IsingDecimation.lean` and `IsingRGUniversality.lean`: concrete bounded Ising t↦t² flow integrated with the user's existing ContractingRGFlow/observable universality. Independent module receipt: `newmath-validation/receipt.json`; all three builds exit 0. These candidates have not been copied into the user's original archive by this stream.
- `GaussianAttentionMoment.lean`: sharp anchored Gaussian softmax moment bound, attainment for positive Euclidean dimension and dimension-zero boundary. Authoritative successful receipt: `lean-artifact-lib/gaussian-receipt.json` (both modules exit 0); log: `GaussianAttentionMoment.modular.compile.log`. Earlier plain `.compile.log` is a superseded failed import attempt. Principal printed axioms are propext, Classical.choice, Quot.sound. Checked but not publicly posted.
- `RGInhomogeneousErasure.lean`: final log contains only a linter warning, but original process exit receipt was unavailable after context recovery; preserve as **exit status unconfirmed**, not a newly certified result. Its integration block in research prose is not checked.
- Existing `checked-proof-manifest.json` describes the earlier checked source collection. Combined files and wrappers are not independent contributions. Hashes are evidence for exact source versions, not proof of full project acceptance.

## Unfinished work retained

Research prose, candidate Lean and compiler logs remain side by side. `ChainCovol.lean`, `TorsionDetection.lean`, `Witness55019.lean`, `RegularizationDiagonal.lean`, `PolynomialJets.lean`, `FaceUnionUpper.lean`, `RealAxisUniqueness.lean`, `TCSeriesLead.lean` were not certified: their first compiler runs were terminated to limit resource load. Do not label these passed.

Uncompiled followups include bounded-attention perturbation, weighted random-scan contraction, Ising partition-trace coarse graining, oscillation-TV softmax, positive-transfer projective contraction, RBM layer influence products, and final scalar L2 attention stability. Exact generated text is retained in corresponding `.md` files; model-written proof claims require independent checking. Source-backed candidate backlog is `dynamics-pool/statphys-neural-proof-pool.json`; root's pool is `/Users/sijie/.codex/artifacts/dynamics-research-20261207/task-pool.json`. Candidates are not assertions of scientific novelty or unsolved status.

## Reproduction

Lean 4.33.1; Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Shared checkout: `/Users/sijie/.codex/artifacts/lean-crt-formalization/mathlib4`.

```sh
cd /Users/sijie/.codex/artifacts/lean-crt-formalization/mathlib4
/Users/sijie/.elan/bin/lake env lean /Users/sijie/.codex/artifacts/tau-ceti-20261207/SoftmaxAndLossVerified.lean
python3 /Users/sijie/.codex/artifacts/tau-ceti-20261207/validate_newmath_modules.py
python3 /Users/sijie/.codex/artifacts/tau-ceti-20261207/validate_gaussian_module.py
```

The latter scripts reproduce local module packaging/import paths and receipts; read them before rerunning. Shared checkout/config must remain unchanged. No rerun was initiated during closeout. Harmless linter warnings exist; do not claim zero warnings. No user-facing frontend or browser workflow was changed.

## Usage and archival evidence

Historical usage ledgers are preserved per batch; avoid double-counting summary JSON. Four completed gpt-6.1-sol/high calls total 108,430 tokens. Prior Astra calls and cutover evidence remain in earlier ledgers. Actual dollars must come from root's verified gateway SpendLogs; price estimates are not actual invoices. Secrets are not included in this archive. API scripts reference a private env path but the env file itself is outside this directory and must not be published.

Local handoff archive: `tau-ceti-closeout-20261207.zip` (source/text/JSON/log/scripts only; excludes symlinks, credentials, compiled cache objects). Root aggregate index: `/Users/sijie/.codex/artifacts/math-research-closeout-20261207/README.md`.

## Authorized publication of already checked sources

- https://gist.github.com/Woomou/66e95d316ff508fe29c3ddba7d31980e — Woomou, public; every uploaded file read back and SHA256 matched exact local payload.
- https://gist.github.com/Woomou/534f7ba7305ac44e54a38841213f457a — Woomou, public; every uploaded file read back and SHA256 matched exact local payload.

Gaussian and Ising candidates above are now publicly available in these gists; earlier references to not-yet-published describe pre-publication state. SoftmaxRank/FiniteLogitCE already occur in the checked combined source publicly posted at https://github.com/TauCetiProject/TauCeti/pull/54047#issuecomment-7478711661; no duplicate gist was created. Verification receipt: `public-gist-verification.json`. No model requests, new proofs, recompilations, or repairs were performed for publication. RGInhomogeneousErasure remains archive-only, exit status unconfirmed. Own model in-flight remains 0.
