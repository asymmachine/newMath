# External formal PR readiness review

**Decision: no external solution PR was submitted. No present export has been confirmed as a nonduplicate, exact solution ready for the relevant external target.** This is a readiness decision, not a claim that component formalizations have no upstream value.

## LeftToSolve / open-math-agents

- Erdos827 requests n(5)<=37. Our checked bound is63 under supplied circumcircle labels; the integer seven-point configuration is not a counterexample to37. Submitting either as that target would weaken/misstate the requested theorem. A live open PR already covers conic/counting components: [PR216640](https://github.com/lefttosolve2/open-math-agents/pull/216640). Exact overlap with every reduction has not been cleared; no duplicate component PR is represented as new.
- A177356 requests universal termination. Our coalescence, factorial and constructed-base lemmas do not establish that quantifier. [Merged PR163124](https://github.com/lefttosolve2/open-math-agents/pull/163124) is explicitly an R1 reduction (including n<b), not a resolution of universal termination. Its existing n<b result overlaps elementary groundwork here. [Open PR221440](https://github.com/lefttosolve2/open-math-agents/pull/221440) targets R3. No full termination proof exists in this export to submit.
- Existing component notes and five public source bundles remain correctly attributed to Woomou; no source publication is mislabeled an accepted solution PR.

## Mathlib

Generic candidates include finite-chain antitone dynamics and quantizer cell lemmas. Source review found existing Monotone iteration and WellFoundedGT.monotone_chain_condition / WellFoundedLT.antitone_chain_condition machinery in Mathlib/Order/Iterate.lean and Mathlib/Order/OrderIsoNat.lean. The exported candidate currently reimplements finite stabilization and would need a focused deduplication/refactor, upstream naming/import/style work, and validation against the current upstream pin before an honest formal PR. A name-only GitHub code search found no exact finite_antitone_eventually_period_two symbol; this does NOT prove semantic novelty.

The live upstream Mathlib master observed during review was6ab08a033f29692d52a38863426c26b85ddbd89e. This export is checked against the separate historical4.33.1 pin, not that current master. The model-specific ADC/91-cell examples are suitable for the user's newMath research archive; no current Mathlib acceptance/suitability is claimed.

## User research extension

PeriodTwoMultiplier imports the user's pre-existing PeriodDoubling definitions instead of presenting the duplicate logistic core as new. The baseline is explicitly prior work. The4.33 compatibility validation does not establish the separate4.37.0-rc1 root replay. Integration into newMath is handled by the parent worktree/CI, not by editing its working tree from this helper.

No paid model requests were started for this export/review.

## Archive integration PR

The parent created [asymmachine/newMath PR1](https://github.com/asymmachine/newMath/pull/1) for the user research archive/integration. That PR does not assert an accepted solution to the external37-bound or universal-termination target. This helper did not edit the parent worktree or create an external solution PR.
