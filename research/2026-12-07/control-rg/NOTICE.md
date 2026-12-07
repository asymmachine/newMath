# Attribution and licences

This bundle does not blanket-reassign copied work to Woomou.

- New helper-created proofs/applications were prepared in Woomou's research workflow. Their mathematical results often apply standard known mathematics; no classic-theorem priority is claimed.
- fixtures/prior/Mathmatica/RGUniversality.lean is verbatim PRIOR Woomou archive work from asymmachine/newMath, with its original copyright and Apache-2.0 header retained. ArchiveRobustRG.lean embeds that baseline for standalone reproduction; only the explicitly new inexact-trajectory lemmas are extensions.
- fixtures/prior/OMAStatements/S_oeis_a366417.lean is the upstream statement from lefttosolve2/open-math-agents, credit Sudharsan Rajendiran. OEIS proof files reuse/restate its definitions; those definitions are not newly attributed to this helper. The upstream repository publishes contributions under Apache-2.0. This fixture intentionally preserves the unproved main statement, not a proof of it.
- fixtures/prior/reference/upstream-existing-R1.lean is prior reduction work credited to minimumnz; upstream-H2-proof.lean is prior work credited to illya-naumov. Their original credit comments are preserved. The independent reduction replay is not a new upstream R1 and must not be submitted as a duplicate.
- Mathlib is an external pinned dependency under Apache-2.0; its sources/cache are NOT bundled. Existing Mathlib lemmas are reused, not reassigned authorship. licenses/Apache-2.0.txt is provided as the common upstream licence text.

Original per-file headers and credit comments take precedence. The root newMath licence is not modified by this export.
