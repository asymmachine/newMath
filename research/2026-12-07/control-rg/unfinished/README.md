# Unfinished / superseded research — NOT verified results

Do not import these into the main library or include them in the passing manifest.

- candidates/SplitElevenReduction.lean: packaged split-multiplicative reduction/minimality at11. Computability, valuation/minimality goals and Reduction API errors remain; see adjacent errors log. Published nodal/discriminant lemmas do not solve this candidate.
- candidates/ZeroCountMultiplicativity.lean: zero-count CRT multiplicativity/divisor lift formulas. Dependent-modulus reindexing failures remain; see errors log. Earlier weighted-sum multiplicativity is checked but is not this result.
- candidates/NonuniformRG-model-candidate.lean and notes/control-user-archive-nonuniform-sol.md: last accepted6.1-sol/high output, completed31526tokens, saved without compiling during user-requested closeout. Targets: nonuniform product-gain contraction, divergent-gap criterion and a telescoping counterexample to individual-contractivity implying universality. No verification claim.
- OEIS full prime trace: original R1.H1 remains unproved. Prior R1 and H2 in fixtures/prior/reference are existing upstream results, not new work. Do not create a duplicate top-level reduction.
- superseded/: failed/slow direct coefficient expansions and monolithic literal certificate, replaced by passing finite/split certificates. They are historical experiments, not active proof gaps.
- notes/: preserved final research notes, not all Lean-checked. They must never override the passing manifest.

Reproduce a candidate error using the same pinned compiler/dependency staging as scripts/verify.py, substituting its candidate file. No paid-request scripts, credentials or model dispatchers are included. Continuing research requires a new instruction.

Executable diagnostic replay (does not promote a candidate to verified):

```sh
python3 verify.py --mathlib /path/to/pinned/mathlib --candidate unfinished/candidates/SplitElevenReduction.lean --report /tmp/split11-errors.json --keep-temp
python3 verify.py --mathlib /path/to/pinned/mathlib --candidate unfinished/candidates/ZeroCountMultiplicativity.lean --keep-temp
python3 verify.py --mathlib /path/to/pinned/mathlib --candidate unfinished/candidates/NonuniformRG-model-candidate.lean --keep-temp
```

A nonzero compiler exit is expected for known unfinished candidates; see temporary logs/report. These commands perform no model calls and do not rewrite the source bundle.
