# Prior owner research: dynamics, complexity and RG

These twelve notes and ten experiment/data files preserve Woomou's earlier
AntiGravity-assisted work. They are prior work, not new results of the
2026-12-07 mathematics run. The original Lean sources already match the
repository's existing `Mathmatica/` modules byte for byte.

`notes/` contains the historical reasoning and red-team assessments.
`experiments/` contains the C engine, Python experiments and original CSV.
`provenance.json` records original and published hashes. Only machine-specific
paths were made portable. The executable binary and agent metadata are excluded.

Historical claims in the notes are not fresh verification receipts. In
particular, conditional complexity bounds do not prove P≠NP; abstract RG
contraction does not establish a concrete Feigenbaum fixed point or constant.

## Reproduce experiments

Python 3.9+ is sufficient for these standard-library scripts. Build the engine
before running the stage-one experiment:

```sh
cd research/prior-antigravity/experiments
cc -O3 -Wall -Wextra csp_engine.c -o csp_engine
python3 run_stage1_lab.py
python3 kmm_pareto_bfs.py
```

The stage-one command regenerates `stage1_results.csv` in that directory and
uses randomness. The checked-in CSV is the historical output, not a deterministic
reproduction guarantee. The Kmm experiment is an independent finite exhaustive
check, not a replacement for Lean proofs.
