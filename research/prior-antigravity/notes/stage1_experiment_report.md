# Stage 1 Experimental Report: Cross-Algorithm CSP Benchmark

> **Pre-Registered Verdict**: **HARD KILL CRITERION 1 TRIGGERED (FAIL).**  
> We honor the kill criterion without moving goalposts: solution-space dynamical observables ($\chi_{\mathrm{PTS}}, \Delta_{\mathrm{OGP}}$) **fail** to predict CDCL runtime across natural 3-SAT and 3-XORSAT instances (`5,500` instances, $n \in \{20, 28, 36, 44, 52\}$). However, the experiment reveals a sharp, genuine **algorithmic bifurcation**: $\chi_{\mathrm{PTS}}$ strongly predicts **WalkSAT** ($\rho = +0.8034$ at $n = 52$) while **CDCL** cuts through satisfiable freezing via unit propagation and instead explodes on **refutation/basis-width** (`Tseitin_UNSAT`).

---

## 1. Experimental Setup & Verification

- **Engine**: Pure C (`clang -O3 -Wall -Wextra`, zero warnings), [`scratch/csp_engine.c`](../experiments/csp_engine.c) + [`scratch/run_stage1_lab.py`](../experiments/run_stage1_lab.py), raw data saved in [`scratch/stage1_results.csv`](../experiments/stage1_results.csv).
- **Correctness Sanity Check**: C 1-UIP CDCL solver cross-checked against exhaustive $2^{12}$ truth-table evaluation on 50 unplanted random 3-SAT instances ($\alpha = 4.26, n = 12$): **`50 / 50` exact matches** (plus witness verification on every SAT output across all `5,500` runs).
- **Dataset**: `100` instances per `(family, α, n)` across $n \in \{20, 28, 36, 44, 52\}$ (`5,500` total instances, `7.46s` wall time):
  - Planted 2-SAT ($\alpha \in \{0.80, 1.00, 1.20\}$)
  - Planted 3-SAT ($\alpha \in \{3.20, 3.86, 4.26\}$)
  - Planted 3-XORSAT ($\alpha \in \{0.70, 0.82, 0.91\}$) — critical negative control
  - 3-Regular Expander Tseitin (both `Tseitin_SAT` and `Tseitin_UNSAT`)

---

## 2. Quantitative Results (Medians over 100 Instances)

| Family | $\alpha$ | $n$ | CDCL dec | CDCL confl | WalkSAT flips | WS ok% | $\mathbb{F}_2$ Gauss ops | $\delta_{\mathrm{alg}}$ | $\chi_{\mathrm{PTS}}(r=3)$ | $\Delta_{\mathrm{OGP}}$ | Max learned width |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `2SAT` | 1.00 | 36 | 20.0 | 0.0 | 8.0 | 100% | 0.0 | 1.000 | 0.097 | 0.139 | 0.0 |
| `2SAT` | 1.00 | 52 | 30.0 | 0.0 | 13.0 | 100% | 0.0 | 1.000 | 0.077 | 0.173 | 0.0 |
| `3SAT` | 3.86 | 36 | 12.0 | — | 32.0 | 100% | 0.0 | 1.000 | 0.056 | 0.028 | 5.0 |
| `3SAT` | 3.86 | 52 | 19.0 | 3.0 | 60.0 | 100% | 0.0 | 1.000 | 0.019 | 0.058 | 6.0 |
| `3SAT` | 4.26 | 36 | 15.0 | — | 55.0 | 100% | 0.0 | 1.000 | 0.222 | 0.028 | 6.0 |
| `3SAT` | 4.26 | 52 | 24.0 | 9.0 | 101.0 | 100% | 0.0 | 1.000 | 0.135 | 0.038 | 8.0 |
| `3XORSAT` | 0.70 | 52 | 17.0 | 0.0 | 103.5 | 100% | 164.5 | 0.000 | 0.212 | 0.135 | 0.0 |
| `3XORSAT` | 0.82 | 52 | 12.0 | 1.0 | 1,331.5 | 100% | 282.5 | 0.000 | 0.481 | 0.135 | 4.5 |
| `3XORSAT` | 0.91 | 52 | **12.0** | **4.5** | **4,542.5** | 100% | 367.5 | 0.000 | **0.692** | **0.288** | 6.0 |
| `Tseitin_SAT` | 1.00 | 52 | **18.0** | **0.0** | 41.0 | 100% | 123.0 | 0.000 | 0.039 | 0.255 | 0.0 |
| `Tseitin_UNSAT` | 1.00 | 52 | **1,961.0** | **1,305.0** | 200,000* | 0% | **134.0** | 0.000 | — | — | **16.0** |

### Scaling Across $n = 20 \to 52$ (`(CDCL_dec, WalkSAT_flips)`)
- **`3XORSAT` ($\alpha = 0.91$)**: `(5, 132) → (7, 306) → (9, 1026) → (10, 2410) → (12, 4542)` — **WalkSAT explodes exponentially** alongside $\chi_{\mathrm{PTS}}(r=3): 0.40 \to 0.69$, while **CDCL stays flat** (`5 → 12`).
- **`Tseitin_UNSAT`**: CDCL decisions explode **`112 → 221 → 574 → 1188 → 1961`** (`maxW: 16`), while $\mathbb{F}_2$ Gauss stays polynomial (`134` ops at $n = 52$).
- **Unplanted diagnostic ($n = 52$, 50 inst.)**: Unplanted 3-SAT ($\alpha = 4.26$) gives `med_dec = 46.5, med_confl = 36.5` (30/50 SAT); unplanted 3-XORSAT ($\alpha = 0.91$) gives `med_dec = 12.5, med_confl = 5.5` (37/50 SAT).

---

## 3. Hard Kill Criteria Evaluation (No Goalpost Moving)

### Kill Criterion 1 (Dynamical Kill — Threshold: Spearman $\rho \ge 0.75$ with BOTH CDCL and WalkSAT)

| Subset ($n \in \{36, 44, 52\}$) | Observable | $\rho(\log \text{CDCL dec})$ | $\rho(\log \text{CDCL confl})$ | $\rho(\log \text{WalkSAT})$ | Verdict |
|---|---|---:|---:|---:|:---:|
| **Pooled 3SAT + 3XORSAT** ($N = 1800$) | $\chi_{\mathrm{PTS}}(r=2)$ | $-0.4010$ | — | $+0.7278$ | **FAIL** |
| **Pooled 3SAT + 3XORSAT** ($N = 1800$) | $\chi_{\mathrm{PTS}}(r=3)$ | $-0.2684$ | — | $+0.7486$ | **FAIL** |
| **Pooled 3SAT + 3XORSAT** ($N = 1800$) | $\Delta_{\mathrm{OGP}}$ | $-0.3005$ | — | $+0.2774$ | **FAIL** |
| **Pooled 3SAT + 3XORSAT** ($n = 52$, $N = 600$) | $\chi_{\mathrm{PTS}}(r=3)$ | $-0.3617$ | $+0.1219$ | **$+0.8034$** | **FAIL (CDCL) / PASS (WS)** |
| **3SAT only** ($N = 900$) | $\chi_{\mathrm{PTS}}(r=3)$ | $+0.1469$ | — | $+0.4952$ | **FAIL** |
| **3XORSAT only** ($N = 900$) | $\chi_{\mathrm{PTS}}(r=3)$ | $-0.2187$ | — | $+0.6800$ | **FAIL** |

- **Verdict on Kill Criterion 1**: **TRIGGERED (FAIL).** Neither $\chi_{\mathrm{PTS}}$ nor $\Delta_{\mathrm{OGP}}$ predicts CDCL runtime (decisions or conflicts).

### Kill Criterion 2 (Cross-Algorithm AUROC — Threshold: $\mathrm{AUROC} \ge 0.95$)
- Blind CNF XOR-block detector $\delta_{\mathrm{alg}}$ achieves **`AUROC = 1.000000`** separating `3SAT` from `3XORSAT + Tseitin` at $n \ge 36$ (**PASS**), though we note honestly that on unperturbed CNF this reflects direct syntactic XOR-block structure rather than a deep obfuscation-resistant invariant.

---

## 4. Scientific Diagnosis: What Was Falsified vs. What Survived

1. **Falsified (Killed)**: The unified claim that solution-space freezing ($\chi_{\mathrm{PTS}}$) or empirical overlap gaps ($\Delta_{\mathrm{OGP}}$) predict **CDCL** runtime across natural CSPs. CDCL is **not** a local/stability-bounded dynamical solver: on satisfiable 3-XORSAT ($\alpha = 0.91, \chi_{r=3} = 0.69$), non-local unit propagation + backtracking solves the instance in `12` decisions (`4.5` conflicts) even as WalkSAT explodes to `4,542` flips.
2. **Confirmed (Surviving Signal)**:
   - **Local stochastic dynamics (WalkSAT)** *is* tightly governed by point-to-set freezing ($\rho(\chi_{r=3}, \log \text{WalkSAT}) = +0.8034$ at $n = 52$).
   - **CDCL hardness** is governed by **proof-theoretic / basis-relative refutation width** (`Tseitin_UNSAT`: `112 → 1961` decisions, `maxW = 16`, vs. `Tseitin_SAT`: `18` decisions, `0` conflicts, and $\mathbb{F}_2$ Gauss: `134` ops), **not** solution-space geometry.

---

## 5. Decision & Next Step: Honor Kill 1 and Pivot to Stage 2 (Conjecture 2)

Per our pre-registered governance in [`theme_reassessment_memo.md`](./theme_reassessment_memo.md):
- **Terminate** the Stage 1 dynamical-observable-for-CDCL track (do not tweak $\Delta_{\mathrm{OGP}}$ or move goalposts).
- **Proceed to Stage 2 (Conjecture 2 — Theorem Target)**: Prove (on paper first, red-teamed before any Lean code) a **Unified Basis-Relative Elimination & Recovery Transfer Theorem** directly explaining the `Tseitin_UNSAT` separation we just measured — connecting CNF/Resolution width (`BSWDAGFull`), bounded-arity Hyper-Resolution (`BoundedIncSystem` / `HyperResSimulation`), and $\mathbb{F}_2$-linear elimination (`BasisDynamics` / `TseitinExpander`) under one boundary-closure invariant $\kappa_{\mathcal{B}}$ on a **non-trivial** family (explicit expanders or `R_rev(N)`), with Stage 2's own kill criterion (must not collapse to a renaming of BSW or pebbling).

Click **Proceed** to begin Stage 2 theorem design and red-team audit (paper note first; no Lean code yet).
