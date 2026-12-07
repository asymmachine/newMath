# Research Decision Memo: Theme-Level Reassessment of Dynamical Complexity

> **Scope**: Hard, unsentimental reassessment integrating 6 parallel research SubAgents (Conceptual Red-Team, Symmetry & Invariance, Renormalization & Universality, Complexity-Barrier Audit, Empirical Laboratory, Portfolio Synthesis). **No Lean code written.** All negative results and complexity barriers are stated plainly; `P ≠ NP` is not claimed.

---

## 1. Central Research Question (Metaphor-Free)

> **Central Question**: Fix a **restricted computational model** $\mathcal{A}$ (defined by an explicit structural constraint on state transitions or representation basis — such as stability/Lipschitzness, locality, bounded-arity inference, or fixed-basis elimination) and a **natural family or distribution of constraint instances** $\{\Phi_n\}$ (or $\{\mu_n\}$).  
> **Which computable invariants of the representation-relative residual dynamics or solution-set geometry yield sharp, cross-algorithm lower bounds or separation theorems for $\mathcal{A}$, and precisely which structural property of an outside algorithm (e.g., global algebraic cancellation, unbounded-width accumulation, or non-equivariant canonicalization) breaks each invariant?**

Everything broader — specifically claiming that "algorithm = dynamical system" or "solving = symmetry-breaking convergence" yields worst-case lower bounds for unrestricted algorithms (`P` vs. `NP`, `P/poly`) — is **false or blocked by known barriers**.

---

## 2. Blunt Verdict on Core Axes & Complexity Barriers

### A. Where `"Algorithm = Dynamical System"` Is Valid, Vacuous, or False (Track 1)

| Axis | Valid (Faithful) | Vacuous (Zero Bite) | False (Structural Mismatch) |
| :--- | :--- | :--- | :--- |
| **Autonomous vs. Non-Autonomous** | Fixed-rule iterative maps (Glauber/Metropolis MCMC, BP/AMP/SP, fixed-step gradient flow). | Internalizing clock/history ($S' = S \times \mathbb{N} \times \text{clauses}$) to force autonomy. | CDCL (clause learning, VSIDS, restarts) and advice mutate the transition operator itself. |
| **Det. vs. Nondet. vs. Rand.** | Metric-respecting reversible chains and Lipschitz/low-degree/local solvers. | Calling `if`-branches "bifurcations" or tie-breaks "symmetry breaking." | NP witnesses teleport to solutions; Gaussian elimination / Gröbner / LLL jump across Hamming barriers. |
| **1 Execution vs. Ensembles** | Distributional dynamics (density evolution, cavity/RG on $\mu_n$ as $n\to\infty$). | Defining phase transitions or critical exponents on a single fixed input $x$. | Classical complexity is worst-case; statistical-physics thresholds govern typical draws $x \sim \mu_n$. |
| **Reachability vs. Mixing** | Spectral gap / conductance lower-bounding *reversible MCMC mixing*. | Equating high energy barrier with "no short path to a solution." | Solving is shortest-path *reachability* ($\min T$), not *mixing* (gap can be $O(n)$ vs. $2^{\Omega(n)}$). |
| **Worst-Case vs. Criticality** | Relating shattering/OGP on $\mu_n$ to failure of *stable/local* solvers. | Equating "critical threshold" with "intractable." | **Permanent counterexamples**: 2-SAT ($\alpha_c=1$) and 3-XORSAT ($\alpha_c\approx 0.9179$, full 1-RSB & OGP) lie in $\mathsf{P}$. |

### B. Symmetry Breaking Audit (Track 2)
- **Not a general complexity barrier**: Standard TMs/RAMs/CDCL inherit a tape order that breaks $\mathrm{Aut}(\Phi)$ at step 1 for $O(1)$ cost; poly-time preprocessing (lex-leader SBPs) reduces $\mathrm{Aut}(\Phi') = \{1\}$; algebraic elimination (`GF(2)` Gauss on Tseitin) and the Symmetry Rule (SR) collapse exponential symmetric proofs to polynomial size. Moreover, generic random 3-SAT / 3-XORSAT have $|\mathrm{Aut}(\Phi)| = 1$ a.s. even at $n = 20$.
- **Survives strictly in restricted models**: Equivariant circuits ($\mathrm{FP+C}$/$\mathrm{FP+R}$/GNNs), proof systems without symmetry/extension rules, and stability-restricted solvers (where **OGP** — not syntactic symmetry — is the real obstruction).

### C. Complexity-Barrier Matrix for General Complexity (`P vs NP` / `P/poly`) (Track 4)

Legend: **✖** = Blocked/bypassed in general models · **◐** = Survives only in a restricted randomized subclass

| Proposed Dynamical Bridge | B1 Relat. | B2 Nat. Proofs | B3 Algeb. | B4 `P/poly` Advice | B5 Poly Preproc. | B6 Rand. Shortcuts | B7 Alg. Solvers | Legitimate Barrier-Free Scope |
|---|:---:|:---:|:---:|:---:|:---:|:---:|:---:|---|
| **1. Separator / Capacity Recovery** | ✖ | ✖ | ✖ | ✖ | ✖ | ◐ | ✖ | Fixed-DAG pebbling, oblivious streaming, bounded-arity hyper-resolution |
| **2. Residual Orbit Entropy** | ✖ | ✖ | ✖ | ✖ | ✖ | ◐ | ✖ | Fixed-order branching programs (ROBP), bounded-pass streaming |
| **3. Symmetry / OGP / 1-RSB** | ✖ | ✖ | ✖ | ✖ | ✖ | ◐ | ✖ | Average-case *stable, Lipschitz, local, low-degree, AMP* solvers |
| **4. RG / Width / Treewidth** | ✖ | ✖ | ✖ | ✖ | ✖ | ◐ | ✖ | Proof complexity (Resolution/CDCL), fixed-basis elimination, $\mathsf{AC}^0$/monotone circuits |
| **5. Markov Conductance / Spectral Gap** | ✖ | ✖ | ✖ | ✖ | ✖ | ◐ | ✖ | Mixing/hitting bounds for *specified local-move Markov chains* |

> [!CAUTION]
> **Hard Barrier Conclusion**: None of the five dynamical bridges evades Relativization (B1), Natural Proofs (B2), or Algebrization (B3) for general complexity. Pitching any of them as a route to `P ≠ NP` is mathematically dead on arrival.

---

## 3. Blunt Portfolio Audit of Existing 32 Verified Modules (Track 6)

Across 32 modules (~13k LOC in `asymmachine/newMath` at `3935a6c`), **zero modules currently qualify as Central evidence** for a genuinely new complexity invariant or lower-bound mechanism. Nearly 50% (~6.3k LOC) drifted into pebbling bookkeeping.

| Module Group | Classification | Blunt Assessment |
|---|---|---|
| `Renormalization`, `Schwarzian`, `RGUniversality`, `PeriodDoubling` | **Distraction** | Textbook 1D real analysis. Zero mathematical bridge to Boolean complexity or proof systems. |
| `SATSymmetry`, `EquivariantRG`, `SATDecimation`, `RGComplexity`, `RGTreewidth`, `DynamicalComplexity`, `CircuitEntropy` | **Illustrative toy result** | Physics vocabulary draped over known CS facts (DP elimination, treewidth, pigeonhole). No new lower-bound engine. |
| `OverlapGap`, `OGPBarrier`, `ExplicitBarriers`, `ComplexityBarriers` | **Negative result / Scope boundary** | Correctly charts Razborov–Rudich and Gamarnik OGP limits, but `ExplicitBarriers` only witnesses OGP on a trivial 1D Ising chain. |
| `BSWTradeoff`, `BSWDAGFull`, `DAGResolution`, `ResolutionCompleteness`, `ProverDelayer`, `TwoSATPoly` | **Enabling infrastructure** | Solid Lean 4 formalization of classical Ben-Sasson–Wigderson (2001) and DP completeness. Reusable, but 25+ years old. |
| `XORSATBasis`, `ExpanderWidth`, `TseitinExpander`, `BasisDynamics` | **Negative result / Scope boundary** | **Sharpest thesis-level finding in the repo** — and it *refutes* the naive physical thesis by proving *basis-dependent renormalizability* (CNF blowup vs. $\mathbb{F}_2$ zero bloat on the same Tseitin expander). |
| `ResidualEntropy`, `TimeSpaceVolume` | **Illustrative toy result** | Classical 1980s–90s Myhill–Nerode / fooling-set bounds for OBDDs and feedback-free streaming. |
| `PebblingRG`, `PyramidPebbling`, `SeparatorRecomputation`, `KmmExactPareto`, `HyperResSimulation` | **Illustrative toy result** *(with reusable engine)* | **6,327 LOC (~50% of repo)** sunk into 1970s pebbling and 4 completion conventions for depth-1 $K_{m,m}$. Only the abstract micro-step simulation in `SeparatorRecomputation` + `HyperResSimulation` points toward a real cross-model transfer tool. |

---

## 4. Decision on Feigenbaum / Period-Doubling (Track 3)

**Decision: REMOVE ENTIRELY.**

Feigenbaum universality ($\delta \approx 4.6692\dots$) is a theorem specifically about **1D smooth unimodal maps** with a non-degenerate quadratic critical point ($f'(0)=0, f''(0)\ne 0$) and negative Schwarzian derivative ($Sf < 0$). Discrete combinatorial search, proof DAGs, and Boolean circuits have neither a 1D smooth phase space nor generic quadratic folding; even continuous CSP relaxations (BP, AMP, Langevin) are $N$-dimensional and exhibit spectral or replica-symmetry-breaking transitions, not 1D period-doubling cascades. Keeping Feigenbaum/period-doubling in the program yields zero lower-bound leverage and actively damages mathematical credibility.

---

## 5. Keep / Kill / Pivot Table

| Idea / Direction | Action | Justification |
|---|---|---|
| **Feigenbaum / period-doubling / Schwarzian 1D maps** | **KILL** | 1D unimodal smooth-map artifact; zero bridge to discrete complexity. |
| **Ordinary Markov conductance / spectral gap as general solver lower bound** | **KILL** | Conflates mixing with reachability; fails state duplication (`2.82×`), shortcuts, and non-reversible solvers. |
| **Syntactic `Aut(Φ)` symmetry breaking & stabilizer collapse** | **KILL** | Wiped out by poly-time SBPs / tape order; random 3-SAT/3-XORSAT have $|\mathrm{Aut}| = 1$ a.s. |
| **Further pebbling constant-chasing ($K_{m,m}$ variants, trees, pyramids)** | **KILL** | Toy bookkeeping (~50% of repo); does not illuminate the central thesis. |
| **Universal "dynamical invariants prove `P ≠ NP`" framing** | **KILL** | Blocked by B1 (Relativization), B2 (Natural Proofs), B3 (Algebrization). |
| **Dual-basis elimination dynamics (`TseitinExpander` + `BasisDynamics`)** | **KEEP & PIVOT** | Sharpest result in the repo; pivot into a **basis-relative classification** (CNF vs. $\mathbb{F}_2$ vs. Horn/2-SAT/Cutting-Planes). |
| **OGP / PTS correlation paired with algebraic non-linearity (on 3-SAT vs. 3-XORSAT)** | **KEEP & PIVOT** | Reframe 3-XORSAT from an embarrassing counterexample into a **falsifiable 2-axis cross-algorithm classifier** separating stable/local solvers from algebraic solvers. |
| **Problem–solver pair RG & `BoundedIncSystem` micro-step transfer** | **KEEP & PIVOT** | Decouple from $K_{m,m}$; pivot to **multi-model space/width/time transfer** on non-trivial expander or checkpointing families, or genuine problem–solver restrictions (Håstad / BSW / lifting). |

---

## 6. Three Falsifiable Core Conjectures

### Conjecture 1 — 2-Axis Dynamical–Algebraic Solver Separation (Empirical + Restricted Theory)
- **Objects & Quantifiers**: Natural random CSP ensembles $\mu_n$ at $n \to \infty$: random 2-SAT ($\alpha \in [0.8, 1.2]$), random 3-SAT ($\alpha \in [3.2, 4.3]$), random/planted 3-XORSAT ($\alpha \in [0.70, 0.92]$), and 3-regular expander Tseitin; evaluated across three solver classes: (a) CDCL/DPLL, (b) WalkSAT/SA/BP-decimation, (c) $\mathbb{F}_2$ Gaussian elimination + LP/deg-2 SoS.
- **Proposed Invariant**: Pair $(\mathcal{G}(\Phi),\, \delta_{\mathrm{alg}}(\Phi))$, where $\mathcal{G} = (\Delta_{\mathrm{OGP}}, \chi_{\mathrm{PTS}})$ measures solution-space overlap gap / point-to-set freezing, and $\delta_{\mathrm{alg}}$ measures distance from $\mathbb{F}_2$-linear / degree-2 SoS exactness.
- **Predicted Complexity Consequence**: High $\mathcal{G}$ predicts super-polynomial runtime for **all** stability-bounded and local-inference solvers (a)+(b) (including 3-XORSAT $> \alpha_d$ and Tseitin); algebraic solvers (c) succeed iff $\delta_{\mathrm{alg}} = o(1)$.
- **Known Counterexamples / Barriers**: Blocked from general $\mathsf{P}$ by B2 (Natural Proofs) and B7 (higher-degree algebraic/Groebner/lattice solvers outside $\mathbb{F}_2$/LP).
- **Smallest Decisive Experiment**: Laptop benchmark at $n \in \{20, 28, 36, 44, 52\}$ (100 instances per $(family, \alpha, n)$) running CaDiCaL, WalkSAT, bitpacked $\mathbb{F}_2$ Gauss, and LP/SoS; falsified if neither $\chi_{\mathrm{PTS}}$ nor $\Delta_{\mathrm{OGP}}$ reaches Spearman $\rho \ge 0.75$ with both $\log(\text{CDCL decisions})$ and $\log(\text{WalkSAT flips})$ across 3-SAT and 3-XORSAT at $n \ge 36$.

### Conjecture 2 — Basis-Relative Elimination & Recovery Transfer Theorem (Proof Complexity)
- **Objects & Quantifiers**: Any bounded-degree $(c_{\mathrm{exp}}/q)$-edge expander graph family $\{G_n\}$ (or non-trivial DAG family with superlinear pebbling space–time tradeoff, e.g., `R_rev(N)` / `FFT_k`) encoded as a constraint system $\Phi(G_n)$ in a fixed algebraic/logical basis $\mathcal{B} \in \{\text{CNF/Res},\, \text{Bounded-Arity HyperRes},\, \mathbb{F}_2\text{-Linear},\, \text{Cutting Planes}\}$.
- **Proposed Invariant**: Basis-relative boundary closure growth $\kappa_{\mathcal{B}}(\partial U)$ (minimum basis-$\mathcal{B}$ representation size of the semantic residual quotient across vertex cuts $U$) coupled with the `BoundedIncSystem` recovery parameter $c$.
- **Predicted Complexity Consequence**: Whenever $\kappa_{\mathcal{B}}(\partial U)$ is exponential (or superlinear) across balanced cuts and each solver step increases the boundary potential by at most $c$, **every** $\mathcal{B}$-based solver (including randomized restarts and learned-clause caching within $\mathcal{B}$) pays matching size or space–time recomputation lower bounds — whereas any basis $\mathcal{B}'$ with $\kappa_{\mathcal{B}'}(\partial U) = O(|\partial U|)$ (e.g., $\mathbb{F}_2$ on Tseitin) admits polynomial elimination.
- **Known Counterexamples / Barriers**: Explicitly falsified if one drops the basis restriction (already machine-verified: binary Resolution beats `BoundedHyperRes` at $S = 3$ on `pebKmmCNF`, and $\mathbb{F}_2$ beats CNF on Tseitin); blocked from $\mathsf{P} \ne \mathsf{NP}$ by B1/B2/B5.
- **Smallest Decisive Experiment / Proof Test**: Generalize `HyperResSimulation` + `SeparatorRecomputation` from $K_{m,m}$ to `R_rev(N)` (or Tseitin expanders with bounded-space Resolution) and test whether the single `BoundedIncSystem` engine transfers simultaneously to bounded-space Resolution and bounded-cache fixed-order DPLL on the *same* non-trivial family.

### Conjecture 3 — Problem–Solver Pair RG Monotonicity (Circuit / Proof Restrictions)
- **Objects & Quantifiers**: Pairs $(\Phi, A)$ where $A \in \mathcal{C}$ is a solver/proof/circuit in a restriction-closed class $\mathcal{C}$ (e.g., Resolution, bounded-depth circuits, or decision-tree/communication protocols) and $R : (\Phi, A) \mapsto (R(\Phi), R_*(A))$ is a block coarse-graining or random-restriction operator preserving $\mathcal{C}$.
- **Proposed Invariant**: Effective RG amplification factor $\lambda_{\mathcal{C}}(R) := \inf_{A \in \mathcal{C}} \frac{\mathrm{Cost}(A, \Phi)}{\mathrm{Cost}(R_*(A), R(\Phi))}$ (or boundary-width contraction factor).
- **Predicted Complexity Consequence**: Iterating $R$ for $k$ scales yields $\mathrm{Cost}(A, \Phi) \ge \lambda_{\mathcal{C}}^k \cdot \mathrm{Cost}_0$ for all $A \in \mathcal{C}$, giving a uniform RG derivation of width–size / depth–size tradeoffs without physics metaphors.
- **Known Counterexamples / Barriers**: Fails completely for **instance-only** RG (without pushing forward $A \mapsto R_*(A)$ inside $\mathcal{C}$); blocked from $\mathsf{TC}^0$/$\mathsf{NC}^1$/$\mathsf{P}$ by Razborov–Rudich Natural Proofs (B2).
- **Smallest Decisive Experiment / Proof Test**: Check whether a single formal `PairRG` interface in Lean cleanly unifies BSW width–size restriction (`BSWDAGFull`) and at least one non-pebbling space/width lower bound without trivializing into a tautological wrapper.

---

## 7. Five-Tier Epistemic Hierarchy

| Tier | Definition | What Currently Sits Here |
|---|---|---|
| **1. Analogy** | Verbal structural resemblance with no formal implication. | "Halting = attractor," "branching = bifurcation," "Feigenbaum $\delta$ in SAT," "universality class = complexity class." *(Kill.)* |
| **2. Measurable Empirical Law** | Quantitative scaling observed on natural instances across multiple solvers with a statistical kill criterion. | Conjecture 1: $(\Delta_{\text{OGP}}, \chi_{\text{PTS}}, \delta_{\text{alg}})$ predicting CDCL, WalkSAT, and $\mathbb{F}_2$/LP regimes on 2-SAT, 3-SAT, 3-XORSAT, Tseitin. *(Not yet run.)* |
| **3. Model-Restricted Theorem** | Unconditional proof inside one fixed restricted model. | `BSWDAGFull`, `TseitinExpander`, `XORSATBasis`, `PebblingRG`, `PyramidPebbling`, `KmmExactPareto`, `ResidualEntropy`. *(Done — classical or narrow.)* |
| **4. Simulation-Transfer Theorem** | Formal reduction transferring one invariant across *multiple* distinct solver/proof models with quantified distortion and explicit obstructions. | `HyperResSimulation` (`BoundedIncSystem → SeparatorSystem` + $S = 3$ obstruction, currently only on $K_{m,m}$); target is Conjecture 2 on non-trivial families. |
| **5. General Complexity Consequence** | Unconditional lower bound for $\mathsf{P}$, $\mathsf{NP}$, or $\mathsf{P/poly}$. | **EMPTY.** Blocked by Relativization, Natural Proofs, and Algebrization. Explicitly not claimed. |

---

## 8. Paper-Worthiness Bar vs. Toy-Model Bookkeeping

- **Referee Reality Check Today**:
  - **STOC / FOCS / CCC**: *Desk reject* — no new complexity theorem or invariant; physics vocabulary over known BSW/pebbling/OBDD results.
  - **LICS / ITP / CPP**: *Weak reject / major revision* — solid Lean engineering in parts, but fragmented across 1D calculus, pebbling, and resolution with no single flagship theorem or explicit expander construction.
- **Stop Doing (Toy-Model Bookkeeping)**: More pebbling graphs or completion conventions; re-formalizing 1970s–90s textbook bounds; abstract `SolverDynamics` wrappers whose theorems reduce to pigeonhole.
- **What Counts as Paper-Worthy**:
  1. **Theory / Empirical-Theory Track**: Either (a) a **falsifiable, cross-algorithm dynamical–algebraic classification** empirically validated on 2-SAT / 3-SAT / 3-XORSAT / Tseitin and backed by a clean theorem separating stability-bounded solvers from algebraic elimination, OR (b) a **basis-relative elimination/recovery transfer theorem** proving a single obstruction transfers across $\ge 3$ distinct proof/solver models on a *non-trivial* family (not $K_{m,m}$), together with sharp counterexamples at the boundary of each hypothesis.
  2. **Formal-Methods Track (ITP / CPP)**: A cohesive, axiom-free, end-to-end formalization of **one** flagship modern separation (e.g., explicit expander construction + full BSW + dual-basis Tseitin separation + multi-model space–time transfer), with all 1D Feigenbaum and toy pebbling distractions pruned from the paper narrative.

---

## 9. Concrete 3-Stage Program for the Next Month (With Hard Kill Criteria)

A concrete, non-toy, barrier-respecting program **does** survive this audit — provided we cut Feigenbaum and $K_{m,m}$ bookkeeping immediately and anchor on **basis-relative dynamics + natural CSP cross-algorithm separation**.

| Stage | Timeline | Concrete Deliverable | Hard Kill Criterion |
|---|---|---|---|
| **Stage 1: Computational Experiment** | Week 1 | Run the Conjecture 1 laptop benchmark (`scratch/csp_cross_algo_lab.py`): 2-SAT, 3-SAT, 3-XORSAT, and 3-regular Tseitin at $n \in \{20, 28, 36, 44, 52\}$ across CaDiCaL/CDCL, WalkSAT, bitpacked $\mathbb{F}_2$ Gauss, and LP relaxation; measure $\Delta_{\mathrm{OGP}}$, $\chi_{\mathrm{PTS}}$, learned-clause width, and $\delta_{\mathrm{alg}}$. | **KILL** the dynamical-observable track if neither $\chi_{\mathrm{PTS}}$ nor $\Delta_{\mathrm{OGP}}$ achieves Spearman $\rho \ge 0.75$ with both $\log(\text{CDCL decisions})$ and $\log(\text{WalkSAT flips})$ at $n \ge 36$, OR if $\delta_{\mathrm{alg}}$ fails to separate (c)-easy from (c)-hard with AUROC $\ge 0.95$. |
| **Stage 2: Theorem Target** | Weeks 2–3 | Prove (on paper first, red-teamed) **Conjecture 2**: a unified **Basis-Relative Elimination & Recovery Transfer Theorem** on a *non-trivial* family (either (a) Tseitin on explicit expanders separating CNF/Resolution, bounded-arity Hyper-Resolution, and $\mathbb{F}_2$-linear elimination under one boundary-closure invariant $\kappa_{\mathcal{B}}$, OR (b) `R_rev(N)` / `FFT_k` transferring `BoundedIncSystem` to $\ge 2$ algorithmic models with $\rho \to \infty$). | **KILL** the theorem target if it collapses to a trivial renaming of BSW width–size or pebbling without yielding a genuinely cross-model transfer or a new basis-separation criterion. |
| **Stage 3: Formalization Target** | Week 4 | Formalize **only** the surviving Stage 2 theorem in Lean 4 (0 `sorry`, standard axioms, Red-Team audited), plus an explicit finite expander witness if on the Tseitin/basis track — **zero** new $K_{m,m}$ or 1D calculus modules. | **KILL** formalization if Stage 2 fails its non-triviality/novelty audit; do not formalize filler lemmas just to increase module count. |

---

### Request for Decision
If you want to execute this pivot, click **Proceed** to begin **Stage 1** (the pure-Python/C cross-algorithm benchmark on 2-SAT, 3-SAT, 3-XORSAT, and 3-regular Tseitin with the hard Spearman $\rho \ge 0.75$ and AUROC $\ge 0.95$ kill criteria). Otherwise, specify if you prefer to skip directly to **Stage 2** (Conjecture 2 theorem design) or pivot to a different target.
