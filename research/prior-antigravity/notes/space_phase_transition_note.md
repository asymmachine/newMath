# Space-Driven Dynamical Phase Transitions in Separator-Recovery Systems

> **Status**: Coordinated Research Note (integrating 6 parallel SubAgent tracks; **no `.lean` files created or modified**). Requesting **Proceed** to formalize the two selected Lean 4 prototypes.

---

## 1. Shared Formal Glossary & Stuttering / Idle-Step Invariance

All six tracks use one unified formal interface matching [`Mathmatica/SeparatorRecomputation.lean`](../../../Mathmatica/SeparatorRecomputation.lean):

- **Graph $K_{m,m}$**: Vertex set $V = U \sqcup W$ (`Fin m ⊕ Fin m`), inputs $U = \{u_0,\dots,u_{m-1}\}$, outputs $W = \{v_0,\dots,v_{m-1}\}$, directed edges $u_i \to v_j$ for all $i, j \in \mathrm{Fin}\,m$.
- **Configuration & Initial State**: $C \subseteq V$, space bound $|C_t| \le S$, initial state $C_0 = \emptyset$.
- **Legal Transitions (`KmmStep m S`, each = 1 step)**:
  1. `placeInput i` ($|C_1| < S$): $C_2 = C_1 \cup \{u_i\}$.
  2. `placeOutput j` ($U \subseteq C_1 \land |C_1| < S$): $C_2 = C_1 \cup \{v_j\}$.
  3. `slideOutput i j` ($U \subseteq C_1 \land |C_1| \le S$): $C_2 = (C_1 \setminus \{u_i\}) \cup \{v_j\}$.
  4. `remove v` ($|C_1| \le S$): $C_2 = C_1 \setminus \{v\}$.
  5. `idle` ($|C_1| \le S$): $C_2 = C_1$.
- **Completion Conventions** (strictly separated):
  - **Visit-All** (`ValidKmmPebbling`): $\forall j,\; \exists t \in [0, T],\; v_j \in C_t$; $C_T$ arbitrary.
  - **Visit-All-Clean**: Visit-All and $C_T = \emptyset$.
  - **Coexist-All**: $W \subseteq C_T$.
  - **Coexist-All-Clean**: $C_T = W$.
- **Semantic Observables** (defined via state changes, **not** syntactic move tags):
  - $\psi(C) = |C \cap U|$ (`inputCount`), $\omega(C) = |C \cap W|$ (`outputCount`), $\Phi(C) = |C| = \psi(C) + \omega(C)$.
  - $I^+$ (`inputPlacements` / `recoverySteps`): $|\{t : \psi(C_t) < \psi(C_{t+1})\}|$.
  - $O_{\mathrm{tot}}$ (`omegaInc`): $|\{t : \omega(C_t) < \omega(C_{t+1})\}| = O^+ + \mathrm{Sl}$, where $\mathrm{Sl} = |\{t : \psi(C_{t+1}) < \psi(C_t) \land \omega(C_t) < \omega(C_{t+1})\}|$.
  - $T_{\mathrm{act}}$ (`activeSteps` after stuttering quotient): $|\{t : C_{t+1} \ne C_t\}| \le T$.
  - Extremal curves (guarded by $S \ge S_{\min}$): $T_G(S) := \min_P T(P)$, $R_G(S) := \min_P I^+(P)$, $P_G(S) := \min_P \mathrm{totalPlacements}(P)$.
  - Recomputation order parameter (guarded by $|U| \ge 1, S \ge S_{\min}$): $\rho_m(S) := (R_m(S) - m)/m$ on $K_{m,m}$, or $\rho_G(S) := (P_G(S) - |V|)/|V|$ on general DAGs.

> [!IMPORTANT]
> **Audit Finding on `KmmStep` Hidden No-Ops (`SeparatorRecomputation.lean:423–438`)**:
> `placeInput` omits `u_i ∉ C`, `placeOutput` omits `v_j ∉ C`, `remove` omits `v ∈ C`, and `slideOutput` omits `v_j ∉ C`. Thus **syntactic move-tag counting is broken** (it counts hidden idle/remove steps). All theorems below use **semantic** counters (`recoverySteps`, `omegaIncSet`, `slideSet`, `coupledActiveSteps`), which are strictly invariant under idle stuttering and hidden no-ops.

---

## 2. Exact `K_{m,m}` Counting Semantics Audit & Gap Resolution

### Why `3m - 1` vs `4m - 2` Occurred at `S = m` (Visit-All)
In [`SeparatorRecomputation.lean`](../../../Mathmatica/SeparatorRecomputation.lean), `k_mm_recomputation_lower_bound` proves $2m - 1 \le I^+$ (**exact**) and $3m - 1 \le T$ (**loose by $m - 1$ for $m \ge 2$**). The bound $3m - 1$ counts only $I^+ + O_{\mathrm{tot}} = (2m - 1) + m$ (`totalPlacements`, matching BFS `Place = 8` at $m = 3$), **omitting the $m - 1$ forced `remove` steps**: after each of the first $m - 1$ `slideOutput` moves, $|C| = m = S$ is full, so `placeInput` ($|C| < S$) is illegal until a `remove` frees a pebble.

Likewise, `k_mm_zero_recomp_at_m_plus_one` achieves $T = 3m$ at $S = m + 1$, which is **suboptimal by 2 steps** for $m \ge 2$: keeping $v_{m-2}$ pebbled and using one `slideOutput` for the final output $v_{m-1}$ achieves the exact optimum **$T_m(m+1) = 3m - 2$**, and $T_m(S) = 2m$ already saturates at **$S = 2m - 1$** (not $2m$).

### Track 1 (Exact BFS Enumeration) + Track 2 (Exact Coupled Conservation Proof)

Independent verification (`scratch/kmm_pareto_bfs.py`):
- **Symmetry-reduced `(a, b, v)` vs. full unreduced bitmask BFS**: `160 / 160` exact matches (with slides) and `160 / 160` (without slides) for $m = 0..3$, all 4 conventions.
- **Closed-form check ($m = 0..10$, all 4 conventions, both slide modes)**: `1056 / 1056` exact matches, **0 mismatches**.
- **Pareto alignment**: **0 time-vs-recomputation trade-offs** anywhere — every $T_{\min}$-optimal trace automatically achieves $I_{\min}$.

#### Exact Closed-Form Table (`m ≥ 1`; for `m = 0`, `T* = I* = 0` for all `S ≥ 0`; for `S < m`, all infeasible)

| Convention (With Slides `KmmStep`) | Feasibility | Exact $T_m(S) = T_{\mathrm{act}}^*(S)$ | Exact $I_{\min}(m,S)$ | $\rho_m(S)$ | Optimal `(in, pOut, sOut, rem)` |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **Visit-All** | $S \ge m$ | $4m - 2$ ($S = m$)<br>$\max(2m,\, 4m - 1 - S)$ ($S \ge m + 1$) | $2m - 1$ ($S = m$)<br>$m$ ($S \ge m + 1$) | $(m-1)/m$<br>$0$ | `(2m-1, 0, m, m-1)`<br>`(m, m-1, 1, max(0, 2m-1-S))` |
| **Visit-All-Clean** ($C_T = \emptyset$) | $S \ge m$ | $5m - 2$ ($S = m$)<br>$4m - 1$ ($S \ge m + 1$) | $2m - 1$ ($S = m$)<br>$m$ ($S \ge m + 1$) | $(m-1)/m$<br>$0$ | `(2m-1, 0, m, 2m-1)`<br>`(m, m-1, 1, 2m-1)` |
| **Coexist-All** ($W \subseteq C_T$) | **$S \ge 2m - 1$** | $2m$ | $m$ | $0$ | `(m, m-1, 1, 0)` |
| **Coexist-All-Clean** ($C_T = W$) | **$S \ge 2m - 1$** | $3m - 1$ | $m$ | $0$ | `(m, m-1, 1, m-1)` |

- **Without Slides**: `S = m` is **infeasible** for all 4 conventions; for Visit-All ($S \ge m + 1$), $T_m(S) = \max(2m, 4m - S)$ and $\rho_m(S) \equiv 0$; for Visit-All-Clean, $T_m(S) = 4m$; for Coexist-All / Clean, feasible iff $S \ge 2m$ ($T = 2m$ / $3m$). **Thus the $K_{m,m}$ recomputation transition exists strictly under `(Sliding, Visit-All*, m ≥ 2)`.**
- **Boundary Guards**: At $m = 1$, $\rho_1(1) = 0$ (no jump), `3m - 2 = 1` **fails** (true $T = 2$, handled cleanly by $\max(2m, 4m - 1 - S)$), and `Coexist-All` is feasible at $S = 2(1) - 1 = 1$.

### Track 2: Exact Coupled `(ψ, ω)` Conservation Identity (`theorem-ready`)
For any `CoupledSeparatorSystem` (extending `SeparatorSystem` with secondary potential $\omega$ changing by $\pm 1$, $\psi$-increases leaving $\omega$ unchanged, and no step decreasing both $\psi$ and $\omega$), telescoping $\psi$ and $\omega$ from $\psi(C_0) = \omega(C_0) = 0$ yields the **exact $\mathbb{N}$-valued, idle-invariant conservation identity**:

$$T_{\mathrm{act}} + \psi(C_T) + \omega(C_T) + \mathrm{Sl} = 2 I^+ + 2 O_{\mathrm{tot}}.$$

Combined with `recomputationLowerBound_of_separator` applied to `slideSet` ($I^+ \ge m + \mathrm{Sl} - 1$ when $\mathrm{Sl} \ge 1$) and the `lastOutStep` lemma (forcing $|C_{t^*}| \ge 2m - 1$ whenever $W \subseteq C_T$), this **single identity** proves every lower bound in the table above to the exact constant!

---

## 3. Phase-Transition & RG Composition Analysis (Track 3)

Define for any multi-output DAG $G$: feasibility $S_{\min}(G)$, zero-recomputation threshold $S_c(G)$, transition window $\Delta S(G) := S_c(G) - S_{\min}(G)$, order parameter $\rho_G(S) := (P_G(S) - |V|)/|V|$, and discrete susceptibility $\chi_G(S) := \rho_G(S) - \rho_G(S+1)$.

### Decisive Negative Result: Serial & Tree Stacking of $K_{m,m}$ Collapse the Transition
- **Serial stacking $K_{m,m}^{(L)}$ ($L \ge 2, m \ge 2$)**: **$\Delta S$ collapses from $1$ to $0$** (`rg_stacking_check.py` + exact proof). To pebble any vertex in layer 2, all $m$ vertices of layer 1 must coexist simultaneously, forcing $S_{\min}(K_{m,m}^{(L)}) = 2m - 1$. At $S = 2m - 1$, a layer-by-layer sweep with slides computes every vertex **once**: $S_c = S_{\min} = 2m - 1$, $\rho \equiv 0$, $T_{\mathrm{steps}}(m, L, 2m - 1) = 2Lm - L + 1$.
- **Binary tree of $K_{m,m}$ (`BinTree(m, h)`, $h \ge 2$)**: Likewise collapses to $\Delta S = 0, \rho \equiv 0$.
- **Parallel shared-input $K_{m,km}$** & **$K_{2,2}^{(L)}$ + skip**: Persist at fixed width $\Delta S = 1$ (no broadening).

### Which RG Operators Genuinely Broaden $\Delta S \to \infty$?
1. **Shuffle-Coupled Parallel $K_{2,2}$ = Butterfly `FFT_k`** ($|V| = (k+1)2^k$, base `FFT_1 = K_{2,2}`):
   - $S_{\min}(\mathrm{FFT}_k) = k + 1$ (exact), $S_c(\mathrm{FFT}_k) \le 2^k + 1$ (exact for $k = 1, 2$: `3, 5`), $\Delta S = \Theta(2^k)$.
   - Exact BFS on `FFT_2`: $S \in \{3, 4, 5\} \implies \mathrm{recomp} = 4, 2, 0$; $P(\mathrm{FFT}_k, k+1) \le 4^k$ (exact $16$ at $k=2$).
2. **Bit-Reversal $B_k$** ($N = 2^k, |V| = 2N$, single sink):
   - $S_{\min}(B_k) = 2$ (exact), $S_c(B_k) \le 2^{k-1} + 1$ (exact for $k=2,3$: `3, 5`), $\Delta S = 2^{k-1} - 1$.
   - **Exact closed form at $S = 2$**: $P(B_k, 2) = \frac{3}{8} 4^k + \frac{5}{4} 2^k$, $\rho(B_k, 2) = \frac{3}{16} 2^k - \frac{3}{8} \to \infty$.

> [!NOTE]
> **Critical-Exponent Discipline**: When $\Delta S = 1$, $\chi_G$ is a single Kronecker delta (no critical exponent). When $\Delta S \to \infty$ (`FFT_k`, `B_k`), $\rho \sim C/S$ and $\chi \sim C/S^2$ form a smooth algebraic $1/S$ time–space tradeoff crossover, **not** an Ising or Feigenbaum critical point.

---

## 4. Cleanest Hard-Graph Family with $\rho \to \infty$: Reversed-Chain `R_rev(N)` (Track 5)

Exhaustive BFS (`scratch/hard_graph_bfs.py`) tested four finite families (all max in-degree $2$):
- **Negative controls (killed)**: Naive stacked pyramids (`SP_h`) and pyramid-with-reversed-spine (`PR_h`) have **$\rho = 0$ at $S_{\min} = h + 1$** (both slide & no-slide) because the left spine / extreme leaves fit within $h + 1$ pebbles.
- **Winner for Lean formalization**: **Reversed-Chain / Adjoint Checkpointing DAG `R_rev(N)`** (`Fin N ⊕ Fin N`, $|V| = 2N$, $N \ge 2$):
  - Edges: $x_{i-1} \to x_i$, $y_{j-1} \to y_j$, and reversed cross-edges $x_{N-1-j} \to y_j$; single sink $y_{N-1}$.
  - $S_{\min} = 2$ (slide) / $3$ (no-slide); $S_c = N$ (slide) / $N + 1$ (no-slide); $\Delta S = N - 2 \to \infty$.
  - **Self-contained tight `SeparatorSystem` theorem at $S_{\min}$** (using truncated potentials $\psi_k(C) = \max(\{i+1 : i \le k, x_i \in C\} \cup \{0\})$ on disjoint intervals $[t_j, t_{j+1})$):
    $$P(R_{\mathrm{rev}}(N), 2) = 2N + \frac{(N-1)(N-2)}{2}, \qquad \rho(R_{\mathrm{rev}}(N), 2) = \frac{(N-1)(N-2)}{4N} \to \infty$$
    (identical formula for no-slide at $S = 3$!).
  - **Exact general-$S$ binomial-checkpointing recurrence**: $P(R_{\mathrm{rev}}(N), S) = N + T_{\mathrm{top}}(N, S)$ matches **31 / 31** exact BFS entries ($N = 2..9$) with 0 mismatches.

---

## 5. Conditional Simulation to Algorithms & Obstructions (Track 4)

### Generic `c`-Increment Micro-Step Simulation Lemma (`theorem-ready`)
Any `BoundedIncSystem Q c` ($\psi(q_2) \le \psi(q_1) + c$) embeds into `SeparatorSystem (Q × ℕ)` by subdividing each macro-step into $c$ micro-steps:
- **Space overhead**: $1\times$ (exact).
- **Potential $\psi$ & drop preservation**: $1\times$ at all macro-boundaries (exact).
- **Recovery distortion**: exact $1/c$ with zero rounding loss: $m + (k - 1)\cdot\mathrm{drop} \le c \cdot \mathrm{macroRecoverySteps}$ and $m + (k - 1)\cdot\mathrm{drop} \le c \cdot (T - k)$.

### Instantiation: `BoundedHyperRes m S c` on `pebKmmCNF m` (`DAGResolution.lean`)
For unit-resulting simultaneous-premise hyper-resolution with clause memory $|M| \le S$ and batch-load bound $c \ge 1$ on `pebKmmCNF m`:
- At $S = m$: $2m - 1 \le c \cdot \mathrm{macroRecoverySteps}(P)$ and $m + \lceil (2m - 1)/c \rceil \le P.\mathrm{steps}$.
- At $S = m + 1$: zero recomputation ($\lceil m/c \rceil$ batch loads).

### Three Explicit Obstructions (Why Restrictions Cannot Be Dropped)
1. **Unrestricted Binary Resolution (`DAGResolution.IsResolvent`) on `pebKmmCNF m`**: Succeeds at **clause space $S = 3 < m$** for all $m \ge 4$, because width-$m$ intermediate clauses act as bit-vector accumulators packing $|I|$ inputs into 1 clause slot.
2. **`GF(2)` Gaussian Elimination on Tseitin**: Collapses the exponential CNF frontier to $\le |V|$ linear equations (`tseitin_f2_zero_blowup` in `TseitinExpander.lean`), breaking non-cancelling `step_inc_le_one`.
3. **Naive Bounded-Cache Fixed-Order DPLL**: Evaluates one branch at a time (no simultaneous-residence crossing) and optional caching allows `drop = 0` on cache misses; requires mandatory-eviction or bottom-up simultaneous-join restrictions.

---

## 6. Red-Team Audit Matrix, Kill-List & 5-Criteria Ranking (Track 6)

### Red-Team Matrix Summary (`scratch/redteam_audit.py`)

| Perturbation / Attack | Target | Verdict | Key Finding |
| :--- | :--- | :---: | :--- |
| Idle stuttering ($C \to C$) | Single-trace `P.steps` / `recoverySteps` / Extremal $T_G(S)$ | **FAIL / PASS / PASS** | Use `coupledActiveSteps` or extremal $\min$. |
| Hidden no-ops in `KmmStep` | Syntactic move counters | **FAIL (BUG)** | Missing `∉ C`/`∈ C` preconditions; use semantic counters. |
| State duplication ($q \to q_a, q_b$) | $T_G(S), R_G(S), \rho_G(S), S_c(G)$ | **PASS (`1.00×`)** | Verified on $K_{2,2}$ (vs `2.82×` failure for Markov conductance). |
| All-edge subdivision $K_{m,m}^{(\ell)}$ | $S_{\min}$ / $(S_c, \rho, T)$ | **PASS / AMPLIFIED** | $S_{\min}=m$ invariant; $S_c: m+1\to 2m$, $\rho(2): 0.5 \to 1.0$. |
| `Coexist-All` or `No-Sliding` | $K_{m,m}$ $S=m$ transition | **FAIL (VANISHES)** | Must explicitly fix `(Sliding, Visit-All*, m ≥ 2)`. |
| Black-White pebbling (nondet.) | $2m-1$ black input barrier | **FAIL** | White-pebble sliding drops black input placements to $m - 1$. |
| Pre-pebbling 1 vertex | $S=m$ barrier ($m=3$) | **PASS (ROBUST)** | Additive $-1$ shift only; $\Theta(m)$ barrier survives. |

**Kill-List (Excluded Immediately)**: (1) Ordinary Markov conductance; (2) single-trace `P.steps`; (3) syntactic `KmmStep` move counters; (4) unqualified edge-subdivision invariance of $S_c, \rho, T$; (5) serial/tree $K_{m,m}$ stacking as a broadening RG operator; (6) naive stacked pyramids `SP_h`/`PR_h`; (7) Ising/Feigenbaum critical-exponent analogies.

### 5-Criteria Track Ranking (1 = lowest, 5 = highest)

| Track / Construction | Exactness | Red-Team Resistance | Lean Formalizability | Recursive Composability | Algorithm Transfer | Total |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **Track 2 (`CoupledSeparatorSystem` + `K_{m,m}`)** | 5 | 5 | 5 | 4 | 4 | **23/25** |
| **Track 5 (`R_rev(N)` + `SeparatorSystem` at $S=2$)** | 5 | 5 | 5 | 4 | 3 | **22/25** |
| **Track 4 (`BoundedIncSystem` + `BoundedHyperRes`)** | 5 | 4 | 5 | 3 | 5 | **22/25** |
| **Track 3 (`FFT_k` / `B_k` RG; `K_{m,m}^{(L)}` collapse)** | 4 | 4 | 3 | 5 | 3 | **19/25** |
| *Markov Conductance / Naive Stacked Pyramids* | *1* | *1* | *—* | *1* | *1* | **KILLED** |

---

## 7. Six-Tier Epistemic Classification

- **Machine-Verified** (already 0-`sorry` in [`SeparatorRecomputation.lean`](../../../Mathmatica/SeparatorRecomputation.lean) & [`TseitinExpander.lean`](../../../Mathmatica/TseitinExpander.lean)): `recomputationLowerBound_of_separator`, $2m - 1 \le I^+$ at $S = m$, zero-recomp upper bounds at $S = m + 1, 2m$, and `tseitin_f2_zero_blowup`.
- **Experimentally Exact** (0 mismatches in `scratch/*.py`): `160/160` symmetry-vs-full BFS & `1056/1056` closed-form checks on $K_{m,m}$ ($m = 0..10$); `31/31` BFS matches on `R_rev(N)` ($N = 2..9$); exact BFS on $K_{m,m}^{(L)}$, `FFT_{1,2}`, `B_{2,3}`, `SP_h`, `PR_h`, and `1.00×` state-duplication check.
- **Theorem-Ready** (complete airtight proofs, ready for Lean 4):
  1. `CoupledSeparatorSystem`, `coupled_conservation_eq`, and exact $K_{m,m}$ Pareto curves across all 4 conventions and all $S$.
  2. `BoundedIncSystem → SeparatorSystem` ($1/c$ exact recovery distortion) + `BoundedHyperRes` theorem on `pebKmmCNF m` + $S = 3$ binary Resolution counterexample.
  3. Exact `R_rev(N)` tight bound $P(R_{\mathrm{rev}}(N), 2) = 2N + (N-1)(N-2)/2$ ($\rho \to \infty$) and $K_{m,m}^{(L)}$ collapse ($\Delta S = 0$ for $L \ge 2$).
- **Conditional**: Transferring separator-recovery bounds to SAT/proof systems requires simultaneous-premise / non-cancelling hypotheses (`BoundedHyperRes`); dropping them hits the $S = 3$ binary-Resolution and `GF(2)` obstructions.
- **Conjectural**: Exact lower bound $P(R_{\mathrm{rev}}(N), S) \ge N + T_{\mathrm{top}}(N, S)$ for arbitrary fixed $S \ge 3$; exact $S_c(\mathrm{FFT}_k) = 2^k + 1$ and $S_c(B_k) = 2^{k-1} + 1$ for all $k \ge 3$.
- **False (Explicitly Refuted)**: Serial/tree $K_{m,m}$ stacking broadens $\Delta S$; `3m - 1` is tight for $T_m(m)$; `3m` is optimal at $S = m + 1$; Ising/Feigenbaum exponents govern $\rho_G(S)$; general DPLL/CDCL or `P ≠ NP` follows from these pebbling bounds.

---

## 8. Two Selected Lean 4 Prototypes & SubAgent Implementation Plan

Target theorem chain: `CoupledSeparatorSystem` $\implies$ exact $K_{m,m}$ Pareto curve $\implies$ conditional algorithmic simulation with exact $1/c$ distortion & explicit obstruction.

### Prototype (A): `Mathmatica/KmmExactPareto.lean` (Exact $K_{m,m}$ Pareto Theorem)
- Formalizes `CoupledSeparatorSystem`, `coupled_conservation_eq`, `coupledSeparatorLowerBound`, and **both matching lower bounds and constructive optimal traces** for all 4 completion conventions across all $S \in \mathbb{N}$ (with $m = 0, 1$ guards):
  ```lean
  theorem coupled_conservation_eq {Q : Type*} (Sys : CoupledSeparatorSystem Q) {T : ℕ}
      (tr : Fin (T + 1) → Q) (hstep : ∀ t : Fin T, Sys.Step (tr t.castSucc) (tr t.succ))
      (hψ0 : Sys.ψ (tr 0) = 0) (hω0 : Sys.ω (tr 0) = 0) :
      coupledActiveSteps Sys tr + Sys.ψ (tr ⟨T, Nat.lt_succ_self T⟩) +
        Sys.ω (tr ⟨T, Nat.lt_succ_self T⟩) + (slideSet Sys tr).card =
      2 * recoverySteps Sys.toSeparatorSystem tr + 2 * (omegaIncSet Sys tr).card

  theorem k_mm_visitAll_exact_lower_bound {m S : ℕ} (hm : 1 ≤ m) (hS : m ≤ S)
      (P : ValidKmmPebbling m S) :
      (S = m → 2 * m - 1 ≤ inputPlacements P ∧ 4 * m - 2 ≤ activeSteps P.trace) ∧
      (m < S → m ≤ inputPlacements P ∧ max (2 * m) (4 * m - 1 - S) ≤ activeSteps P.trace)

  theorem k_mm_visitAll_optimal_upper_bound {m S : ℕ} (hm : 1 ≤ m) (hS : m ≤ S) :
      (S = m → ∃ P : ValidKmmPebbling m S, inputPlacements P = 2 * m - 1 ∧ P.steps = 4 * m - 2) ∧
      (m < S → ∃ P : ValidKmmPebbling m S, inputPlacements P = m ∧ P.steps = max (2 * m) (4 * m - 1 - S))

  theorem k_mm_coexistAll_infeasible {m S : ℕ} (hm : 1 ≤ m) (hS : S < 2 * m - 1) :
      ¬ ∃ P : ValidKmmPebbling m S, outputNodes m ⊆ P.trace ⟨P.steps, Nat.lt_succ_self _⟩
  ```
  *(Plus exact matching lower + upper bounds for `Visit-All-Clean` and `Coexist-All-Clean`.)*

### Prototype (B): `Mathmatica/HyperResSimulation.lean` (Conditional Simulation + Explicit Obstruction)
*(Alternative swap on request: `Mathmatica/ReversedChainRecomp.lean` proving `min_placements(R_rev(N), 2) = 2N + (N-1)(N-2)/2` and `ρ → ∞` if you prefer recursive/hard-graph scaling before algorithmic simulation.)*
- Formalizes `BoundedIncSystem`, `microSystem` trace subdivision, `pebKmmCNF m` (importing `Mathmatica/DAGResolution.lean`), `BoundedHyperRes m S c`, the sharp phase-transition lower/upper bounds, and the $S = 3$ binary-Resolution counterexample witness:
  ```lean
  theorem boundedInc_recomputation_lower_bound {Q : Type*} {c : ℕ} (hc : 1 ≤ c)
      (B : BoundedIncSystem Q c) {T : ℕ} (tr : Fin (T + 1) → Q)
      (hstep : ∀ t : Fin T, B.Step (tr t.castSucc) (tr t.succ))
      {m k drop : ℕ} (hk : 1 ≤ k) (hdrop : drop ≤ m) (hinit : B.ψ (tr 0) = 0)
      (cross : Fin k → Fin T) (hmono : StrictMono cross)
      (hfull : ∀ j, m ≤ B.ψ (tr (cross j).castSucc))
      (hdrop_after : ∀ j, B.ψ (tr (cross j).succ) ≤ m - drop) :
      m + (k - 1) * drop ≤ c * macroRecoverySteps B tr ∧
      m + (k - 1) * drop ≤ c * (T - k)

  theorem hyperRes_kmm_recomputation_lower_bound {m c : ℕ} (hm : 1 ≤ m) (hc : 1 ≤ c)
      (P : ValidHyperRes m m c) :
      2 * m - 1 ≤ c * macroRecoverySteps (hyperResBoundedInc m m c) P.trace ∧
      2 * m - 1 ≤ c * (P.steps - m)
  ```

### Proposed SubAgent Allocation Upon Approval
1. **Impl SubAgent A**: Implement & compile `Mathmatica/KmmExactPareto.lean` (0 `sorry`, 0 warnings, `Woomou` author header).
2. **Impl SubAgent B**: Implement & compile `Mathmatica/HyperResSimulation.lean` (or `ReversedChainRecomp.lean` if swapped).
3. **Red-Team SubAgent A & B** (independent, launched after compilation): Audit `#print axioms`, check hidden no-ops, boundary cases ($m = 0, 1, 2$), non-vacuousness of hypotheses, and docstring epistemic tags before committing and pushing to `origin/main`.
