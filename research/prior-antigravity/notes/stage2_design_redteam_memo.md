# Stage 2 Design & Independent Red-Team Verdict: Basis-Relative Elimination & Recovery Transfer

> **Hard Non-Triviality Verdict**: **CONJECTURE 2 (AS ORIGINALLY FORMULATED) TRIGGERS THE KILL CRITERION — DO NOT FORMALIZE AS-IS.**  
> Integrating 2 independent Theorem Designers and 2 independent Red-Team Auditors (no Lean code written). Three specific claims are **KILLED**, one unified exact-elimination architecture survives with narrow scope, and **one genuinely new theory reformulation** (Hybrid-Basis $\kappa_r$: `CNF + bounded F2`) emerges as the only path that cannot be reduced to BSW, treewidth, pebbling, or linear algebra alone.

---

## 1. Candidate Objects, Quantifiers & Simulation Maps (Designers A & B)

### A. Basis-Relative Semantic Projection Cover Number $\kappa_{\mathcal{B}}(\Phi, U)$ (Designer A)
For a finite constraint system $\Phi = \{C_i\}_{i \in I}$ over variables $X$, a cut $U \subseteq I$ with boundary $\partial U = \mathrm{vars}(\Phi_U) \cap \mathrm{vars}(\Phi_{I \setminus U})$, and any restriction-closed atomic constraint basis $\mathcal{B}(Y) \subseteq 2^{\{0,1\}^Y}$:
$$\Pi_{\partial U}(\Phi_U) := \left\{\tau \in \{0,1\}^{\partial U} : \exists \sigma \in \{0,1\}^{X_{\mathrm{int}}(U)},\ (\tau \cup \sigma) \models \Phi_U\right\},$$
$$\kappa_{\mathcal{B}}(\Phi, U) := \min \left\{|\Psi| : \Psi \subseteq \mathcal{B}(\partial U),\ \mathrm{Mod}_{\partial U}(\Psi) = \Pi_{\partial U}(\Phi_U)\right\}.$$

Evaluated on **Tseitin expanders** $T(G_n, \chi)$ (bounded degree $\le \Delta$, $(c_{\mathrm{exp}}/q)$-edge expander, odd total charge, balanced connected cut $\frac{n}{3} \le |U| \le \frac{2n}{3}$):
- **$\mathcal{B}_{\mathrm{CNF}}$ (clauses)** and **$\mathcal{B}_{\mathrm{HRes}(c)}$**: $\kappa_{\mathcal{B}} = 2^{|\partial U|-1} \ge 2^{\frac{c_{\mathrm{exp}}}{3q}n - 1}$.
- **$\mathcal{B}_{\mathrm{CP}}$ (linear inequalities without extension variables)**: $\kappa_{\mathcal{B}_{\mathrm{CP}}} = 2^{|\partial U|-1}$ (no halfspace cuts off two wrong-parity points).
- **$\mathcal{B}_{\mathbb{F}_2}$ (affine $\mathbb{F}_2$ equations)**: $\kappa_{\mathcal{B}_{\mathbb{F}_2}} = 1$.

**Exact-Elimination Theorem (Designer A)**: For any exact variable-elimination dynamics `ElimDynamics` along any ordering $\pi$ whose component $C^*$ at step $t^*$ is projection-cylindrical (true for every connected component in $T(G_n,\chi)$),
$$\max_t |F_t| \ge \kappa_{\mathcal{B}}(\Phi, C^*),$$
yielding $2^{\Omega(n)}$ directly for exact $\mathcal{B}_{\mathrm{CNF}}$ and $\mathcal{B}_{\mathrm{CP}}$ elimination vs. $|F_t| \le n$ for $1$-$\kappa$-optimal $\mathcal{B}_{\mathbb{F}_2}$ Gaussian elimination.

### B. Exact `c`-Hyper-Resolution Simulation Map & Distortion Table (Designers A & B, Red-Team B)

| Simulation Map | Space Distortion | Width Distortion | Time / Size Distortion | Notes |
|---|---|---|---|---|
| `c-HyperRes` $\to$ `BinaryRes` | **$+1$ clause** ($S+1$) | **$\min(w+c-1,\; 2w-1)$** | **$c\times$** ($c \cdot T$) | Sharp (even for unbounded arity, $w \le 2w-1$) |
| `BinaryRes` $\to$ `c-HyperRes` (fixed $S$) | **Unbounded $\Theta(m)$** | — | — | Broken on `pebKmmCNF` ($S=3$ vs. $S \ge m$) |
| `DAG BinaryRes` $\to$ `Tree DPLL` | — | — | **Exponential $2^{\Omega(n/\log n)}$** | BIW (2004) pebbling separation |
| `BinaryRes` on `peb(R_rev(N))` vs. Black Pebbling | **Unbounded $\Theta(N)$** | — | **Quadratic $\Theta(N)$** | Bidirectional collapse ($S\le 4, T=3N-1$ vs. $\Omega(N^2)$) |

---

## 2. Three Decisive Kills from the Red-Team Audit (Auditors A & B, Designer B)

### Kill 1 — `peb(R_rev(N))` Collapses in Binary Resolution & `c`-Hyper-Resolution (Even Under `XOR` Lifting!)
Because $\mathrm{Peb}(R_{\mathrm{rev}}(N))$ is a 3-Horn-CNF, maintaining the 2-clause invariant $\{\{+x_k\}, \{-y_{N-1-k}\}\}$ yields an explicit refutation in **clause space $S \le 4$, width $w \le 3$, and $T = 3N - 1 = O(N)$ steps** (simulating black–white pebbling). Even Ben-Sasson–Nordström `XOR` lifting $\mathrm{Peb}(R_{\mathrm{rev}}(N))[\oplus_2]$ collapses to $S = O(1), T = O(N)$ because $R_{\mathrm{rev}}(N)$ has an $O(1)$-space, $O(N)$-time black–white pebbling.  
**Consequence**: `peb(R_rev(N))` is **KILLED** as a cross-model Binary Resolution benchmark.

### Kill 2 — `SeparatorRecomputation` / `BoundedIncSystem` Cannot Drive DAG Resolution on Tseitin
On $T(G_n, \chi)$, a single binary Resolution step jumps clause width $w \to 2w - 2$ (breaking `step_inc_le` by $\Omega(V)$) and doubles BSW subadditive measure $\mu$ from $V/3$ to $2V/3$, while DAG Resolution never deletes clauses (`drop = 0`). Thus `BoundedIncSystem` does **not** transfer to DAG Resolution size/space on Tseitin.

### Kill 3 — Pure-Basis $\kappa_{\mathcal{B}}$ Triggers the Non-Triviality Kill Criterion for General Refutations
1. **Known single-basis quantities**: Individually, $\kappa_{\mathcal{B}_{\mathrm{CNF}}}$ is prime-implicate cover size, $\kappa_{\mathcal{B}_{\mathbb{F}_2}}$ is affine codimension, and $\kappa_{\mathcal{B}_{\mathrm{CP}}}$ is halfspace-cover size.
2. **Falls back on BSW for DAG refutations**: While $\kappa_{\mathcal{B}}$ genuinely unifies *exact variable elimination* (and improves on basis-blind treewidth/branchwidth by separating $\mathcal{B}_{\mathrm{CNF}}/\mathcal{B}_{\mathrm{CP}}$ from $\mathcal{B}_{\mathbb{F}_2}$), for **general DAG Resolution / CDCL** (clauses mixing internal and boundary variables) Designer A's Part 3 still falls back on **BSW width–size + Atserias–Dalmau**.
3. **Counterexamples breaking naive $\kappa_{\mathcal{B}}$**:
   - **Extended Resolution (`ER`)**: Operates strictly inside CNF syntax + binary Resolution yet refutes $T(G_n, \chi)$ in $O(V^3)$ size via extension clauses $z \leftrightarrow (a \oplus b)$. Any syntactic-only $\kappa_{\mathrm{CNF}}$ is **falsified** unless extension variables are explicitly forbidden.
   - **Pigeonhole Principle (`PHP`)** & **Random 3-SAT**: `PHP` is hard in both CNF and $\mathbb{F}_2$-PC yet polynomial in Cutting Planes; Random 3-SAT is hard in all three — killing any binary `CNF vs. F2` dichotomy.

---

## 3. What $\kappa_{\mathcal{B}}$ Measures vs. Existing Invariants (Blunt Summary)

| Existing Invariant | Basis-Sensitive? | Direct Exact-Elim Bound? | Bounds General DAG Refutations? | Relationship to $\kappa_{\mathcal{B}}$ |
|---|:---:|:---:|:---:|---|
| **Treewidth / Branchwidth** | No ($\Theta(n)$ on Tseitin) | Only CNF/tabular | Via BSW/AD | $\kappa_{\mathcal{B}}$ strictly refines it across bases ($\mathcal{B}_{\mathrm{CNF}}, \mathcal{B}_{\mathrm{CP}}$ vs. $\mathcal{B}_{\mathbb{F}_2}$). |
| **BSW Width / Atserias–Dalmau Space** | CNF only | Indirect (width$\to$size) | **Yes** | $\kappa_{\mathcal{B}}$ does **NOT** replace BSW/AD for general DAG refutations. |
| **Black / BW Pebbling** | Fixed DAG only | Pebbling only | Only on lifted $BW$-hard DAGs | Orthogonal; `R_rev(N)` fails BW-pebbling. |
| **Prime Implicate / Affine Codimension** | Basis-specific | **Yes** | No | $\kappa_{\mathcal{B}}$ is their common semantic abstraction (fixed-variable, no extension vars). |

---

## 4. Decision: Do NOT Formalize Conjecture 2 As-Is — Choose Between Two Surviving Forks

Because the original pure-basis Conjecture 2 **did not** survive the Hard Non-Triviality Kill Criterion as a general proof-complexity breakthrough, **I am NOT requesting Proceed to formalize it as-is.** Instead, two honest forks survive:

1. **Fork 1 — Genuinely New Theory Target (Paper Design First, NO Lean yet): Hybrid-Basis $\kappa_r(\Phi, U)$**
   - Reformulate $\kappa_{\mathcal{B}}$ around a **mixed proof system**: Resolution augmented with a **bounded budget of $r$ $\mathbb{F}_2$-linear equations** (or bounded-width $\mathrm{Res}(\oplus)$) on a **coupled linear + nonlinear** formula (e.g., Tseitin coupled with threshold/3-SAT gadgets).
   - Define $\kappa_r(\Phi, U)$ as the minimum CNF cover size of $\Pi_{\partial U}(\Phi_U)$ **modulo an $r$-dimensional $\mathbb{F}_2$-affine subspace**.
   - **Why it is genuinely non-trivial**: Neither BSW alone nor $\mathbb{F}_2$ linear algebra alone bounds $\kappa_r$; a quantitative degradation theorem in $r$ genuinely measures the interaction between Boolean and algebraic closure.

2. **Fork 2 — Honest Scope-Narrowed Formalization Package (ITP/CPP Track, Not a New Theory Breakthrough)**
   - Explicitly scope the claim to **fixed-variable exact elimination dynamics** + **sharp `c`-Hyper-Res simulation**, and formalize one cohesive, axiom-free Lean 4 package:
     - Explicit finite expander graph witness (closing the abstract `IsEdgeExpander` gap in `TseitinExpander.lean`),
     - Unified `κ_B` exact-elimination theorem separating $\mathcal{B}_{\mathrm{CNF}}$ & $\mathcal{B}_{\mathrm{CP}}$ ($2^{\Omega(n)}$) from $\mathcal{B}_{\mathbb{F}_2}$ ($1$) on the same Tseitin expander,
     - Sharp `c-HyperRes → BinaryRes` simulation (`S+1`, `min(w+c-1, 2w-1)`, `c·T`) + the `peb(R_rev(N))` bidirectional collapse theorem (`S ≤ 4, T = 3N - 1`).

Please indicate whether you want to pursue **Fork 1** (new paper-first design on Hybrid-Basis $\kappa_r$), **Fork 2** (scope-narrowed ITP/CPP formalization package), or **halt / pivot** to a different direction.
