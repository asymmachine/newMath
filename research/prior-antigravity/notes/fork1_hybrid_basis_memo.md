# Fork 1 Verdict Memo: Hybrid-Basis Projection Cover $\kappa_r$ (`CNF + Budget-r F2`)

> **Status**: Fork 1 paper design, exact small-instance computation (`scratch/hybrid_kappa_r.py`), and independent Red-Team audit complete (**zero Lean code written**).  
> **Verdict**: **NARROW BUT GENUINELY NON-TRIVIAL — SURVIVES FOR STAGE 3 FORMALIZATION** (as a cohesive, barrier-respecting exact-elimination & hybrid-cover theorem package; explicitly **not** claiming general DAG $\mathrm{Res}(\oplus)$ lower bounds).

---

## 1. Two Exact Hybrid-Basis Invariants (No Piecewise Case-Splits)

For a Boolean relation $R \subseteq \{0,1\}^k$ and an $\mathbb{F}_2$-budget $r \in \mathbb{N}$:

1. **Conjunctive $\mathbb{F}_2$-Budget ($\kappa_r^{\mathrm{conj}}(R)$)** — models `CNF + ≤ r Gaussian equations`:
   $$\kappa_r^{\mathrm{conj}}(R) := \min \left\{ |\Psi| : \Psi \subseteq \mathcal{B}_{\mathrm{CNF}}(k),\ \exists H \subseteq \{0,1\}^k \text{ affine of } \mathrm{codim}(H) \le r,\ R = H \cap \mathrm{Mod}(\Psi) \right\}.$$
   *(Geometrically: cover $R^c$ using $\le r$ codimension-1 affine hyperplanes in $\mathrm{Ann}(R)$ plus $|\Psi|$ subcubes.)*
2. **Disjunctive Linear-Clause Budget ($\kappa_r^{\mathrm{lin}}(R)$)** — models `CNF + ≤ r Res(⊕) linear clauses`:
   $$\kappa_r^{\mathrm{lin}}(R) := \min \left\{ |\Psi_{\mathrm{CNF}}| : \exists \Psi_\oplus \text{ of } \le r \text{ linear clauses } \bigvee_j (\langle a_j, x\rangle = b_j),\ R = \mathrm{Mod}(\Psi_{\mathrm{CNF}} \cup \Psi_\oplus) \right\}.$$
   *(Geometrically: cover $R^c$ using $\le r$ arbitrary-codimension affine subspaces plus $|\Psi_{\mathrm{CNF}}|$ subcubes.)*

Always $\kappa_r^{\mathrm{lin}}(R) \le \kappa_r^{\mathrm{conj}}(R)$. Crucially, whenever $R$ is affinely spanning ($\mathrm{Ann}(R) = \{(0,0)\}$), $\kappa_r^{\mathrm{conj}}(R) = \kappa_0(R)$ is **completely flat**, whereas $\kappa_r^{\mathrm{lin}}(R)$ remains non-trivial.

---

## 2. Three Surviving Theorems (All Elementary, Exact & Lean-Ready)

### Theorem A — Dual-Distance XOR-Budget Plateau for $\kappa_r^{\mathrm{conj}}$ (SubAgent 4, Red-Team)
*For any linear error-correcting code $R = \ker(A) \subseteq \mathbb{F}_2^k$ of codimension $m = \mathrm{rank}(A)$ and dual distance $d_{\min} = \min_{0 \neq w \in \mathrm{rowspace}(A)} \mathrm{wt}(w)$:*
$$\kappa_r^{\mathrm{conj}}(R) \ge \left(1 - 2^{-(m - r)}\right) 2^{d_{\min}} \ge 2^{d_{\min}-1} \quad (\forall\, 0 \le r < m), \qquad \kappa_m^{\mathrm{conj}}(R) = 0.$$
*Proof mechanism*: 10-line **Singleton bound** on the subcode $V = C^\perp \cap \mathbb{F}_2^{S_i}$ supported on any valid CNF clause's scope $S_i$, bounding $|F_i \cap H| \le 2^{k-r-d_{\min}}$. Shows an exact **exponential plateau-and-cliff** phase transition at $r = m$.

### Theorem B — Product Budget-Allocation Theorem for $\kappa_r^{\mathrm{lin}}$ (SubAgent 1)
*Let $R = \prod_{i=1}^s R_i \subseteq \{0,1\}^{\sum k_i}$ where $\emptyset \neq R_i \subsetneq \{0,1\}^{k_i}$ are ordered with $\kappa_0(R_1) \ge \dots \ge \kappa_0(R_s)$. For every $0 \le r \le s$:*
$$\sum_{i=r+1}^s \kappa_0(R_i) \;\le\; \kappa_r^{\mathrm{lin}}\!\left(\prod_{i=1}^s R_i\right) \;\le\; \min_{r_1+\dots+r_s \le r} \sum_{i=1}^s \kappa_{r_i}^{\mathrm{lin}}(R_i).$$
- **Proof mechanism** (4 steps): Subcube factor-localization $\to$ block weakening $\to$ affine witness embedding $\phi : \mathbb{F}_2^J \to \{0,1\}^{\sum k_i}$ $\to$ **$\mathbb{F}_2$ rank-nullity blocking** ($r$ arbitrary linear clauses cannot block $> r$ uncovered factors, even with arbitrary non-block-aligned linear combinations).
- **Exact smooth $r$-staircase on coupled nonlinear–linear products**:
  - On parity products $R_{m,d} = \oplus_d^m$: $\kappa_r^{\mathrm{lin}} = \kappa_r^{\mathrm{conj}} = \max(0, m - r) 2^{d-1}$.
  - On $s$-fold parity-lifted disjunctions $R_{s,w,d}^{\mathrm{CNF}\circ\oplus} = \prod_{i=1}^s (\mathrm{OR}_w \circ \oplus_d)$ ($w \ge 2$):
    - Pure CNF ($r=0$): $s \cdot 2^{w(d-1)}$.
    - Conjunctive $\mathbb{F}_2$ Gauss ($\kappa_r^{\mathrm{conj}}$): **flat** at $s \cdot 2^{w(d-1)}$ for all $r$ ($\mathrm{Ann}(R) = \{0\}$).
    - Linear-clause hybrid ($\kappa_r^{\mathrm{lin}}$): **exact smooth staircase $\max(0, s - r) \cdot 2^{w(d-1)}$** — separating $\kappa_r^{\mathrm{lin}}$ strictly from *both* BSW ($r=0$) and conjunctive $\mathbb{F}_2$ linear algebra!

### Theorem C — Hybrid `ElimDynamics_r` Lower Bound (SubAgent 2)
*For any fixed-variable hybrid elimination solver (CryptoMiniSat-style XOR-aware elimination) maintaining state $(E_t, H_t, F_t)$ with $|H_t| \le r$ $\mathbb{F}_2$-equations and exact projection semantics $\mathrm{Mod}(H_t) \cap \mathrm{Mod}(F_t) = \exists_{E_t}\mathrm{Mod}(\Phi)$: at any pre-collapse step $t^*$ with a non-empty projection-cylindrical component $C^*$,*
$$|F_{t^*}| \ge \kappa_r^{\mathrm{conj}}(\Phi, C^*).$$
*(Directly generalizes `BasisDynamics.lean` from pure `cnfBasis` ($r=0$) and `f2Basis` ($r=\infty$) to arbitrary budget $r$.)*

---

## 3. Exact Small-Instance Verification & Surprising Discoveries (SubAgent 3)

Exhaustive RREF-subspace + exact prime-implicate set cover (`scratch/hybrid_kappa_r.py`, 100% truth-table verified):

| Relation $R$ | $k$ | $d_{\mathrm{ann}}$ | $\kappa_0^{\mathrm{conj}}$ | $\kappa_1^{\mathrm{conj}}$ | $\kappa_2^{\mathrm{conj}}$ | $\kappa_3^{\mathrm{conj}}$ | Key Structural Finding |
|---|---:|---:|---:|---:|---:|---:|---|
| $\oplus_2 \times \oplus_2$ / $\oplus_3 \times \oplus_3$ / $\oplus_2^3$ | 4 / 6 / 6 | 2 / 2 / 3 | 4 / 8 / 6 | 2 / 4 / 4 | 0 / 0 / 2 | — / — / 0 | **Exact $(m-r)2^{d-1}$** across **every** subspace $W$ |
| Pure Tseitin $K_4$ | 6 | 3 | 10 | 8 | 4 | 0 | All 7 1D subspaces tie at `8` |
| **Tseitin $K_4$ + $(x_0 \vee x_5)$** | 6 | 3 | **9** | **7** | **5** | **1** | **Non-vertex weight-4 cuts (`7`) strictly beat ALL 4 vertex parities (`8`)!** |
| $\mathrm{OR}_2 \circ \oplus_2$ | 4 | 0 | 4 | 4 | 4 | 4 | $\kappa_r^{\mathrm{conj}} \equiv 4$ flat; auxiliary-form $\kappa_r^{\mathrm{lin}}: 4 \to 2 \to 1$ |
| **$\mathrm{Maj}_3 \circ \oplus_2$** | 6 | 0 | 12 | 12 | 12 | 12 | **Only non-block-aligned cross-parities ($p_0 \oplus p_1$) drop $\kappa_1^{\mathrm{lin}}$ from `12 → 4` (block-aligned gives `8`)!** |

---

## 4. Red-Team Scope Guardrails (What Is Explicitly NOT Claimed)

1. **General DAG $\mathrm{Res}(\oplus)$ remains open**: Neither $\kappa_r^{\mathrm{conj}}$ nor $\kappa_r^{\mathrm{lin}}$ lower-bounds general DAG $\mathrm{Res}(\oplus)$ refutations (over-approximation + variable mixing + major open problem in proof complexity).
2. **No fresh extension variables**: Extended Resolution (`ER`) bypasses $\kappa_r$ immediately via $z \leftrightarrow (a \oplus b)$.
3. **Outside the CNF/$\mathbb{F}_2$ pair**: Cutting Planes bypasses $\kappa_r^{\mathrm{conj}}$ on $\mathrm{PHP}/\mathrm{AtMost}_k$; degree-2 $\mathrm{PC}(\mathbb{F}_2)$ bypasses $\kappa_r^{\mathrm{lin}}$ on $\mathrm{IP}_n$.
4. **Honest Positioning**: This is **not** a general `P ≠ NP` or DAG-$\mathrm{Res}(\oplus)$ breakthrough; it **is** a genuinely clean, non-tautological, Lean-formalizable theory of **hybrid Boolean–algebraic projection covers** (Plateau Theorem A + Product Budget-Allocation Theorem B + Hybrid `ElimDynamics_r` Theorem C) that cannot be reduced to BSW or linear algebra alone.

---

## 5. Proposed Stage 3 Lean 4 Formalization Target

Create **ONE** focused, self-contained module: **`Mathmatica/HybridBasisCover.lean`** (importing `Mathmatica.DAGResolution` and `Mathmatica.BasisDynamics`), formalizing:
1. `kappaConj R r` ($\kappa_r^{\mathrm{conj}}$) and `kappaLin R r` ($\kappa_r^{\mathrm{lin}}$) over `Fin k → Bool` with `Mod`, `Clause`, and `F2LinClause`.
2. **Theorem A (`kappaConj_linear_code_plateau`)**: For any linear code `R = ker A` of codimension `m` and dual distance `d_min`, `(1 - 2^{-(m-r)}) * 2^{d_min} ≤ kappaConj R r` (in `ℕ`: `2^{d_min} * (2^{m-r} - 1) ≤ 2^{m-r} * kappaConj R r`, hence `2^{d_min - 1} ≤ kappaConj R r`) for all `r < m`, and `kappaConj R m = 0`.
3. **Theorem B (`kappaLin_product_lower_bound` + `kappaLin_parity_product_exact` + `kappaLin_orParity_exact`)**: The 4-step $\mathbb{F}_2$ rank-nullity Product Budget-Allocation Theorem, giving exact `(m - r) * 2^{d-1}` on $\oplus_d^m$ and exact `(s - r) * 2^{w(d-1)}` on $R_{s,w,d}^{\mathrm{CNF}\circ\oplus}$ (while `kappaConj` stays flat at `s * 2^{w(d-1)}`).
4. **Theorem C (`hybridElim_size_ge_kappaConj`)**: Hybrid `ElimDynamics_r` lower bound `kappaConj (proj R C*) r ≤ |F_{t*}|`.

*(Execution plan upon approval: 1 implementation SubAgent + 1 independent Red-Team Auditor checking `#print axioms`, non-vacuousness, boundary cases `r = 0, m`, and privacy, followed by commit & push to `origin/main`.)*

Click **Proceed** to formalize `Mathmatica/HybridBasisCover.lean` (Stage 3), or specify any adjustment.
