# Competing Dynamics-to-Complexity Tracks: Exact Small-Instance Audit, Early Elimination of Track B, and Separator-Recomputation Bridge Design

---

## 0. Corrections & Repository Discrepancy Audit

### 0.1 Corrections to Previous Report
1. **Pyramid Scaling**: A height-$h$ pyramid $\Pi_h$ has $N(h) = \frac{(h+1)(h+2)}{2}$ vertices and exact black-pebbling space $S(\Pi_h) = h + 1 = \Theta(\sqrt{N})$, giving space scaling exponent $d_s = 1/2$.
2. **Invariance Precision**: Replace the overly strong phrase *"encoding invariant"* in our prior summary with the exact property actually proved: **independence from node renaming inside the abstract DAG model** (`PyrNode` / `TreeNode`). General bit-encoding and state-splitting invariance remains unproved and is explicitly red-teamed below.

### 0.2 Repository Discrepancy Audit
- **Independent Verification of `PyramidPebbling.lean`**: Executed `lean -DwarningAsError=true Mathmatica/PyramidPebbling.lean` directly against the local Mathlib cache: **PASS (exit code 0, 0 errors, 0 warnings, 0 `sorry`, 0 `admit`, 0 extra axioms)**.
- **Root Cause of `c41c4e5` Not Visible Locally**:
  - `git ls-remote origin refs/heads/main` confirms remote `origin/main` is at **`c41c4e577220d947289ecf139d4489f0f81ed485`**.
  - Local iCloud Drive `.git` (`HEAD`) is still at **`9d51ff3`** (6 commits behind `origin/main`) because earlier pushes from inside iCloud Drive hit macOS `fatal: mmap failed: Operation canceled`, so commits `1b1860d .. c41c4e5` were pushed via the pure-local mirror `~/.cache/newMath-push` without updating the iCloud Drive `.git` index. Consequently, `Mathmatica/PyramidPebbling.lean` (and other post-`9d51ff3` files) exist on disk and on `origin/main`, while appearing untracked to the stale iCloud `.git`.
  - *Remediation (deferred until after note approval)*: Sync/reset the local `.git` metadata cleanly or work from the non-iCloud mirror to eliminate split-brain git state.

---

## 1. Exact Exhaustive Small-Instance Data (Same Cases Across All Three Tracks)

All tables below were computed by **exact exhaustive BFS** on the bounded-space configuration graph $Q_{G, S} = \{C \subseteq V(G) \mid |C| \le S\}$ (starting from $A = \{\emptyset\}$, absorbing at terminal set $B = \{C \mid t_{\mathrm{target}} \in C\}$) and **exact Gauss–Seidel solution** of $(I - \widehat{P}_{B^c}) h = \mathbf{1}$ on the idle-eliminated uniform random walk $\widehat{P}$ (script: `scratch/pebbling_labs.py`, `scratch/pebbling_recomp_and_redteam.py`).

### 1.1 Negative Control: `SinglePyramid(h=2)` ($N = 6$, slide = True vs False)

| Model | $S$ | $T_G(S)$ | Placements | Recomp | $|Q_{\text{reach}}|$ | $\Phi(B^c \to B)$ | $\mathbb{E}_\emptyset[\tau_B]$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| `SinglePyramid(h=2)`, slide=True | 1–2 | $\infty$ | — | — | 4 / 15 | 0 | $\infty$ |
| `SinglePyramid(h=2)`, slide=True | **3** | **6** | 6 | **0** | 35 | 0.08108 | **122.40** |
| `SinglePyramid(h=2)`, slide=True | **4** | **6** | 6 | **0** | 49 | 0.11250 | **56.10** |
| `SinglePyramid(h=2)`, slide=True | **5** | **6** | 6 | **0** | 55 | 0.13143 | **47.39** |
| `SinglePyramid(h=2)`, slide=False | 1–3 | $\infty$ | — | — | 4 / 7 / 22 | 0 | $\infty$ |
| `SinglePyramid(h=2)`, slide=False | **4** | **8** | 6 | **0** | 35 | 0.03077 | **1223.00** |
| `SinglePyramid(h=2)`, slide=False | **5** | **7** | 6 | **0** | 39 | 0.04895 | **233.42** |

### 1.2 Genuinely Recomputation-Forcing Laboratories (slide = True)

| Graph Family | $S$ | $T_G(S)$ | Placements | **Recomp** | $|Q_{\text{reach}}|$ | $\Phi(B^c \to B)$ | $\mathbb{E}_\emptyset[\tau_B]$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| **`LT_Layered(w=3, k=1)`** ($N=8$) | 1–2 | $\infty$ | — | — | 4 / 19 | 0 | $\infty$ |
| **`LT_Layered(w=3, k=1)`** ($N=8$) | **3** | **10** | **9** | **1** | 70 | 0.03435 | **6324.88** |
| **`LT_Layered(w=3, k=1)`** ($N=8$) | **4** | **8** | **8** | **0** | 137 | 0.06714 | **493.75** |
| **`MultiOutput K_{3,3}`** ($N=6$, all 3 sinks) | 1–2 | $\infty$ | — | — | 4 / 7 | — | — |
| **`MultiOutput K_{3,3}`** ($N=6$, all 3 sinks) | **3** | **10** | **8** | **2** | 128 | — | — |
| **`MultiOutput K_{3,3}`** ($N=6$, all 3 sinks) | **4** | **7** | **6** | **0** | 144 | — | — |
| **`SharedBasePyrChain(h=2, k=2)`** ($N=10$) | 1–3 | $\infty$ | — | — | 4 / 23 / 108 | 0 | $\infty$ |
| **`SharedBasePyrChain(h=2, k=2)`** ($N=10$) | **4** | **12** | **11** | **1** | 305 | 0.04050 | **18907.94** |
| **`SharedBasePyrChain(h=2, k=2)`** ($N=10$) | **5** | **10** | **10** | **0** | 539 | 0.05711 | **2254.99** |
| **`SharedBasePyrChain(h=2, k=3)`** ($N=14$) | 1–3 | $\infty$ | — | — | 4 / 31 / 206 | 0 | $\infty$ |
| **`SharedBasePyrChain(h=2, k=3)`** ($N=14$) | **4** | **20** | **17** | **3** | 974 | 0.01439 | **35875.34** |
| **`SharedBasePyrChain(h=2, k=3)`** ($N=14$) | **5** | **17** | **15** | **1** | 2671 | 0.02782 | >1500st |
| **`StackedPyr(h=2, k=1)`** ($N=9$) | 4 / 5 / 6 | **9 / 9 / 9** | 9 / 9 / 9 | **0 / 0 / 0** | 214 / 325 / 403 | 0.054 / 0.069 / 0.081 | **2000.8 / 600.6 / 369.8** |

### 1.3 Red-Team Perturbation Tests on Track B (`LT_Layered(w=3, k=1)`, $S = 3$, where $T_G(3) = 10$ is UNCHANGED)

| Perturbation (Optimal $T_G(3) = 10$ Strictly Invariant!) | $|Q_{\text{nt}}|$ | $\Phi(B^c \to B)$ | $\mathbb{E}_\emptyset[\tau_B]$ | Failure Mode |
|---|---:|---:|---:|---|
| Baseline (idle-eliminated uniform walk) | 61 | 0.03435 | **6324.88** | — |
| **+1 rare shortcut edge** ($p = 0.01$ from $\emptyset$ to $B$) | 61 | $\approx 0.03435$ | **1022.91** | **Collapses $6.2\times$** while $\Phi$ barely moves |
| **State duplication** (splitting 1 non-terminal state into 10 copies) | 70 | **0.02557** | **17852.63** | **Inflates $2.82\times$** & shifts $\Phi$ under bounded bisimulation! |
| **Path subdivision** (subdividing 1 non-optimal edge to length 10) | 70 | $\approx 0.03435$ | **7747.47** | **Inflates $1.22\times$** even though shortest path is untouched |
| **Probability reweighting** (biasing shortest path $10\times$) | 61 | $\to 1$ | $\to \mathbf{10.0}$ | Arbitrary transition probabilities decouple $\mathbb{E}[\tau_B]$ from $T_G(S)$ |

---

## 2. Parallel Evaluation of the Three Competing Tracks

### Track A: Deterministic Separator / Capacity Track (**WINNER — RANK #1**)
- **Objects**: Bounded-space configuration graph $Q_{G,S}$ with atomic transition relation `Step : Q → Q → Prop` (explicitly allowing `idle` stuttering steps), initial set $A$, terminal set $B$, a finite sequence of $k$ mandatory milestone sets $M_0, \dots, M_{k-1} \subseteq Q$, and a **capacity/progress potential** $\psi : Q \to \mathbb{N}$ (e.g., $\psi(C) = |C \cap I|$, the number of pebbles currently held on a shared separator set $I$).
- **Key Properties**:
  1. Depends **only on legal paths** (zero dependence on arbitrary transition probabilities).
  2. **Stuttering-invariant**: `idle` steps change $\psi$ by $0$ and do not affect the minimum non-idle recovery count.
  3. **Exact Quantitative Match on `MultiOutput K_{m, m}` ($S = m$, with sliding)**:
     - Separator $I = \{u_0, \dots, u_{m-1}\}$ ($|I| = m$); milestones $M_j$ = placing output $v_j$.
     - Right before $v_j$ is placed, $\psi(C) = m$ (all $m$ inputs pebbled).
     - Because $|C| \le m$ and placing $v_j$ (via slide) puts a pebble on $v_j \notin I$, immediately after placing $v_j$ we have $\psi(C') \le m - 1$ (`drop ≥ 1`!).
     - Since every atomic step increases $\psi$ by at most $1$ (`idle` increases $\psi$ by $0$), returning from $\psi \le m - 1$ to $\psi = m$ before placing the next distinct output $v_{j'}$ requires at least `1` **re-placement into $I$**!
     - Across $k = m$ distinct outputs, this forces **$\ge m - 1$ recomputations** and **$\ge 2m + (m - 1) = 3m - 1$ placements** (at $m = 3$: `Recomp ≥ 2`, `Place ≥ 8` — **EXACT match** to our BFS `Recomp = 2, Place = 8`!).
  4. **Exact Mechanism on `SharedBasePyrChain(h=2, k)` ($S = 4$)**: Holding 1 running chain pebble leaves only $S - 1 = 3$ pebbles for each subsequent height-2 pyramid, forcing erasing and recomputing shared base leaves across stacked pyramids (`k = 2 → Recomp = 1`; `k = 3 → Recomp = 3`).

### Track B: Conductance / Escape-Time Track (**KILLED EARLY — FAILED INVARIANCE & CORRELATION TESTS**)
- **Negative Result Reported Transparently (No Post-Hoc Repair)**:
  1. **Correlation Failure**: On `SinglePyramid(h=2)` ($S = 3, 4, 5$) and `StackedPyr(h=2, k=1)` ($S = 4, 5, 6$), optimal time $T_G(S)$ is **strictly constant** ($6$ and $9$, zero recomputation), while $\mathbb{E}_\emptyset[\tau_B]$ varies by **$2.6\times$ to $5.4\times$**.
  2. **Invariance Failure (Red-Team Table 1.3)**: Even after idle-step elimination ($\widehat{P}$), both $\Phi$ and $\mathbb{E}[\tau_B]$ fail under **state duplication** ($2.82\times$ shift under bisimulation!), **path subdivision** ($1.22\times$ shift), **rare shortcut edges** ($6.2\times$ collapse), and **probability reweighting**.
  3. **Verdict**: Markov hitting time $\mathbb{E}[\tau_B]$ and conductance $\Phi$ **cannot** bound deterministic optimal time $T_G(S)$ without an explicit coupling/simulation lemma restricting the algorithm itself to that exact Markov kernel. **Track B is eliminated as a general deterministic lower-bound engine.**

### Track C: Computational-RG Track (**RANK #2 — SUBORDINATE TO TRACK A**)
- On `SharedBasePyrChain(h=2, k)` at $S = 4$: stacking $k = 1 \to 2 \to 3$ yields exact `Recomp = 0 → 1 → 3` and `T_G(4) = 6 → 12 → 20` (exact combinatorial growth driven by Track A's separator crossing multiplicity!).
- **Verdict**: Computational-RG recurrences are valid **precisely when derived from Track A's finite combinatorial separator inequalities**; as a standalone track without Track A, RG lacks an independent proof engine.

---

## 3. Five-Criteria Convergence Ranking

| Track | (1) Math Validity | (2) Stuttering & Bounded-Sim Invariance | (3) Exact $T_G(S)$ Correlation | (4) Lean Formalizability | (5) Transfer to BP / DPLL | Total | Decision |
|---|---:|---:|---:|---:|---:|---:|---|
| **Track A (Separator / Capacity + Recovery Cost)** | **5** | **5** (exact on quotient / stuttering-invariant) | **5** (tight `Recomp = 2, Place = 8` on $K_{3,3}$) | **5** (~200–300 lines, 0 `sorry`) | **4** (direct transfer to black pebbling & bounded-cache branching programs) | **24 / 25** | **SELECTED #1** |
| **Track C (Computational-RG Recurrences)** | 4 | 4 | 4 | 4 | 3 | **19 / 25** | Secondary (derived from A) |
| **Track B (Conductance / Escape Time)** | 2 (Markov-only) | **1** (fails duplication, subdivision, shortcuts) | **1** ($5.4\times$ drift on flat $T_G(S)$) | 2 | 1 | **7 / 25** | **KILLED EARLY** |

---

## 4. Six-Tier Epistemic Separation

1. **Machine-Verified Target (Next Lean 4 Module `Mathmatica/SeparatorRecomputation.lean`)**:
   - Abstract deterministic `recomputationLowerBound_of_separator` on any transition system `(Q, Step)` with capacity potential $\psi$ (1-Lipschitz upward, stuttering-invariant) and $k$ mandatory separator-reset crossings;
   - Concrete natural instance: **`MultiOutput K_{m, m}`** at space $S = m$ (with sliding!) proving exact **`m - 1 ≤ recomputations`** and **`3 * m - 1 ≤ placements`** (and matching upper bound at $S = m + 1$ with `0` recomputations and `2 * m` placements!).
2. **Finite Experimental Evidence**:
   - Exact exhaustive BFS Pareto curves for `SinglePyramid(h=2)`, `LT_Layered(w=3, k=1..3)`, `MultiOutput K_{3,3}`, `SharedBasePyrChain(h=2, k=2,3)`, and Track B red-team perturbation breakdowns.
3. **Model-Restricted**:
   - Applies strictly to deterministic bounded-space transition systems / black-pebbling models where atomic steps increase separator potential $\psi$ by at most $1$ and milestones require full separator occupancy.
4. **Conditional Transfer**:
   - Transferring `recomputationLowerBound_of_separator` to bounded-cache fixed-order DPLL or branching programs requires an explicit simulation map preserving separator occupancy and step-Lipschitz potential $\psi$.
   - Transferring to recursive Tseitin requires explicit CNF-basis restriction (broken by $\mathbb{F}_2$ Gaussian elimination).
5. **Conjectural**:
   - Super-linear/super-polynomial RG scaling $T(n, S) = n^z \Phi(S / n^{d_s})$ on deep stacked superconcentrators (Paul–Tarjan–Celoni / Lengauer–Tarjan full asymptotic theorems).
6. **False**:
   - ❌ Uniform random-walk $\mathbb{E}_\emptyset[\tau_B]$ or $\Phi(B^c \to B)$ bounds deterministic optimal time $T_G(S)$;
   - ❌ Non-lazy Markov escape time is invariant under state duplication, path subdivision, or rare shortcuts;
   - ❌ Single pyramid $\Pi_h$ (with sliding) forces recomputation;
   - ❌ Any of the above implies $P \neq NP$.

---

## 5. Lean-Ready Theorem Signatures (`Mathmatica/SeparatorRecomputation.lean`)

```lean
namespace Mathmatica.SeparatorRecomputation

/-! ### Part 1: Abstract Deterministic Separator-Recovery Lower Bound (Stuttering-Invariant) -/

/-- A bounded-space transition system with a capacity/separator potential `ψ : Q → ℕ` that
increases by at most `1` per atomic step (and by `0` on idle/stuttering steps). -/
structure SeparatorSystem (Q : Type*) where
  Step : Q → Q → Prop
  ψ : Q → ℕ
  step_inc_le_one : ∀ {q₁ q₂ : Q}, Step q₁ q₂ → ψ q₂ ≤ ψ q₁ + 1

/-- Count of upward recovery steps (`ψ q₁ < ψ q₂`, i.e., strict increases of `ψ`) along a trace.
Strictly invariant under arbitrary idle/stuttering steps (`ψ q₁ = ψ q₂` contributes `0`)! -/
def recoverySteps {Q : Type*} (Sys : SeparatorSystem Q) {T : ℕ}
    (tr : Fin (T + 1) → Q) : ℕ :=
  (Finset.univ.filter (fun t : Fin T =>
    Sys.ψ (tr ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩) <
    Sys.ψ (tr ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩))).card

/-- **Bridge Lemma (Interval Recovery Cost)**:
Along any legal trace segment from `t₁` to `t₂` (`t₁ ≤ t₂`), the number of strict upward
recovery steps in `[t₁, t₂)` is at least `ψ (tr t₂) - ψ (tr t₁)`. -/
theorem recoverySteps_ge_potential_diff {Q : Type*} (Sys : SeparatorSystem Q) {T : ℕ}
    (tr : Fin (T + 1) → Q) (hvalid : ∀ t : Fin T,
      Sys.Step (tr ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩) (tr ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩))
    (t₁ t₂ : Fin (T + 1)) (hle : t₁.val ≤ t₂.val) :
    Sys.ψ (tr t₂) - Sys.ψ (tr t₁) ≤
      (Finset.univ.filter (fun t : Fin T =>
        t₁.val ≤ t.val ∧ t.val < t₂.val ∧
        Sys.ψ (tr ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩) <
        Sys.ψ (tr ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩))).card := sorry

/-- **Main Abstract Theorem (`recomputationLowerBound_of_separator`)**:
Suppose a valid trace starts at `ψ (tr 0) = 0` and has `k` ordered separator-crossing steps
`t₀ < t₁ < ... < t_{k-1} < T` such that at each crossing `t_j`:
- right before `t_j`, the separator is full: `m ≤ ψ (tr t_j)`;
- right after `t_j` (at `t_j + 1`), capacity forces a drop: `ψ (tr (t_j + 1)) ≤ m - drop`.
Then the trace MUST perform at least `m + (k - 1) * drop` strict upward recovery steps
(so total non-idle steps `≥ m + k + (k - 1) * drop`, and recomputations `≥ (k - 1) * drop`)! -/
theorem recomputationLowerBound_of_separator {Q : Type*} (Sys : SeparatorSystem Q)
    {T k m drop : ℕ} (hk : 1 ≤ k) (hdrop : drop ≤ m)
    (tr : Fin (T + 1) → Q)
    (hvalid : ∀ t : Fin T,
      Sys.Step (tr ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩) (tr ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩))
    (hinit : Sys.ψ (tr ⟨0, Nat.zero_lt_succ T⟩) = 0)
    (cross : Fin k → Fin T)
    (hstrict : StrictMono cross)
    (hfull : ∀ j : Fin k, m ≤ Sys.ψ (tr ⟨(cross j).val, Nat.lt_succ_of_lt (cross j).isLt⟩))
    (hdrop_after : ∀ j : Fin k,
      Sys.ψ (tr ⟨(cross j).val + 1, Nat.succ_lt_succ (cross j).isLt⟩) ≤ m - drop) :
    m + (k - 1) * drop ≤ recoverySteps Sys tr ∧
    m + k + (k - 1) * drop ≤ T := sorry

/-! ### Part 2: Concrete Natural Instance (`MultiOutput K_{m, m}` at `S = m`, with Sliding) -/

/-- **Concrete Instantiation (`k_mm_recomputation_lower_bound`)**:
For multi-output `K_{m, m}` (`1 ≤ m`) with space budget `S = m` (sliding allowed), every valid
pebbling trace that pebbles all `m` outputs must place pebbles on the `m` inputs at least
`2 * m - 1` times (`m - 1` mandatory recomputations!) and take at least `3 * m - 1` steps!
At `m = 3`, this gives `Recomp ≥ 2, Placements ≥ 8`, matching our exhaustive BFS tightly. -/
theorem k_mm_recomputation_lower_bound {m : ℕ} (hm : 1 ≤ m)
    (P : ValidKmmPebbling m m) :
    m + (m - 1) ≤ inputPlacements P ∧
    3 * m - 1 ≤ P.steps := sorry

/-- **Contrast Upper Bound (`k_mm_zero_recomp_at_m_plus_one`)**:
With just ONE extra pebble (`S = m + 1`), `K_{m, m}` is pebbled in `2 * m` steps with ZERO
recomputations (`inputPlacements = m`) — proving a genuine, sharp space-time tradeoff! -/
theorem k_mm_zero_recomp_at_m_plus_one (m : ℕ) :
    ∃ P : ValidKmmPebbling m (m + 1), inputPlacements P = m ∧ P.steps = 2 * m := sorry

end Mathmatica.SeparatorRecomputation
```

---

### Ready for Your Review

Per your instruction (**"First produce a research note only... End by requesting Proceed and stop."**), no Lean files have been written and no SubAgents have been launched. Please review this note and click **Proceed** if you want me to:
1. Launch **2 parallel SubAgents** (1 Red Team Auditor to verify `recomputationLowerBound_of_separator` and `ValidKmmPebbling` edge cases, and 1 Prototype Engineer to formalize & 0-`sorry` verify `Mathmatica/SeparatorRecomputation.lean`);
2. Sync the local iCloud `.git` metadata cleanly with `origin/main` so local and remote git states are 100% consistent.
