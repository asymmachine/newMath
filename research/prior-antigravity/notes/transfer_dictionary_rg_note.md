# Formal Dynamical–Computational Transfer Dictionary & Computational Renormalization Research Note

> **Epistemic Contract**: Every correspondence in this note is designed to be **falsifiable and formalizable**. We explicitly record lost structure and counterexamples for every entry, red-team encoding/reparameterization/dummy-state/idle-step artifacts, and strictly separate **Machine-Verifiable**, **Conditional**, **Conjectural**, and **False Analogies**.

---

## Part I. Falsifiable Dynamical–Computational Transfer Dictionary

| # | Dynamical Concept | Computational Counterpart (Objects) | Observables | Preserved Structure | Lost Structure | Counterexamples / Failure Modes |
|---|---|---|---|---|---|---|
| **1** | **Phase space** $\mathcal{X}$ | **Complete machine configuration space** $\mathcal{C}_n = Q \times \mathrm{Mem} \times \mathrm{Heads} \times \mathrm{PC} \times \mathrm{Cache} \times \mathrm{Seed}$ | State cardinality $|\mathcal{C}_n|$, working bits $\log_2 |\mathcal{C}_n|$ | Determinism of next-step map $T : \mathcal{C}_n \to \mathcal{C}_n$ once *all* mutable state is internalized | Smooth manifold / Banach structure; continuous metric topology | Omitting input head, restart counter, or PRNG seed breaks autonomy ($T$ is no longer a function of state alone). |
| **2** | **Single orbit** vs. **Orbit family** | **One-input execution** $s_0(x) \to \dots \to s_{T(x)}(x)$ vs. **All executions at fixed input length $n$** $\{s_t(x) \mid x \in \{0,1\}^n\}$ | Single-run time $T(x)$ vs. layer reachable width $M_t = |\{s_t(x)\}|$ and static volume $\sum_t M_t$ | Causal step progression along each run; reachable set monotonicity | Conflating single-run time with static volume destroys meaning | `EQ_m` has static layered volume $\ge 2^{m+1}-1$ under split order yet single-run time $T(x) = 2m$. |
| **3** | **Attractors & basins** | **Halting configurations & output classes** $F^{-1}(0), F^{-1}(1)$ | Halting time $\tau(x)$, basin size $|F^{-1}(b)|$ | Partition of initial states into invariant pre-images of accepting/rejecting states | **Autonomy fails** unless clock/input are internalized; halting states are trivial absorbing fixed points, not strange attractors | Terminating deterministic algorithms have no nontrivial persistent chaotic attractors; adding idle self-loops turns halting into fake period-1 fixed points. |
| **4** | **Symmetry breaking** | **Group action $\mathrm{Aut}(F)$** on inputs/proofs and selection of canonical representatives, branches, or witnesses | Stabilizer chain $G_0 \ge G_1 \ge \dots$, orbit volume $[G_0 : G_t]$ | Equivariance of untouched constraints; orbit invariance of solutions (`SATSymmetry`, `EquivariantRG`) | Continuous Goldstone modes; automatic hardness from large $|G_0|$ | Empty/$S_n$-symmetric 2-SAT is $O(1)$ solvable; canonical labeling or $\mathbb{F}_2$ pivoting breaks $S_n$ symmetry in one preprocessing/algebraic step. |
| **5** | **Genuine bifurcation** | **Qualitative structural change** in residual semantic classes $Q_{F_\alpha, \pi}(t)$ or optimal strategy class as a continuous/structural parameter $\alpha$ crosses $\alpha_c$ | Jump in $\max_t |Q_{F_\alpha, \pi}(t)|$, onset of OGP, or pebble-space threshold $S_c$ | Parameter-driven topological change in the global solution/strategy landscape | Smooth normal forms (codimension-1 unfolding) | **Explicitly NOT ordinary `if`-branches**: an `if` statement is a fixed syntactic split inside a single instance, not a parameter-driven bifurcation. |
| **6** | **Discrete Lyapunov exponent** | **One-bit input perturbation growth**: distance $d(s_t(x), s_t(x^{\oplus i}))$ of configurations, residual functions, or communication transcripts under flipping 1 input bit $i$ | $\Lambda(t) = \max_{x, i} d(s_t(x), s_t(x^{\oplus i}))$ (or transcript divergence rate) | Sensitivity / influence propagation; Lieb–Robinson locality cone | Multiplicative tangent-space Jacobian $DT$; invariance under state re-encoding | **Encoding dependence**: XORing state with a fixed pseudorandom mask makes Hamming config distance jump to $S/2$ in 1 step even for a trivial identity machine. |
| **7** | **Topological / orbit entropy** | **Merge-resistant residual quotient** $N_{F,\pi}(t) = |Q_{F,\pi}(t)|$ or **communication transcript count** $|\mathrm{Tr}_t|$ | Log-free bit entropy $2^b \le N_{F,\pi}(t)$ (or normalized $\frac{1}{t}\log_2 |\mathrm{Tr}_t|$) | Exact resistance to syntactic state merging, DAG reuse, and DP memoization (`ResidualEntropy`) | Literal finite-space $h_{\mathrm{top}}(T) \equiv 0$ degenerates without normalization over $n$ | Naive search-tree leaf count gives $h = 1$ on Parity, while true residual quotient collapses Parity to $N \le 2$; fixed-order $N$ is broken by variable reordering (`EQ_m`). |
| **8** | **Metastability, escape time & critical slowing** | **Solver plateaus & proof-search bottlenecks** (e.g., OGP barriers, high-width resolution cuts, Markov conductance bottlenecks) | Plateau duration, bottleneck conductance $\Phi(B \to A)$, mandatory resolution width $W$ | Geometric/combinatorial separation between local states and target witnesses | Thermal equilibrium / detailed balance in deterministic CDCL | **Implementation artifacts**: Luby restart schedules, bad VSIDS decay, or cache thrashing create fake plateaus on easy 2-SAT instances. |
| **9** | **Renormalization & universality** | **Recursive instance composition** $\mathcal{R}: \mathcal{I}_n^b \to \mathcal{I}_{bn}$, boundary coarse-graining, and resource recurrences | Scaling exponents $(z, d_s, h)$ for time, space, and residual entropy | Self-similar compositional structure and exact resource recurrences (e.g., binary-tree pebbling $S(h+1) = S(h) + 1$) | Smooth Banach fixed points and universal Feigenbaum $\delta \approx 4.669$ | **Never transplant $\delta \approx 4.669$** without an explicit RG fixed point with a 1D unstable direction; non-local basis switches (Tseitin $\to \mathbb{F}_2$) exit the CNF RG universality class. |
| **10** | **Period doubling** | **Genuine stable minimal periods $2^k$** in a parameterized autonomous algorithm family under a well-defined return map (e.g., damped BP on a fixed frustrated graph as damping $\eta$ varies) | Critical parameter sequence $\alpha_k$ and ratio $\frac{\alpha_{k-1}-\alpha_{k-2}}{\alpha_k-\alpha_{k-1}}$ | Only valid if return map is autonomous on fixed state space with genuine stable period-$2^k$ attractors | Absent in standard terminating DPLL/CDCL (non-autonomous learning DB) | Restart intervals (artificial periods), $n$-varying finite-size shifts (pseudo-scaling), and RG scale iterations $n \mapsto bn$ (scale steps, not time periods). |

---

## Part II. Candidate Computational Renormalization Operator $\mathcal{R}$

### 2.1 Definition of $\mathcal{R}$
Let $\mathcal{I}_n$ be a family of structured computational instances of size $n$ equipped with an explicit **interface boundary** $\partial F$ (input/output ports, cut variables, or DAG root/leaves).

1. **Instance Composition ($\mathcal{R}$)**: Given $b \ge 2$ size-$n$ blocks $F_1, \dots, F_b \in \mathcal{I}_n$ and a fixed **combiner gadget** $\Gamma$ wiring their boundaries $\partial F_1, \dots, \partial F_b$ into a new size-$bn$ instance:
   $$\mathcal{R}_\Gamma(F_1, \dots, F_b) \in \mathcal{I}_{bn}.$$
   *Concrete examples*:
   - **DAG Pebbling**: $\mathcal{R}_{\mathrm{root}}(G_1, G_2)$ joins two height-$h$ binary trees under a new root ($b = 2$); or pyramid/superconcentrator recursive composition.
   - **Pointer Chasing / Iterated Function**: $\mathcal{R}_{\mathrm{comp}}(f_1, f_2) = f_2 \circ f_1$ (doubling iteration depth $k \mapsto 2k$).
   - **Recursive Tseitin**: zig-zag / replacement product composing a base expander with a constant-size gadget.

2. **Boundary Coarse-Graining of Solver Behavior**:
   Given a solver $A$ operating on $\mathcal{R}_\Gamma(F_1, \dots, F_b)$, restrict its execution trace to **boundary-crossing events** at $\partial F_i$:
   - *Deterministic ordered / streaming models*: coarse-grain each block $F_i$ to its **residual quotient** $Q_{F_i, \pi}$ or **two-way communication transcript** $\mathrm{Tr}(A, F_i)$;
   - *Pebbling models*: coarse-grain each sub-DAG $G_i$ to its **pebble-footprint summary** (min peak pebbles $S(G_i)$, root-retention cost, and recomputation time $T(G_i, S)$);
   - *Randomized / Markov models*: coarse-grain to the **exit distribution** $\mu_{\partial F_i}$ over boundary states.

3. **Fixed Points, Relevant Directions, and Scaling Exponents**:
   - **Fixed Point**: A self-similar instance family $\{F^{(k)}\}$ with $F^{(k+1)} = \mathcal{R}_\Gamma(F^{(k)}, \dots, F^{(k)})$ together with a scale-invariant solver strategy whose coarse-grained boundary map reproduces the same effective transition law up to rescaling.
   - **Relevant Directions**: Perturbations that grow under $\mathcal{R}_\Gamma$ and alter asymptotic complexity (e.g., increasing boundary cut bandwidth, adding feedback edges between blocks, switching from $w=2$ to $w=3$ couplings).
   - **Irrelevant Directions**: Perturbations absorbed into constant factors under $\mathcal{R}_\Gamma$ (e.g., local padding inside a block, degree-preserving gadget subdivisions).
   - **Scaling Exponents** (defined only when the limits exist along an $\mathcal{R}_\Gamma$-closed family):
     - **Time exponent $z$**: $T(bn) \asymp b^z T(n) \iff T(n) \asymp n^z$;
     - **Space exponent $d_s$**: $S(bn) \asymp b^{d_s} S(n) \iff S(n) \asymp n^{d_s}$ (with $d_s = 0$ capturing logarithmic space $S(bn) = S(n) + c$, i.e., **marginal** additive scaling as in binary-tree pebbling!);
     - **Residual orbit entropy exponent $h$**: $\log_2 N(bn) \asymp b^h \log_2 N(n)$ (so $h = 1$ means extensive/linear bit-entropy $\Theta(n)$, while $h = 0$ means bounded/logarithmic bit-entropy).
   - **Explicit Anti-Feigenbaum Guardrail**: We do **not** claim Feigenbaum's $\delta \approx 4.6692016\dots$ appears here; any numerical universal constant requires exhibiting an explicit fixed point $g^*$ of $\mathcal{R}$ and proving its linearization $D\mathcal{R}_{g^*}$ has a unique unstable eigenvalue.

---

## Part III. Three Levels of Conjectures

### Level 1 (Weak — Model-Restricted, Machine-Verifiable)
- **Models**: Finite transducers, deterministic layered ordered branching programs (`OrderedProgram`), and feedback-free $p$-pass programs (`ObliviousMultiPassProgram`).
- **Statement**: For any $F$, variable order $\pi$, and cut $t \le n$, discrete merge-resistant residual orbit entropy $2^b \le N_{F,\pi}(t)$ forces layer width $\ge 2^b$ (single-pass) and $p \cdot S \ge b$ (feedback-free $p$-pass).
- **Status**: **Already Machine-Verified** in `ResidualEntropy.lean` and `TimeSpaceVolume.lean`.

### Level 2 (Medium — Feedback Multi-Pass / Pebbling Time–Space Tradeoffs)
- **Models**: (a) Feedback $p$-pass streaming algorithms; (b) **Black Pebbling** on recursive DAGs (explicitly modeling **recomputation**: deleting pebbles to free space and re-pebbling sub-DAGs later).
- **Statement**:
  - *(a) Feedback $p$-pass streaming*: Using **two-way $2p$-round communication / information complexity** $D_{2p}(F, \pi, t)$ as the orbit-separation rate across cut $t$, any $p$-pass feedback streaming solver with $S$-bit workspace satisfies $(2p - 1) S \ge D_{2p}(F, \pi, t)$.
  - *(b) Recursive Black Pebbling*: For a recursive DAG family $G^{(h+1)} = \mathcal{R}(G^{(h)}, \dots)$:
    - On complete binary trees `BinTree h`, every valid black pebbling requires peak space $S \ge h + 1$ (**exact marginal RG recurrence $S(h+1) = S(h) + 1$**);
    - On superconcentrator / Paul–Tarjan / recursive pyramid DAGs, restricting space $S$ near the threshold $S_{\min}$ forces **recomputation** yielding genuine time–space tradeoffs $T(n, S) \gg n$ (e.g., $T \cdot S = \Omega(n^2)$ or superpolynomial $T$ when $S = o(n / \log n)$).
- **Counterexample Guardrail**: On `IND_k`, one-way entropy $b = 2^k$ fails for feedback 2-pass streaming ($S = k + 1$); hence replacing one-way $N_{F,\pi}(t)$ with two-way $D_{2p}$ is **mandatory** for feedback models.

### Level 3 (Strong — Hyperbolic RG Fixed-Point Scaling Collapse, Conjectural)
- **Models**: Strictly restricted to instance families $\{F^{(k)}\}$ and solver families $\{A\}$ **closed under $\mathcal{R}_\Gamma$** whose coarse-grained boundary recurrence approaches a hyperbolic fixed point with scaling exponents $(z, d_s)$.
- **Statement (Scaling Collapse Conjecture)**:
  $$T(n, S) \asymp n^z \, \Phi\!\left(\frac{S}{n^{d_s}}\right)$$
  for a universal scaling function $\Phi$ (diverging as $u = S / n^{d_s} \to u_c^+$, where $u_c$ is the minimal-space threshold, and flattening to $\Phi(u) \to \text{const}$ for $u \gg u_c$).
- **Necessary Conditions**:
  1. Closure of both instance family and solver class under $\mathcal{R}_\Gamma$;
  2. Absence of non-local algebraic basis switches (e.g., $\mathbb{F}_2$ Gaussian elimination);
  3. Non-vanishing boundary bottleneck across recursive scales.
- **Explicit Counterexamples**:
  - **Recursive Tseitin + Gaussian elimination**: switching from CNF to $\mathbb{F}_2$ exits the CNF RG class and destroys the exponential scaling function $\Phi$.
  - **Shortcut / non-local oracle access**: breaks block-boundary factorization.
  - **General Turing machines / circuits**: NOT covered; this conjecture does **not** imply $P \neq NP$.

---

## Part IV. Minimal Laboratory Comparison (4 Candidates — Excluding Inner Product)

| Laboratory | Recursive RG Operator $\mathcal{R}$ | Genuine Time–Space Tradeoff? | Immunity to Basis-Switch? | Lean 4 Verification Cost | Verdict |
|---|---|---|---|---|---|
| **1. DAG Pebbling** (Binary Trees $\to$ Pyramids / Paul–Tarjan DAGs) | **Exact!** `mergeTree (G₁, G₂)` ($b = 2$) gives exact RG recurrence $S(h+1) = S(h) + 1$; recursive pyramids/ladders give recomputation $T(n, S)$ tradeoffs | **YES** (explicit recomputation: delete + re-pebble!) | **High** (pure combinatorial graph game, no CNF/XOR syntax) | **Low** (~180–250 lines for exact Paterson–Hewitt binary-tree theorem + RG recurrence!) | **#1 Ranked Prototype** |
| **2. Pointer Chasing** ($k$-step pointer jumping on $n$-node graph) | Composing two pointer layers doubles depth $k \mapsto 2k$ | **YES** ($p < k$ passes need $\Omega(n/p^2)$ space; $p = k$ needs $O(\log n)$ — sharp phase jump!) | **High** (for streaming/branching programs) | **Medium–High** (requires $k$-round communication / round-elimination proof) | **#2 Ranked** (ideal for Medium Conjecture 2a) |
| **3. Iterated Function Evaluation** ($f^{[k]}(x_0)$) | Composition $f^{[2k]} = f^{[k]} \circ f^{[k]}$ | **YES** (Savitch / pebbling on line DAG of length $k$: $S = O(\log k)$ vs $T = k^{\Theta(\log k)}$) | Medium (fast matrix exponentiation breaks linear $f$!) | **Low–Medium** (line-DAG pebbling is a special case of #1!) | **#3 Ranked** (reduces to pebbling on line DAGs) |
| **4. Recursive Tseitin on Expanders** | Zig-zag / replacement product on base expanders | Proof-size vs. width (`BSWDAGFull`), not direct recomputation time–space | **Low** (broken by $\mathbb{F}_2$ Gaussian elimination — `BasisDynamics`) | **Very High** (explicit Lean construction of recursive expanders) | **#4 Ranked** (basis-relative lab only) |

---

## Part V. Red-Team Audit of Artifacts

| Artifact | How It Fakes Complexity / Dynamics | Concrete Counterexample | Formal Defense in Our Framework |
|---|---|---|---|
| **1. Encoding Dependence** | Padding input $x \in \{0,1\}^n$ with $n^2$ dummy zeros artificially lowers time exponent $z$ from $2$ to $2/3$; XOR-masking state inflates Hamming Lyapunov distance to $S/2$ in 1 step. | Trivial identity function with XOR-masked state register; Tseitin in CNF vs. $\mathbb{F}_2$. | Measure complexity via **semantic invariants** (residual quotient $N_{F,\pi}$, communication rank, black-pebble number on DAG topology) rather than raw bit-representation Hamming distance; parameterize every theorem explicitly by basis $B$. |
| **2. Time Reparameterization** | Bundling $B$ steps into 1 macro-step divides $T$ by $B$; or charging 1 unit for an exponential oracle call hides complexity. | Macro-step Turing machine; 1-step "solve-block" oracle. | Fix atomic step cost strictly (e.g., 1 pebble placement/removal per step in `PebbleStep`, or 1 bit read per layer in `OrderedProgram`). |
| **3. Dummy States** | Adding $2^n$ unreachable or semantically duplicate states inflates $|\mathcal{S}|$ arbitrarily on trivial functions. | `OrderedProgram` for constant `false` with `State t := Fin (2^n)`. | Lower bounds are proved against **all** correct programs ($\forall P, \mathrm{Correct}(P) \implies \dots$), and observables quotient out semantic duplicates (`ResidualQuotient`). |
| **4. Idle Steps** | Inserting no-op transitions $s \mapsto s$ or artificial delay loops creates **fake cycles** (period 1 or $k$) and **fake zero Lyapunov exponents** ($\Lambda = 0$ during idle intervals). | Adding $2^n$ no-op steps before reading input; Luby restarts creating artificial cycles. | Measure **minimum peak space** (invariant under idle steps!) and **progress-normalized return maps** (quotienting out no-ops); never equate idle pauses with dynamical metastability. |

---

## Part VI. Strict Four-Bucket Classification

1. **Machine-Verifiable (Ready for 0-`sorry` Lean 4 Proof Now)**:
   - Exact recursive black-pebbling model (`BinTree`, `PebbleStep`, `PebbleTrace`, `peakPebbles`);
   - **Paterson–Hewitt (1970) Recursive Binary-Tree Pebbling Lower Bound**: every valid black pebbling of `BinTree h` uses peak space $\ge h + 1$ (`binTree_pebbling_lower_bound`), and there exists a recursive strategy achieving exact peak space $h + 1$ (`binTree_pebbling_upper_bound`) — establishing the exact marginal RG fixed-point recurrence $S(h + 1) = S(h) + 1$!
   - Prior verified modules (`ResidualEntropy`, `TimeSpaceVolume`, `BasisDynamics`, `BSWDAGFull`).
2. **Conditional**:
   - Feedback $p$-pass streaming tradeoffs via two-way communication complexity $(2p - 1) S \ge D_{2p}(F, \pi, t)$;
   - Conditional parameterized Tseitin general DAG-resolution bounds (`TseitinExpander`, `BasisDynamics`).
3. **Conjectural**:
   - Hyperbolic RG scaling collapse $T(n, S) = n^z \Phi(S / n^{d_s})$ for $\mathcal{R}$-closed recursive families;
   - General pebbling time–space tradeoffs on recursive superconcentrators / Paul–Tarjan DAGs (known classically in literature, conjectural/unverified in our Lean repo).
4. **False Analogies (Explicitly Rejected)**:
   - ❌ Ordinary `if`-branches = dynamical bifurcations;
   - ❌ Literal finite-state $h_{\mathrm{top}} = 0$ = easy algorithm (or naive search-tree leaves = true entropy);
   - ❌ Transplanting numerical Feigenbaum $\delta \approx 4.669$ into discrete CDCL/SAT without a 1D unstable RG fixed point;
   - ❌ Restart intervals / idle self-loops = dynamical period-doubling or metastability;
   - ❌ Static `OrderedProgram.totalSize` = single-input online running time.

---

## Part VII. Ranked Prototype #1 & Lean 4 Theorem Signature Draft (`Mathmatica/PebblingRG.lean`)

**Prototype #1**: **Recursive Black Pebbling RG on Complete Binary Trees (`Mathmatica/PebblingRG.lean`)** — proves the **exact RG fixed-point space recurrence $S(h + 1) = S(h) + 1$** (both lower bound over ALL valid recomputing pebbling traces and constructive recursive upper bound), 100% immune to dummy states and idle steps, and directly extensible to Pyramid/Ladder recomputation time–space tradeoffs!

```lean
namespace Mathmatica.PebblingRG

/-- Node addresses in a complete binary tree of height `h` (rooted at `[]`, leaves at depth `h`).
Each node is addressed by a `Bool`-list of length `≤ h` (left = `false`, right = `true`). -/
abbrev TreeNode (h : ℕ) := { p : List Bool // p.length ≤ h }

/-- Root node of `BinTree h`. -/
def rootNode (h : ℕ) : TreeNode h := ⟨[], Nat.zero_le h⟩

/-- A node is a leaf iff its depth equals `h`. -/
def isLeaf {h : ℕ} (v : TreeNode h) : Prop := v.val.length = h

/-- Left and right children of an internal node (`v.val.length < h`). -/
def leftChild {h : ℕ} (v : TreeNode h) (hv : v.val.length < h) : TreeNode h :=
  ⟨v.val ++ [false], by simp; omega⟩

def rightChild {h : ℕ} (v : TreeNode h) (hv : v.val.length < h) : TreeNode h :=
  ⟨v.val ++ [true], by simp; omega⟩

/-- A black-pebbling configuration on `BinTree h`: the finite set of currently pebbled nodes. -/
abbrev PebbleConfig (h : ℕ) := Finset (TreeNode h)

/-- Valid atomic black-pebbling step (allows recomputation via removal + re-placement):
1. `placeLeaf`: place a pebble on any leaf node;
2. `placeInternal`: place a pebble on an internal node whose left and right children are BOTH
   currently pebbled;
3. `remove`: remove a pebble from any node (freeing space, potentially forcing later recomputation).
(Idle steps `C ↦ C` are also harmlessly permitted and do not affect peak space!) -/
inductive PebbleStep {h : ℕ} : PebbleConfig h → PebbleConfig h → Prop where
  | placeLeaf (C : PebbleConfig h) (v : TreeNode h) (hv : isLeaf v) :
      PebbleStep C (insert v C)
  | placeInternal (C : PebbleConfig h) (v : TreeNode h) (hv : v.val.length < h)
      (hL : leftChild v hv ∈ C) (hR : rightChild v hv ∈ C) :
      PebbleStep C (insert v C)
  | remove (C : PebbleConfig h) (v : TreeNode h) :
      PebbleStep C (C.erase v)
  | idle (C : PebbleConfig h) :
      PebbleStep C C

/-- A valid black-pebbling trace of length `T` starting from `∅` and pebbling the root at step `T`. -/
structure ValidPebbling (h : ℕ) where
  steps : ℕ
  trace : Fin (steps + 1) → PebbleConfig h
  init_empty : trace ⟨0, Nat.zero_lt_succ steps⟩ = ∅
  valid_step : ∀ t : Fin steps,
    PebbleStep (trace ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩)
               (trace ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩)
  reaches_root : rootNode h ∈ trace ⟨steps, Nat.lt_succ_self steps⟩

/-- Peak space (maximum simultaneous pebbles) along a pebbling trace. -/
def ValidPebbling.peakSpace {h : ℕ} (P : ValidPebbling h) : ℕ :=
  Finset.univ.sup (fun t => (P.trace t).card)

/-- **RG Restriction Lemmas**: projecting a valid pebbling of `BinTree (h + 1)` onto the left
subtree (`false :: _`) or right subtree (`true :: _`) yields valid pebbling traces of `BinTree h`,
and at the last moment before the root is pebbled, one subtree must complete its pebbling while
the other subtree retains at least 1 pebble! -/

/-- **Flagship Minimal Theorem 1 (Paterson–Hewitt Exact RG Space Lower Bound)**:
Every valid black pebbling of `BinTree h` (allowing arbitrary recomputation and idle steps)
requires at least `h + 1` simultaneous pebbles! -/
theorem binTree_pebbling_lower_bound (h : ℕ) (P : ValidPebbling h) :
    h + 1 ≤ P.peakSpace := sorry

/-- **Flagship Minimal Theorem 2 (Constructive Recursive RG Strategy — Exact Upper Bound)**:
There exists a valid black pebbling of `BinTree h` achieving exact peak space `h + 1`
(matching the RG recurrence `S(h + 1) = S(h) + 1`, with `d_s = 0` marginal logarithmic scaling
in tree size `N = 2 ^ (h + 1) - 1`). -/
theorem binTree_pebbling_upper_bound (h : ℕ) :
    ∃ P : ValidPebbling h, P.peakSpace ≤ h + 1 := sorry

end Mathmatica.PebblingRG
```

---

### Ready for Your Review

Per your instruction, **no Lean files have been written and no SubAgents have been launched**. Please review this note and click **Proceed** (or reply) if you want me to launch at most 2 SubAgents (1 Red Team Auditor + 1 Prototype Engineer) to verify and formalize `Mathmatica/PebblingRG.lean`.
