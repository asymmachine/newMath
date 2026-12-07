## Result

Write \(P(a)=\prod_{i=0}^{N-1}a_i\). For equal-length real lists \(a,b\), assume
\[
|a_i|\le r,\qquad |b_i|\le r,\qquad 0\le r.
\]
Then
\[
\boxed{\quad |P(a)-P(b)|
 \le r^{N-1}\sum_{i=0}^{N-1}|a_i-b_i|.\quad} \tag{1}
\]
Consequently, if every coordinate difference is at most \(\delta\),
\[
\boxed{\quad |P(a)-P(b)|\le N\delta r^{N-1}.\quad} \tag{2}
\]

For \(N=0\), interpret the right sides as zero; the Lean statements below use natural-number subtraction, so their displayed exponent is `N - 1`.

**Verification status.** No Lean executable, Mathlib checkout, or compilation logs are available in this interface. The following are complete companion-file proof scripts, but I cannot certify a Lean **4.33.1** build. I do not claim compilation or kernel checking. The asymptotic library theorem used below, `tendsto_pow_atTop_nhds_zero_of_lt_one`, is also used explicitly in the supplied `user-RGUniversality.lean`.

### Proof and sharp cases

For \(N\ge1\), the exact telescoping identity is
\[
P(a)-P(b)=
\sum_{j=0}^{N-1}
 (a_j-b_j)
 \left(\prod_{i<j}b_i\right)
 \left(\prod_{i>j}a_i\right).
\]
Each summand contains exactly \(N-1\) bounded, unperturbed factors. Taking absolute values proves (1); summing the coordinate bounds proves (2). No sign restriction on the couplings is used.

* **\(N=0\):** both empty products are \(1\), and the discrepancy is exactly zero. This does **not** identify the empty Ising chain with \(B(1)\): the source defines the empty chain as `eye`, and proves `IsingRG.double_eye : sc 2 eye = B 1`.
* **\(N=1\):** (1) is equality, \( |a_0-b_0|\le |a_0-b_0|\).
* **\(r=0\):** all coordinates are zero. For nonempty lists both products vanish. At \(N=1\), the formal factor is \(0^0=1\); at \(N\ge2\), the right side of (2) is zero.
* **Negative couplings:** for \(r>0\), take \(a=(r,\ldots,r)\), with \(b\) obtained by changing one coordinate to \(-r\). Then (1) is exactly
  \[
  2r^N=r^{N-1}(2r).
  \]
  Thus its coefficient is attained, including by a sign-changing perturbation.
* **Sharp uniform first-order constant:** for \(N\ge1,r>0\), take all \(a_i=r\) and all \(b_i=r-h\), \(0<h<r\). Then
  \[
  \frac{r^N-(r-h)^N}{h}
   =\sum_{j=0}^{N-1}r^{N-1-j}(r-h)^j
   \longrightarrow Nr^{N-1}.
  \]
  Therefore the coefficient \(Nr^{N-1}\) cannot be reduced uniformly over sufficiently small coordinate perturbations. The case \(r=0\) is degenerate, as described above.

## Complete algebraic and asymptotic companion file

Save separately, for example as `RGInhomogeneousErasure.lean`; no original file needs modification.

```lean
import Mathlib

noncomputable section

open Filter
open scoped Topology

namespace InhomogeneousErasure

/-- Coordinate ℓ¹ discrepancy; only equal-length inputs are used below. -/
def l1 : List ℝ → List ℝ → ℝ
  | x :: xs, y :: ys => |x - y| + l1 xs ys
  | _, _ => 0

theorem l1_eq_zipWith_sum (a b : List ℝ) :
    l1 a b = (List.zipWith (fun x y : ℝ => |x - y|) a b).sum := by
  induction a generalizing b with
  | nil => cases b <;> simp [l1]
  | cons x xs ih =>
      cases b with
      | nil => simp [l1]
      | cons y ys => simp [l1, ih]

theorem prod_abs_le {r : ℝ} (hr : 0 ≤ r) :
    ∀ a : List ℝ, (∀ x ∈ a, |x| ≤ r) →
      |a.prod| ≤ r ^ a.length := by
  intro a
  induction a with
  | nil =>
      intro ha
      simp
  | cons x xs ih =>
      intro ha
      have hx : |x| ≤ r := ha x (by simp)
      have hxs : ∀ z ∈ xs, |z| ≤ r :=
        fun z hz => ha z (by simp [hz])
      rw [List.prod_cons, abs_mul, List.length_cons, pow_succ]
      calc
        |x| * |xs.prod| ≤ r * r ^ xs.length :=
          mul_le_mul hx (ih hxs) (abs_nonneg _) hr
        _ = r ^ xs.length * r := mul_comm _ _

/-- The sharp ℓ¹ perturbation bound, including empty lists and r = 0. -/
theorem product_l1 {r : ℝ} (hr : 0 ≤ r) :
    ∀ a b : List ℝ, a.length = b.length →
      (∀ x ∈ a, |x| ≤ r) → (∀ y ∈ b, |y| ≤ r) →
      |a.prod - b.prod| ≤ r ^ (a.length - 1) * l1 a b := by
  intro a
  induction a with
  | nil =>
      intro b hlen ha hb
      have hb0 : b = [] := List.length_eq_zero.mp hlen.symm
      subst b
      simp [l1]
  | cons x xs ih =>
      intro b hlen ha hb
      cases b with
      | nil => simp at hlen
      | cons y ys =>
          have hlen' : xs.length = ys.length := Nat.succ.inj hlen
          have hx : |x| ≤ r := ha x (by simp)
          have hy : |y| ≤ r := hb y (by simp)
          have hxs : ∀ z ∈ xs, |z| ≤ r :=
            fun z hz => ha z (by simp [hz])
          have hys : ∀ z ∈ ys, |z| ≤ r :=
            fun z hz => hb z (by simp [hz])
          cases xs with
          | nil =>
              have hys0 : ys = [] :=
                List.length_eq_zero.mp hlen'.symm
              subst ys
              simp [l1]
          | cons z zs =>
              have hi := ih ys hlen' hxs hys
              have hp := prod_abs_le hr (z :: zs) hxs
              calc
                |(x :: z :: zs).prod - (y :: ys).prod|
                    = |(x - y) * (z :: zs).prod +
                        y * ((z :: zs).prod - ys.prod)| := by
                          simp only [List.prod_cons]
                          congr 1 <;> ring
                _ ≤ |(x - y) * (z :: zs).prod| +
                      |y * ((z :: zs).prod - ys.prod)| :=
                    abs_add _ _
                _ = |x - y| * |(z :: zs).prod| +
                      |y| * |(z :: zs).prod - ys.prod| := by
                        rw [abs_mul, abs_mul]
                _ ≤ |x - y| * r ^ (z :: zs).length +
                      r * (r ^ ((z :: zs).length - 1) *
                        l1 (z :: zs) ys) :=
                    add_le_add
                      (mul_le_mul_of_nonneg_left hp (abs_nonneg _))
                      (mul_le_mul hy hi (abs_nonneg _) hr)
                _ = r ^ ((x :: z :: zs).length - 1) *
                      l1 (x :: z :: zs) (y :: ys) := by
                        simp only [List.length_cons,
                          Nat.add_sub_cancel, l1, pow_succ]
                        ring

theorem l1_le {δ : ℝ} {a b : List ℝ}
    (h : List.Forall₂ (fun x y => |x - y| ≤ δ) a b) :
    l1 a b ≤ (a.length : ℝ) * δ := by
  induction h with
  | nil => simp [l1]
  | cons hxy hrest ih =>
      simp only [l1, List.length_cons, Nat.cast_add, Nat.cast_one]
      nlinarith

/-- Forall₂ includes the equal-length requirement. No δ ≥ 0 assumption
is needed: it follows on nonempty inputs, and the empty case is zero. -/
theorem product_uniform {r δ : ℝ} (hr : 0 ≤ r)
    (a b : List ℝ)
    (ha : ∀ x ∈ a, |x| ≤ r)
    (hb : ∀ y ∈ b, |y| ≤ r)
    (hδ : List.Forall₂ (fun x y => |x - y| ≤ δ) a b) :
    |a.prod - b.prod| ≤
      (a.length : ℝ) * δ * r ^ (a.length - 1) := by
  calc
    |a.prod - b.prod| ≤ r ^ (a.length - 1) * l1 a b :=
      product_l1 hr a b hδ.length_eq ha hb
    _ ≤ r ^ (a.length - 1) * ((a.length : ℝ) * δ) :=
      mul_le_mul_of_nonneg_left (l1_le hδ) (pow_nonneg hr _)
    _ = (a.length : ℝ) * δ * r ^ (a.length - 1) := by ring

/-- Elementary geometric majorant for the polynomial prefactor. -/
private theorem tangent_majorant {r q : ℝ}
    (hr : 0 ≤ r) (hrq : r ≤ q) (n : ℕ) :
    (n : ℝ) * r ^ (n - 1) * (q - r) ≤ q ^ n := by
  have hq : 0 ≤ q := hr.trans hrq
  have hp : ∀ m : ℕ, r ^ m ≤ q ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ, pow_succ]
        exact mul_le_mul ih hrq hr (pow_nonneg hq _)
  have hs : ∀ m : ℕ,
      ((m + 1 : ℕ) : ℝ) * r ^ m * (q - r) ≤ q ^ (m + 1) := by
    intro m
    induction m with
    | zero =>
        norm_num
        linarith
    | succ m ih =>
        calc
          ((m + 1 + 1 : ℕ) : ℝ) * r ^ (m + 1) * (q - r)
              = r * (((m + 1 : ℕ) : ℝ) * r ^ m * (q - r)) +
                  r ^ (m + 1) * (q - r) := by
                    push_cast
                    simp only [pow_succ]
                    ring
          _ ≤ r * q ^ (m + 1) + q ^ (m + 1) * (q - r) :=
            add_le_add
              (mul_le_mul_of_nonneg_left ih hr)
              (mul_le_mul_of_nonneg_right (hp (m + 1))
                (sub_nonneg.mpr hrq))
          _ = q ^ (m + 1 + 1) := by
            simp only [pow_succ]
            ring
  cases n with
  | zero => simp
  | succ m =>
      simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using hs m

theorem sensitivity_tendsto {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) (δ : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * δ * r ^ (n - 1))
      atTop (𝓝 0) := by
  let q : ℝ := (r + 1) / 2
  have hrq : r ≤ q := by dsimp [q]; linarith
  have hq0 : 0 ≤ q := hr.trans hrq
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hgap : 0 < q - r := by dsimp [q]; linarith
  have hb (n : ℕ) :
      (n : ℝ) * r ^ (n - 1) ≤ (q - r)⁻¹ * q ^ n := by
    have h := tangent_majorant hr hrq n
    have hd : (n : ℝ) * r ^ (n - 1) ≤ q ^ n / (q - r) :=
      (le_div_iff₀ hgap).2 h
    simpa only [div_eq_mul_inv, mul_comm] using hd
  have hz :
      Tendsto (fun n : ℕ => (n : ℝ) * r ^ (n - 1))
        atTop (𝓝 0) := by
    refine squeeze_zero
      (fun n => mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hr _))
      hb ?_
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul
        ((q - r)⁻¹)
  simpa [mul_assoc, mul_left_comm, mul_comm] using hz.mul_const δ

theorem dyadic_atTop :
    Tendsto (fun k : ℕ => (2 : ℕ) ^ k) atTop atTop := by
  have hg : ∀ k : ℕ, k ≤ (2 : ℕ) ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
        have hp : 0 < (2 : ℕ) ^ k := pow_pos (by norm_num) _
        rw [pow_succ]
        omega
  refine tendsto_atTop.2 ?_
  intro b
  filter_upwards [eventually_ge_atTop b] with k hk
  exact hk.trans (hg k)

theorem dyadic_sensitivity_tendsto {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) (δ : ℝ) :
    Tendsto
      (fun k : ℕ =>
        (((2 : ℕ) ^ k : ℕ) : ℝ) * δ * r ^ ((2 : ℕ) ^ k - 1))
      atTop (𝓝 0) :=
  (sensitivity_tendsto hr hr1 δ).comp dyadic_atTop

/-- Actual erasure for arbitrary growing, possibly different blocks.
Taking w k = 2^k gives the inhomogeneous dyadic RG-block statement. -/
theorem block_erasure {r δ : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1)
    (w : ℕ → ℕ) (hw : Tendsto w atTop atTop)
    (a b : ℕ → List ℝ)
    (hlen : ∀ k, (a k).length = w k)
    (ha : ∀ k x ∈ a k, |x| ≤ r)
    (hb : ∀ k y ∈ b k, |y| ≤ r)
    (hδ : ∀ k,
      List.Forall₂ (fun x y => |x - y| ≤ δ) (a k) (b k)) :
    Tendsto (fun k => |(a k).prod - (b k).prod|)
      atTop (𝓝 0) := by
  refine squeeze_zero (fun k => abs_nonneg _) ?_
    ((sensitivity_tendsto hr hr1 δ).comp hw)
  intro k
  simpa only [hlen k] using
    product_uniform hr (a k) (b k) (ha k) (hb k) (hδ k)

end InhomogeneousErasure
```

The asymptotic argument is not an appeal to an unspecified “exponential beats polynomial” lemma. With \(q=(1+r)/2\), it proves explicitly
\[
0\le N r^{N-1}\le \frac{q^N}{q-r},\qquad r<q<1.
\]
The majorant follows by induction from
\[
d_{N+1}=r\,d_N+r^N,\qquad d_N=Nr^{N-1},
\]
and \(r^N\le q^N\). Geometric convergence then gives
\[
N\delta r^{N-1}\longrightarrow0
\]
for every fixed real \(\delta\), including \(r=0\). Composition with \(k\mapsto2^k\) proves the dyadic assertion.

## Exact integration with the supplied Ising source

The relevant supplied theorems are:

* `IsingRG.decimate`: two adjacent parameters multiply;
* `IsingRG.chain_nonempty`: an arbitrary nonempty inhomogeneous chain has amplitude `pw 2 (N - 1)` and effective parameter `prodR`;
* `IsingRG.chain_block` and `IsingRG.blocks`: the same statement respects subdivisions;
* `IsingRG.rg_closed`: the homogeneous dyadic specialization.

Here is a separate integration file. It uses the existing definitions rather than redefining the model.

```lean
import RGInhomogeneousErasure
import IsingRG

noncomputable section

namespace IsingRG

theorem real_prodR_eq_prod (a : List ℝ) :
    prodR a = a.prod := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
      simp [prodR, List.prod_cons, ih]

theorem real_pw_eq_pow (x : ℝ) (n : ℕ) :
    pw x n = x ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pw, pow_succ, ih]

theorem real_chain_normal_form (a : List ℝ) (hne : a ≠ []) :
    chain a =
      sc ((2 : ℝ) ^ (a.length - 1)) (B a.prod) := by
  cases a with
  | nil => exact (hne rfl).elim
  | cons x xs =>
      simpa only [List.length_cons, Nat.add_sub_cancel,
        List.prod_cons, real_pw_eq_pow, real_prodR_eq_prod] using
        (chain_nonempty x xs)

theorem effective_parameter_erasure {r δ : ℝ}
    (hr : 0 ≤ r) (a b : List ℝ)
    (ha : ∀ x ∈ a, |x| ≤ r)
    (hb : ∀ y ∈ b, |y| ≤ r)
    (hδ : List.Forall₂ (fun x y => |x - y| ≤ δ) a b) :
    |prodR a - prodR b| ≤
      (a.length : ℝ) * δ * r ^ (a.length - 1) := by
  simpa only [real_prodR_eq_prod] using
    InhomogeneousErasure.product_uniform hr a b ha hb hδ

end IsingRG
```

Thus, for nonempty equal-length blocks,
\[
C(a):=\operatorname{chain}(a)
  =2^{N-1}B(P(a)).
\]
For dyadic blocks \(a^{(k)},b^{(k)}\) of length \(2^k\), uniformly satisfying the coupling and perturbation hypotheses,
\[
|P(a^{(k)})-P(b^{(k)})|
 \le 2^k\delta r^{2^k-1}\longrightarrow0. \tag{3}
\]
This applies to arbitrary inhomogeneous blocks, not merely repeated copies of one coupling.

### Precise relationship to `user-RGUniversality.lean`

Let `flow : Mathmatica.RGUniversality.ContractingRGFlow S`. Suppose a normalized coupling observable satisfies the **representation equalities**
\[
\operatorname{Obs}(\mathrm{flow.R}^{[k]}f_1)=P(a^{(k)}),\qquad
\operatorname{Obs}(\mathrm{flow.R}^{[k]}f_2)=P(b^{(k)}).
\]
Under the dyadic block hypotheses above, substitution into (3) gives
\[
\left|\operatorname{Obs}(\mathrm{flow.R}^{[k]}f_1)
-\operatorname{Obs}(\mathrm{flow.R}^{[k]}f_2)\right|
\le 2^k\delta r^{2^k-1}\longrightarrow0.
\]
This is the concrete microscopic-perturbation corollary. It does not require continuity of `Obs` once those exact representation equalities are supplied.

The existing source theorem
`Mathmatica.RGUniversality.rg_erases_microscopic_details`
instead assumes a fixed complete metric state space and a single contracting self-map. Neither the product identity nor the new estimate constructs those hypotheses for arbitrary inhomogeneous lists. In particular, one should **not** silently instantiate `ContractingRGFlow` with variable-length lists or with the unnormalized matrices.

## What is—and is not—forgotten

Let \(s=(1,-1)^T\). Then \(B(t)=\mathbf1\mathbf1^T+tss^T\). Consequently,
\[
\max_{x,y}|B(P)_{xy}-B(Q)_{xy}|=|P-Q|.
\]
For the Euclidean operator norm,
\[
\|B(P)-B(Q)\|_2=2|P-Q|,
\qquad
\left\|\frac{B(P)}2-\frac{B(Q)}2\right\|_2=|P-Q|.
\]
These identities follow because \(ss^T\) has eigenvalues \(0,2\).

The **raw** chain is different:
\[
\|C(a)-C(b)\|_2=2^N|P(a)-P(b)|.
\]
Moreover, \(C(a)\) has eigenvalues \(2^N\) and \(2^NP(a)\); under the stated bounds and \(N\ge1\),
\[
\|C(a)\|_2=2^N.
\]
Raw discrepancies need not even vanish. For \(1/2<r<1\), take all \(a_i=r\) and all \(b_i=0\). Their coordinate perturbations are bounded by the fixed \(\delta=r\), but
\[
\|C(a)-C(b)\|_2=(2r)^N\longrightarrow\infty.
\]

Accordingly, the proved bridge is **normalized effective-coupling forgetting**, with an exact quantitative inhomogeneous bound. It is not full unnormalized operator-norm contraction, and it establishes no phase-transition claim.