With \(C_{ij}\) denoting **the effect of changing \(j\) on the redraw at \(i\)**, the random-scan disagreement matrix is
\[
B=I-Q+QC,\qquad Q=\operatorname{diag}(q).
\]
There are two different certificates. The given \(Cw\le \rho w\) directly controls a maximum of site disagreement probabilities. A weighted **sum** of disagreements, with Hamming weights \(a\), is controlled instead by \(B^Ta\). The given right certificate does imply the existence of strictly contracting Hamming weights; below is a finite construction of them. In general one cannot simply use \(a=w\), or even guarantee a positive \(a\) attaining the rate of the right certificate.

### From the Gibbs rows to the recurrence

Take a nonempty finite site set \(V\), finite spin spaces, and the full product configuration space. Write \(K_i(x)\) for the **spin** law at \(i\) on updating \(x\); the other spins are held fixed. Assume
\[
\operatorname{TV}(K_i(x),K_i(y))\le C_{ij}
\quad\text{whenever }x,y\text{ agree off }j.
\tag{1}
\]
Here TV is the supremum over events, not the full \(\ell^1\) distance.

The identification of \(K_i\) matters for (1):

* In `pr54690.diff`, `MeasureTheory.Measure.gibbsUpdate_apply_pi` gives the row conditioned on the box of agreement off \(i\), with a Dirac row at \(x\) on a null box. In either case the other spins are unchanged. `MeasureTheory.Measure.gibbsRandomScan_apply` gives the mixture of these rows, and `MeasureTheory.Measure.isMarkovKernel_gibbsRandomScan` gives the Markov property for finite \(\pi\) and normalized weights. The real probabilities \(q_i\) below correspond to their nonnegative extended-real values in that definition.
* For a finite Gibbs mass proportional to \(\exp(-\sum_A\Phi_A(x))\prod_j\nu_j(x_j)\) with positive single-spin masses and finite energies, all boxes in question are non-null. In a box off \(i\), the factors \(\nu_j(x_j)\), \(j\ne i\), and the energy terms not containing \(i\) cancel out of the conditional probability. Thus the redraw mass at \(s\) is proportional to \(\nu_i(s)\exp(-H_{\{i\}}(x_{-i}s))\). For common prior \(\nu_i=\nu\), this is the normalized law in `TauCeti.Potential.singleSiteLaw_eq_smul` in `pr54694.diff`. On the specification side, `TauCeti.Potential.map_gibbsKernelWith_singleton` identifies the spin marginal and asserts it is a probability under its admissibility hypotheses. `TauCeti.Potential.singleSiteLaw_eq_of_eqOn_neighborSet` gives equality of the laws for nearest-neighbour potentials when the neighbours agree. Hence a non-neighbour column in row \(i\) can be set to zero, including \(j=i\) for a simple graph.
* `GibbsMeasuresAndTheIsingModel-3.1.md`, §3.1, describes precisely the orientation and TV convention of `dobrushinCoeff`. Its quantitative reference `dobrushinCoeff_gibbsKernel_le` gives, for \(i\ne j\) under the stated absolute summability hypothesis, the upper bound \(\tfrac12\sum_{A\ni i,j}\delta(\Phi_A)\). One can use coefficient upper bounds, not just exact coefficients, in (1). No uniqueness theorem is needed.
* Without positivity, one must check (1) for the **actual rows** on the domain of the proof. For example, if \(\pi=\delta_{(0,0)}\) on two binary sites, updating the first site at \((0,1)\) and \((1,1)\) gives two different Dirac spin laws on the same null box. Their TV distance is \(1\); a specification's zero self-influence cannot just be assigned to those fallback rows. Also, if restricting to a subset of configurations, the interpolation argument below needs paths within the domain of the influence estimates.

Let \(d_j(x,y)=\mathbf 1_{\{x_j\ne y_j\}}\). Interpolate from \(x\) to \(y\) by replacing each differing coordinate once. By the triangle inequality and (1),
\[
\operatorname{TV}(K_i(x),K_i(y))\le \sum_j C_{ij}d_j(x,y).
\tag{2}
\]
Choose the same site in the two chains, independently of the current pair, with \(\Pr(I=i)=q_i>0\), \(\sum_i q_i=1\). At that site use a maximal coupling: match the common masses \(\min(K_i(x)\{s\},K_i(y)\{s\})\) at each spin \(s\), then couple the residuals, which have disjoint supports. Its mismatch probability is exactly TV. The resulting marginals are the two random-scan rows. Consequently, for \(p_t(i)=\Pr(X_{t,i}\ne Y_{t,i})\),
\[
\begin{aligned}
p_{t+1}(i)
 &= (1-q_i)p_t(i)+q_i\,\mathbb E\,\operatorname{TV}(K_i(X_t),K_i(Y_t))\\
 &\le (1-q_i)p_t(i)+q_i\sum_j C_{ij}p_t(j)=(Bp_t)_i .
\end{aligned}
\tag{3}
\]
In particular it is the **row** of \(C\) that is multiplied by the update probability. Using \(CQ\) here changes the recurrence.

### Two weight optimizations

**Site profile.** For \(w>0\) set
\[
b(w)=\max_i\left[1-q_i+q_i(Cw)_i/w_i\right],\qquad
\beta=1-\min_i q_i\,(1-\rho).
\]
Under \(C\ge0,\ Cw\le\rho w,\ \rho<1\), we have \(0\le b(w)\le\beta<1\). Indeed \(Bw\le b(w)w\); applying the nonnegative \(B\) to \(p_t\le (\max_j p_t(j)/w_j)w\) proves
\[
\max_i \frac{p_t(i)}{w_i}\le b(w)^t\max_i\frac{p_0(i)}{w_i}.
\tag{4}
\]
This is a maximum **of expectations**, not the expected weighted Hamming distance.

**Hamming distance.** Put \(D_a(x,y)=\sum_i a_i d_i(x,y)\), \(a_i>0\). By (3) and exchanging finite sums,
\[
\mathbb E D_a(X_{t+1},Y_{t+1})
 \le\sum_j\left[(1-q_j)a_j+\sum_i a_iq_iC_{ij}\right]p_t(j).
\]
It follows that
\[
\mathbb E D_a(X_t,Y_t)\le \kappa(a)^t\,\mathbb E D_a(X_0,Y_0),
\qquad
\kappa(a)=\max_j\frac{(B^Ta)_j}{a_j}.
\tag{5}
\]
This coefficient is sharp **for the matrix inequality on nonnegative vectors**: test each coordinate vector. It need not be sharp for the actual sampler if \(C\) overestimates the influences. In terms of \(v=Qa\) the coefficient is
\[
\kappa(a)=1-\min_j q_j\left(1-\frac{(C^Tv)_j}{v_j}\right).
\tag{6}
\]
Thus if one has a **left** certificate \(C^Tv\le\rho v\), Hamming weights \(a_i=v_i/q_i\) give the bound \(\beta\). Under a transposed convention for storing influences this left certificate would look like a right certificate.

Here is a construction requiring **only the right certificate in the question**. Choose \(\beta<\theta<1\), for example \(\theta=(1+\beta)/2\). Let \(n=|V|\), \(u_j=1/w_j\), and choose \(m\ge1\) with \(n(\beta/\theta)^m\le1\). Use the positive Hamming weights
\[
a=\sum_{k=0}^{m-1}(B^T/\theta)^k u .
\tag{7}
\]
Indeed \(B^m w\le\beta^m w\), so \((B^m)_{ij}w_j\le\beta^m w_i\). Multiplying by \(1/w_i\) and summing over \(i\) gives \((B^T)^m u\le n\beta^m u\). Hence
\[
B^Ta=\theta\bigl(a-u+(B^T/\theta)^m u\bigr)\le\theta a.
\]
This proves a strict one-step expected Hamming contraction with a finite formula even for reducible \(C\). Alternatively, (4) gives the rate \(b(w)\) for *any* Hamming weights with a prefactor, namely \((a^Tw)\max_i p_0(i)/w_i\) in place of \(\mathbb E D_a(X_0,Y_0)\). These are different statements.

For clarity, the optimal matrix-certified Hamming factor is
\[
\inf_{a>0}\kappa(a)=r(B),
\tag{8}
\]
where \(r\) is spectral radius. To prove the lower bound, the complex norm \(\sum_i a_i|z_i|\) gives \(\|Bz\|\le\kappa(a)\|z\|\); apply this to eigenvectors. Conversely, for \(\theta>r(B)\), \((B^T/\theta)^m\to0\) (on each finite Jordan block the powers tend to zero since the eigenvalue has modulus less than one). Take \(u=\mathbf1\) and \(m\) large enough that \((B^T/\theta)^m u\le u\); the same finite sum as (7) gives the upper bound. Applying (8) to the transpose gives \(\inf_{w>0}b(w)=r(B)\) as well. If \(B\) is irreducible, normalize approximating \(a\)'s to sum one and take a limit in the simplex: \(B^Ta\le r(B)a\). A zero entry \(a_j\) forces \(a_i=0\) for every \(i\) with \(B_{ij}>0\), which by irreducibility contradicts normalization. Thus the optimum is attained in this case.

Two consequences distinguish optimization problems:

* For uniform \(q_i=1/n\), the profile bound is \(1-(1-\rho)/n\), and (6), (8) give the optimal Hamming infimum \(1-(1-r(C))/n\). A positive left certificate at \(\rho\) gives the former factor directly, without slack. `MeasureTheory.Measure.gibbsRandomScan_uniform_eq_glauber` is the source identification of the uniform sampler for a constant spin space.
* If it is the **scan probabilities** one may choose, holding the right weight \(w\) fixed, put \(g_i=1-(Cw)_i/w_i>0\). The best profile bound is \(1-(\sum_i g_i^{-1})^{-1}\), obtained at \(q_i=g_i^{-1}/\sum_j g_j^{-1}\). Indeed \(q_i g_i\ge h\) for all \(i\) implies \(1\ge h\sum_i g_i^{-1}\), and the proposed probabilities give equality. This optimizes the fixed-certificate bound, not necessarily the spectral radius over scans.

### Exact matrix checks

1. **An actual Gibbs sampler where the supplied \(w\) expands Hamming distance.** On two binary spins give each equal-spin configuration mass \(25/64\) and each unequal-spin configuration mass \(7/64\). The conditional probability of matching the other spin is \(25/32\); flipping that other spin changes the redraw law by TV \(18/32=9/16\). With \(q=(4/5,1/5)\),
   \[
   C=\begin{pmatrix}0&9/16\\9/16&0\end{pmatrix},\qquad
   B=\begin{pmatrix}1/5&9/20\\9/80&4/5\end{pmatrix}.
   \]
   The right certificate \(w=(1,1)\) has \(\rho=9/16\), \(b(w)=73/80\). Start with only the second spin different. The expected *unweighted* Hamming distance after one coupled step is \(9/20+4/5=5/4\), up from \(1\). In fact these two summands are the sitewise TV distances between the next-step spin marginals, so another coupling cannot fix this unweighted counterexample. In contrast \(B^T(1,6)^T=(7/8)(1,6)^T\), and \(B(2,3)^T=(7/8)(2,3)^T\), certifying the exact optimal factor \(7/8\). With uniform scan on the same model, the row and column sums are both \(25/32\), as predicted.
2. **Endpoint failure for positive Hamming weights.** As an influence *upper-bound matrix*, take
   \[
   C=\begin{pmatrix}0&1/2&0\\1/2&0&0\\1/2&0&0\end{pmatrix},
   \qquad q=(1/4,1/4,1/2).
   \]
   Here \(C\mathbf1=\tfrac12\mathbf1\), \(\beta=7/8\), and
   \[
   B=\begin{pmatrix}3/4&1/8&0\\1/8&3/4&0\\1/4&0&1/2\end{pmatrix}.
   \]
   Its diagonal blocks give \(r(B)=7/8\). Adding the first two inequalities of \(B^Ta\le(7/8)a\) gives \((7/8)(a_1+a_2)+a_3/4\le(7/8)(a_1+a_2)\), impossible for \(a>0\). Thus replacing \(\theta\) by \(\beta\) in the one-step Hamming conclusion from a right certificate alone is not valid in general. This is a limitation of the matrix certificate, not a claim that every matrix entry is a sharp conditional influence of a Gibbs mass.

### Lean: finite expected disagreement, explicit scan, and uniform specialization

The following is standalone Lean source targeting Lean 4.33.1 with Mathlib; no compilation log is available. `X` indexes the pre-step pairs, `m` is their mass, `d x i` is their old disagreement, and `r x i` is the conditional *expected* disagreement if \(i\) is redrawn. `scan` averages over the site **before** simplifying the recurrence. Thus the local input `hr` is (2), not the desired random-scan conclusion. Normalization of `m` is unnecessary by homogeneity. The formal scope is the finite expectation algebra, the right profile step, the dual Hamming estimate and its iteration; the Gibbs-row coupling and the weight construction are proved above, not asserted as library lemmas.

```lean
import Mathlib

open scoped BigOperators

namespace TauCeti.ScanBound

variable {V X : Type*} [Fintype V] [Fintype X]

def mean (m : X → ℝ) (d : X → V → ℝ) (i : V) : ℝ :=
  ∑ x, m x * d x i

def scan [DecidableEq V] (q p r : V → ℝ) (i : V) : ℝ :=
  ∑ k, q k * (if k = i then r i else p i)

def step (q : V → ℝ) (C : V → V → ℝ) (p : V → ℝ) (i : V) : ℝ :=
  (1 - q i) * p i + q i * (∑ j, C i j * p j)

def dual (q : V → ℝ) (C : V → V → ℝ) (a : V → ℝ) (j : V) : ℝ :=
  (1 - q j) * a j + ∑ i, (a i * q i) * C i j

def total (a p : V → ℝ) : ℝ := ∑ i, a i * p i

theorem scan_value [DecidableEq V] (q p r : V → ℝ)
    (h1 : ∑ k, q k = 1) (i : V) :
    scan q p r i = (1 - q i) * p i + q i * r i := by
  calc
    scan q p r i =
        ∑ k, (q k * p i + (if k = i then q k * (r i - p i) else 0)) := by
      unfold scan
      refine Finset.sum_congr rfl ?_
      intro k hk
      by_cases h : k = i <;> simp [h] <;> ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, h1]
      simp <;> ring

theorem mean_redraw_le (C : V → V → ℝ) (m : X → ℝ)
    (d r : X → V → ℝ) (hm : ∀ x, 0 ≤ m x)
    (hr : ∀ x i, r x i ≤ ∑ j, C i j * d x j) (i : V) :
    mean m r i ≤ ∑ j, C i j * mean m d j := by
  calc
    mean m r i ≤ ∑ x, m x * (∑ j, C i j * d x j) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hr x i) (hm x)
    _ = ∑ x, ∑ j, C i j * (m x * d x j) := by
      simp only [Finset.mul_sum, mul_left_comm]
    _ = ∑ j, ∑ x, C i j * (m x * d x j) := by rw [Finset.sum_comm]
    _ = _ := by simp only [mean, Finset.mul_sum]

theorem finite_expected_recurrence [DecidableEq V]
    (q : V → ℝ) (C : V → V → ℝ) (m : X → ℝ) (d r : X → V → ℝ)
    (hq : ∀ i, 0 ≤ q i) (h1 : ∑ i, q i = 1) (hm : ∀ x, 0 ≤ m x)
    (hr : ∀ x i, r x i ≤ ∑ j, C i j * d x j) (i : V) :
    scan q (mean m d) (mean m r) i ≤ step q C (mean m d) i := by
  rw [scan_value q _ _ h1 i]
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mean_redraw_le C m d r hm hr i) (hq i))

private theorem uniform_sum [Nonempty V] :
    (∑ _i : V, (Fintype.card V : ℝ)⁻¹) = 1 := by
  have h : Fintype.card V ≠ 0 := ne_of_gt Fintype.card_pos
  have h' : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast h
  simp [Finset.sum_const, nsmul_eq_mul, h']

theorem uniform_expected_recurrence [DecidableEq V] [Nonempty V]
    (C : V → V → ℝ) (m : X → ℝ) (d r : X → V → ℝ)
    (hm : ∀ x, 0 ≤ m x) (hr : ∀ x i, r x i ≤ ∑ j, C i j * d x j)
    (i : V) :
    scan (fun _ : V => (Fintype.card V : ℝ)⁻¹) (mean m d) (mean m r) i ≤
      (1 - (Fintype.card V : ℝ)⁻¹) * mean m d i +
      (Fintype.card V : ℝ)⁻¹ * (∑ j, C i j * mean m d j) := by
  exact finite_expected_recurrence (fun _ : V => (Fintype.card V : ℝ)⁻¹)
    C m d r (fun _ => by positivity) (uniform_sum (V := V)) hm hr i

-- A right certificate acts on an envelope p ≤ b • w.
theorem profile_step (q : V → ℝ) (C : V → V → ℝ) (w p : V → ℝ)
    (ρ b : ℝ) (hq : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)
    (hC : ∀ i j, 0 ≤ C i j) (hb : 0 ≤ b) (hp : ∀ j, p j ≤ b * w j)
    (hrow : ∀ i, (∑ j, C i j * w j) ≤ ρ * w i) (i : V) :
    step q C p i ≤ (1 - q i * (1 - ρ)) * (b * w i) := by
  have hs : (∑ j, C i j * p j) ≤ b * (ρ * w i) := by
    calc
      _ ≤ ∑ j, C i j * (b * w j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hp j) (hC i j)
      _ = b * (∑ j, C i j * w j) := by
        simp only [Finset.mul_sum, mul_left_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hrow i) hb
  calc
    step q C p i ≤ (1 - q i) * (b * w i) + q i * (b * (ρ * w i)) :=
      add_le_add (mul_le_mul_of_nonneg_left (hp i) (sub_nonneg.mpr (hq1 i)))
        (mul_le_mul_of_nonneg_left hs (hq i))
    _ = _ := by ring

private theorem exchange (b : V → ℝ) (C : V → V → ℝ) (p : V → ℝ) :
    (∑ i, b i * (∑ j, C i j * p j)) =
      ∑ j, (∑ i, b i * C i j) * p j := by
  calc
    _ = ∑ i, ∑ j, (b i * C i j) * p j := by
      simp only [Finset.mul_sum, mul_assoc]
    _ = ∑ j, ∑ i, (b i * C i j) * p j := by rw [Finset.sum_comm]
    _ = _ := by simp only [Finset.sum_mul]

theorem total_step (q : V → ℝ) (C : V → V → ℝ) (a p : V → ℝ) :
    total a (step q C p) = total (dual q C a) p := by
  unfold total step dual
  calc
    _ = (∑ i, ((1 - q i) * a i) * p i) +
          ∑ i, (a i * q i) * (∑ j, C i j * p j) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
      rw [exchange (fun i => a i * q i) C p]
      simp only [add_mul, Finset.sum_add_distrib]

theorem total_le (q : V → ℝ) (C : V → V → ℝ) (a p s : V → ℝ) (k : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hp : ∀ i, 0 ≤ p i)
    (hs : ∀ i, s i ≤ step q C p i) (hc : ∀ j, dual q C a j ≤ k * a j) :
    total a s ≤ k * total a p := by
  calc
    total a s ≤ total a (step q C p) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs i) (ha i)
    _ = total (dual q C a) p := total_step q C a p
    _ ≤ ∑ j, (k * a j) * p j :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hc j) (hp j)
    _ = _ := by simp only [total, Finset.mul_sum, mul_assoc]

theorem finite_expected_hamming [DecidableEq V]
    (q : V → ℝ) (C : V → V → ℝ) (m : X → ℝ) (d r : X → V → ℝ)
    (a : V → ℝ) (k : ℝ) (hq : ∀ i, 0 ≤ q i) (h1 : ∑ i, q i = 1)
    (hm : ∀ x, 0 ≤ m x) (hd : ∀ x i, 0 ≤ d x i)
    (hr : ∀ x i, r x i ≤ ∑ j, C i j * d x j)
    (ha : ∀ i, 0 ≤ a i) (hc : ∀ j, dual q C a j ≤ k * a j) :
    total a (scan q (mean m d) (mean m r)) ≤ k * total a (mean m d) := by
  refine total_le q C a (mean m d) _ k ha ?_
    (finite_expected_recurrence q C m d r hq h1 hm hr) hc
  intro i
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hm x) (hd x i)

theorem uniform_expected_hamming [DecidableEq V] [Nonempty V]
    (C : V → V → ℝ) (m : X → ℝ) (d r : X → V → ℝ) (a : V → ℝ) (ρ : ℝ)
    (hm : ∀ x, 0 ≤ m x) (hd : ∀ x i, 0 ≤ d x i)
    (hr : ∀ x i, r x i ≤ ∑ j, C i j * d x j) (ha : ∀ i, 0 ≤ a i)
    (hc : ∀ j, (∑ i, a i * C i j) ≤ ρ * a j) :
    total a (scan (fun _ : V => (Fintype.card V : ℝ)⁻¹)
        (mean m d) (mean m r)) ≤
      (1 - (Fintype.card V : ℝ)⁻¹ * (1 - ρ)) * total a (mean m d) := by
  let u : ℝ := (Fintype.card V : ℝ)⁻¹
  have hu : 0 ≤ u := by dsimp [u]; positivity
  refine finite_expected_hamming (fun _ : V => u) C m d r a (1 - u * (1 - ρ))
    (fun _ => hu) (uniform_sum (V := V)) hm hd hr ha ?_
  intro j
  change (1 - u) * a j + (∑ i, (a i * u) * C i j) ≤ _
  calc
    _ = (1 - u) * a j + u * (∑ i, a i * C i j) := by
      simp only [Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
    _ ≤ (1 - u) * a j + u * (ρ * a j) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (hc j) hu)
    _ = _ := by ring

theorem geometric_total (q : V → ℝ) (C : V → V → ℝ) (a : V → ℝ)
    (p : ℕ → V → ℝ) (k : ℝ) (hk : 0 ≤ k) (ha : ∀ i, 0 ≤ a i)
    (hp : ∀ t i, 0 ≤ p t i)
    (hs : ∀ t i, p (t + 1) i ≤ step q C (p t) i)
    (hc : ∀ j, dual q C a j ≤ k * a j) (t : ℕ) :
    total a (p t) ≤ k ^ t * total a (p 0) := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      total a (p (t + 1)) ≤ k * total a (p t) :=
        total_le q C a (p t) (p (t + 1)) k ha (hp t) (hs t) hc
      _ ≤ k * (k ^ t * total a (p 0)) := mul_le_mul_of_nonneg_left ih hk
      _ = _ := by rw [pow_succ]; ring

end TauCeti.ScanBound
```