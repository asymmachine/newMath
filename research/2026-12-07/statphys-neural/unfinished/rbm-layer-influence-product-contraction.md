For the hidden-then-visible sweep, let \(A\) have **hidden output, visible input** indices, and \(B\) have **visible output, hidden input** indices. Then the visible coordinate-influence matrix satisfies
\[
C(\mathrm{visibleChain})\ \le\ BA \qquad\text{entrywise}.
\]
In fact, one coupling of the two **whole visible rows** witnesses all the coordinate bounds simultaneously. The weighted Hamming contraction test is a **weighted column-sum test on \(BA\)**. In the second example below, weights \((11,3)\) give the sharp weighted Hamming factor \(18/23\), even though the unweighted column-sum test gives \(77/69>1\).

## 1. Finite sweep theorem and its coupling witness

Write \(J\) for the finite visible index set, \(I\) for the finite hidden index set, and identify `Bool` with \(\{0,1\}\). The source references in this section are in `TauCeti.RestrictedBoltzmannMachine`:

- In `Basic.lean`, `hiddenField_def`, `visibleField_def`, `hiddenKernel_real_setOf_eq_true`, and `visibleKernel_real_setOf_eq_true` identify the on-probabilities
  \[
  p_i(x)=\sigma\Big(c_i+\sum_j W_{ij}x_j\Big),\qquad
  s_k(h)=\sigma\Big(b_k+\sum_i W_{ik}h_i\Big).
  \]
  Crucially, `hiddenKernel_apply` and `visibleKernel_apply` identify the **product laws**, not only these one-coordinate marginals.
- In `BlockGibbs.lean` in `pr55023.diff`, `visibleChain_def` specifies the order, and `visibleChain_singleton` gives the singleton mass of the composition. In real probability notation this is
  \[
  Q(x,y)=\sum_h P_H(x,h)P_V(h,y).
  \]
  The source theorem is in extended nonnegative reals; the real identity follows because these are finite sums and products of finite probability masses.

Define the exact conditional influences by fixing all bits except the indicated input bit:
\[
 A_{ij}=\max_{x_{-j}}|p_i(x_{-j},1)-p_i(x_{-j},0)|,\qquad
 B_{ki}=\max_{h_{-i}}|s_k(h_{-i},1)-s_k(h_{-i},0)|.
\]
Here the \(0\) or \(1\) is inserted at the omitted coordinate. These are Bernoulli total variations, with convention \(\|\mu-\nu\|_{\rm TV}=\sup_E|\mu(E)-\nu(E)|\), so there is no factor of two.

Let \(e_j(x,\bar x)=\mathbf 1_{\{x_j\ne\bar x_j\}}\). For **every** \(x,\bar x\) there is a coupling \(Y,\bar Y\) of \(Q(x,\cdot),Q(\bar x,\cdot)\) such that
\[
 \Pr(Y_k\ne\bar Y_k)\ \le\ \sum_j (BA)_{kj} e_j(x,\bar x)
 \quad\text{for every } k.                                      \tag{1}
\]

**Proof.** Flip the differing coordinates between \(x\) and \(\bar x\), each once, in any order. The triangle inequality along that path gives
\[
 |p_i(x)-p_i(\bar x)|\le\sum_j A_{ij}e_j(x,\bar x).
 \tag{2}
\]
The same argument on the hidden cube gives
\[
 |s_k(h)-s_k(\bar h)|\le\sum_i B_{ki}e_i(h,\bar h).
 \tag{3}
\]

For \(a,b\in[0,1]\), use the following mass table on a pair of bits, with row and column order \(0,1\):
\[
 T_{a,b}=
 \begin{pmatrix}
  1-\max(a,b)&(b-a)_+\\
  (a-b)_+&\min(a,b)
 \end{pmatrix}.
\]
Its entries are nonnegative, its row sums are \((1-a,a)\), its column sums are \((1-b,b)\), and its off-diagonal mass is \(|a-b|\). Now define
\[
 \begin{aligned}
 G(h,\bar h)&=\prod_i T_{p_i(x),p_i(\bar x)}(h_i,\bar h_i),\\
 F_{h,\bar h}(y,\bar y)&=\prod_k T_{s_k(h),s_k(\bar h)}(y_k,\bar y_k),\\
 L(h,\bar h,y,\bar y)&=G(h,\bar h)F_{h,\bar h}(y,\bar y).
 \end{aligned}                                                   \tag{4}
\]
These formulas are the finite coupling witness. Indeed, summing a product table over its second configuration takes the product of its row sums. Hence \(G\) has first marginal \(P_H(x,\cdot)\), and \(F_{h,\bar h}\) has first marginal \(P_V(h,\cdot)\), independent of \(\bar h\). In particular \(L\) has mass one and
\[
 \sum_{h,\bar h,\bar y}L(h,\bar h,y,\bar y)
 =\sum_h P_H(x,h)P_V(h,y)=Q(x,y).
\]
Column sums give the second visible marginal \(Q(\bar x,\cdot)\) in exactly the same way.

Let \((H,\bar H,Y,\bar Y)\) have law \(L\). Summing the unused coordinate-pair tables to one gives
\[
 \Pr(H_i\ne\bar H_i)=|p_i(x)-p_i(\bar x)|,\qquad
 \Pr(Y_k\ne\bar Y_k)=\sum_{h,\bar h}G(h,\bar h)|s_k(h)-s_k(\bar h)|.
\]
Insert (3) in the second identity, interchange finite sums, and apply (2) to the first identity:
\[
 \Pr(Y_k\ne\bar Y_k)
 \le \sum_i B_{ki}\Pr(H_i\ne\bar H_i)
 \le \sum_j\Big(\sum_i B_{ki}A_{ij}\Big)e_j(x,\bar x).
\]
This proves (1). The product at the visible stage is **conditional on the hidden pair**; there is no assumption that a visible row of \(Q\) is itself a product. \(\square\)

For clarity, \(C(Q)_{kj}\) is the maximum over visible inputs agreeing off \(j\) of the TV distance between their laws of output bit \(k\). For any bit coupling this TV distance is at most the disagreement probability. Taking the single-input-bit case of (1) proves \(C(Q)_{kj}\le(BA)_{kj}\). More generally, if \(\delta_k f\) is the maximum change of a real observable when only bit \(k\) changes, telescoping \(f\) between the **coupled outputs** gives
\[
 \delta_j(Qf)\le\sum_k (BA)_{kj}\,\delta_k f .
\]

There is also a parameter-only bound if enumerating the maxima is undesirable. Set \(D_{ij}=\tanh(|W_{ij}|/4)\). For a logit increment of magnitude \(u\) and midpoint \(z\), direct substitution of the sigmoid gives
\[
 \sigma(z+u/2)-\sigma(z-u/2)
 =\frac{\sinh(u/2)}{\cosh z+\cosh(u/2)}
 \le \tanh(u/4)\le u/4.
\]
The first inequality is attained at \(z=0\); the final inequality follows from \(\tanh(0)=0\) and \(\tanh'\le1\). Thus \(A\le D,\ B\le D^{\mathsf T}\), and \(BA\le D^{\mathsf T}D\). The exact \(A,B\) retain information about which midpoints the biases and other bits actually allow.

## 2. Weighted Hamming certificate

Let \(M=BA\). Choose positive visible weights \(w_j\), and set
\[
 d_w(x,\bar x)=\sum_j w_j e_j(x,\bar x),\qquad
 \|u\|_{1,w}=\sum_j w_j|u_j|,\qquad
 r_w=\max_j\frac{\sum_k w_k M_{kj}}{w_j}.
 \tag{5}
\]
Assume \(J\ne\varnothing\) for the maximum; with no visible sites there is just one visible state. For \(M\ge0\), \(r_w\) is precisely its induced \(\ell^1(w)\) norm: the triangle inequality gives the upper bound and a coordinate vector in a maximizing column gives equality. In particular it is enough to certify \(M^{\mathsf T}w\le r w\). By (1),
\[
 \mathbb E\,d_w(Y,\bar Y)
 \le \sum_j (M^{\mathsf T}w)_j e_j(x,\bar x)
 \le r\,d_w(x,\bar x).                                        \tag{6}
\]
No separate contraction of either half-sweep is required.

One explicit weight-selection rule beyond the examples is the following finite test. If for some \(m\ge1\),
\((M^{\mathsf T})^m\mathbf1\le s\mathbf1\) with \(0\le s<1\), choose
\[
 w=\sum_{\ell=0}^{m-1}(M^{\mathsf T})^\ell\mathbf1,\qquad
 r=1-\frac{1-s}{\max_j w_j}.
\]
Then \(w\ge\mathbf1\), and cancellation of successive powers gives
\(M^{\mathsf T}w\le w-(1-s)\mathbf1\le r w\), with \(0\le r<1\).

Let \(W_{d_w}\) denote minimum expected \(d_w\) over couplings. Mixing (4) against an optimal input coupling gives \(W_{d_w}(\mu Q,\nu Q)\le r W_{d_w}(\mu,\nu)\). Iteration therefore gives a rate for the actual visible marginal \(\pi=\mathrm{visibleLaw}\), invariant by `isReversible_visibleChain` in the supplied diff:
\[
 \|\mu Q^t-\pi\|_{\rm TV}
 \le \min\left\{1,\frac{r^t W_{d_w}(\mu,\pi)}{\min_j w_j}\right\}
 \le \min\left\{1,\frac{\sum_j w_j}{\min_j w_j}\,r^t\right\}.
 \tag{7}
\]
Here \(d_w\ge(\min_j w_j)\mathbf1_{\{x\ne\bar x\}}\). In particular, \(r\) is a geometric **rate** in TV; it need not be a one-step TV contraction coefficient with prefactor one.

## 3. Two exact \(2\)-visible, \(2\)-hidden comparisons

For comparison, the **best** minorization \(Q(x,\cdot)\ge\epsilon U(\cdot)\) by the uniform law on the four visible states has \(\epsilon_U=4\min_{x,y}Q(x,y)\). Its TV factor is \(1-\epsilon_U\), by writing each row as \(\epsilon_U U+(1-\epsilon_U)R_x\). Even if the common law is allowed to be nonuniform, the largest common mass is \(\epsilon_*=\sum_y\min_x Q(x,y)\): every common subprobability is bounded by these column minima and the minima themselves define one.

**Example 1: independent bit channels.** Take \(W=2\log(3)\,\mathrm{Id}_2\), and every bias equal to \(-\log 3\). Each half-sweep bit channel has on-probabilities \(1/4,3/4\) at inputs \(0,1\). Thus \(A=B=\tfrac12\mathrm{Id}_2\), and \(w=(1,1)\) gives \(r=1/4\). The visible row is a product of two channels each flipping its input with probability \(2(1/4)(3/4)=3/8\). A single input flip changes the corresponding output on-probability by \(1/4\), so the Hamming bound is sharp. Every target has minimum mass \((3/8)^2\), attained at its bitwise opposite. Hence
\[
 1-\epsilon_U=1-\epsilon_* = 1-4(3/8)^2=7/16>1/4 .
\]

**Example 2: a dense RBM where weighting changes the verdict.** Take both rows of \(W\) equal to \((\log45,\log5)\), hidden biases \(-\log15\), and visible biases \((-\log45,-\log5)\). Both hidden bits have common on-probability \(p(x)\), with
\[
 \begin{array}{c|rrrr}
 x&00&10&01&11\\\hline
 p(x)&1/16&3/4&1/4&15/16
 \end{array}
 \qquad
 p(x)=\frac{1+11x_1+3x_2}{16}.
\]
Writing \(S=h_1+h_2\), the two visible on-probabilities are
\[
 s_1(h)=1/46+(11/23)S,\qquad s_2(h)=1/6+S/3.
\]
Consequently
\[
 A=\begin{pmatrix}11/16&3/16\\11/16&3/16\end{pmatrix},\quad
 B=\begin{pmatrix}11/23&11/23\\1/3&1/3\end{pmatrix},\quad
 M=\begin{pmatrix}121/184&33/184\\11/24&1/8\end{pmatrix}.
\]
The first column sums to \(77/69>1\). But choose **\(w=(11,3)\)**. Then \(w^{\mathsf T}M=(18/23)w^{\mathsf T}\). Moreover, conditional expectation of the affine visible probabilities gives \(\mathbb E[Y\mid x]=a+Mx\) for a constant vector \(a\). Thus \(C(Q)=M\) here. For ordered inputs \(x\le\bar x\), the difference in expectations of \(g(y)=11y_1+3y_2\) is exactly \((18/23)d_w(x,\bar x)\). Since \(|g(y)-g(\bar y)|\le d_w(y,\bar y)\), **no coupling** can improve (6) for these pairs. This sharpness does not come from output independence: for instance \(\operatorname{Cov}(Y_1,Y_2\mid x)=(11/23)(1/3)\operatorname{Var}(S\mid x)>0\).

The minorization can also be computed exactly. Given \(x\), \(S\) is binomial with parameters \(2,p(x)\). For target \(11\), the three conditional masses at \(S=0,1,2\), multiplied by \(276\), are \((1,69,225)\); for \(00\) they are reversed. The \(11\) probability is increasing in \(p\) (couple each hidden bit monotonically), so its minimum is at \(p=1/16\), giving
\[
 \frac{225+2\cdot15\cdot69+225}{256\cdot276}=\frac{105}{2944}.
\]
The \(00\) minimum is the same. For the mixed targets the triples are \((5,69,45)\) and its reverse. Their binomial averages are concave quadratics in \(p\), since \(5-2\cdot69+45<0\); their minima are at endpoints. The smaller endpoint value is
\[
 \frac{225\cdot5+2\cdot15\cdot69+45}{256\cdot276}=\frac{135}{2944}.
\]
Therefore
\[
 \underbrace{18/23}_{\text{weighted Hamming}}
 \;<\; \underbrace{77/92}_{1-\epsilon_*}
 \;<\; \underbrace{631/736}_{1-\epsilon_U}.
\]
The distinction between metrics matters in this very example: between inputs \(00,11\), the change in the on-probability of visible bit 1 is \((22/23)(15/16-1/16)=77/92\). So \(18/23\) really would be false as a worst-pair one-step TV bound, despite being the sharp factor in (6) and yielding the better exponential rate in (7).

**Limit of the certificate.** Even positivity of *every* transition does not guarantee that this matrix test succeeds. For another \(2\)-by-\(2\) RBM, take all weights \(2\log4\) and all biases \(-\log4\). In either layer the on-probabilities at opposite-layer bit counts \(0,1,2\) are \(1/5,4/5,64/65\). Thus every entry of \(A,B\) is \(3/5\), and \(M\mathbf1=(36/25)\mathbf1\). Multiplying a putative \(w^{\mathsf T}M\le r w^{\mathsf T}\) by \(\mathbf1\) forces \(r\ge36/25\) for every positive \(w\). Nevertheless the visible transition masses are positive, as also guaranteed by `visibleChain_singleton_pos`. Failure of the influence test is not failure of finite-chain mixing.

## 4. Lean 4.33.1 finite matrix core

The following is standalone Lean source targeting Lean 4.33.1 with Mathlib. Matrices are written as entry functions so that composition order and the column certificate are visible in the statements. `two_steps` takes **half-step** inequalities, not the desired composed inequality. `hamming_two_steps` specializes the input vector to bit mismatches, and `ex_columns` gives the rational certificate from Example 2. No compilation log is supplied or claimed.

```lean
import Mathlib

noncomputable section

open scoped BigOperators

namespace TauCeti.RestrictedBoltzmannMachine.SweepBound

variable {V H K : Type*}

/-- Output-by-input matrix acting on a column. -/
def mv [Fintype V] (A : H → V → ℝ) (x : V → ℝ) (i : H) : ℝ :=
  ∑ j, A i j * x j

/-- First A, then B. -/
def comp [Fintype H] (B : K → H → ℝ) (A : H → V → ℝ)
    (k : K) (j : V) : ℝ :=
  ∑ i, B k i * A i j

def cost [Fintype V] (w x : V → ℝ) : ℝ :=
  ∑ j, w j * x j

def bitDiff (v u : V → Bool) (j : V) : ℝ :=
  if v j = u j then 0 else 1

def wham [Fintype V] (w : V → ℝ) (v u : V → Bool) : ℝ :=
  cost w (bitDiff v u)

theorem comp_nonneg [Fintype H]
    (B : K → H → ℝ) (A : H → V → ℝ)
    (hB : ∀ k i, 0 ≤ B k i) (hA : ∀ i j, 0 ≤ A i j)
    (k : K) (j : V) : 0 ≤ comp B A k j := by
  unfold comp
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hB k i) (hA i j)

theorem mv_comp [Fintype V] [Fintype H]
    (B : K → H → ℝ) (A : H → V → ℝ) (x : V → ℝ) (k : K) :
    mv B (mv A x) k = mv (comp B A) x k := by
  classical
  simp only [mv, comp, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

/-- Only the outer matrix needs a sign hypothesis in this substitution. -/
theorem two_steps [Fintype V] [Fintype H]
    (B : K → H → ℝ) (A : H → V → ℝ)
    (x : V → ℝ) (y : H → ℝ) (z : K → ℝ)
    (hB : ∀ k i, 0 ≤ B k i)
    (hy : ∀ i, y i ≤ mv A x i) (hz : ∀ k, z k ≤ mv B y k)
    (k : K) : z k ≤ mv (comp B A) x k := by
  calc
    z k ≤ mv B y k := hz k
    _ ≤ mv B (mv A x) k := by
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hy i) (hB k i)
    _ = mv (comp B A) x k := mv_comp B A x k

theorem cost_mv [Fintype V] [Fintype K]
    (M : K → V → ℝ) (w : K → ℝ) (x : V → ℝ) :
    cost w (mv M x) = ∑ j, (∑ k, w k * M k j) * x j := by
  classical
  simp only [cost, mv, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

/-- Rectangular weighted column test, on a nonnegative input vector. -/
theorem cost_of_columns [Fintype V] [Fintype K]
    (M : K → V → ℝ) (a : V → ℝ) (b : K → ℝ)
    (x : V → ℝ) (z : K → ℝ) (r : ℝ)
    (hb : ∀ k, 0 ≤ b k) (hx : ∀ j, 0 ≤ x j)
    (hz : ∀ k, z k ≤ mv M x k)
    (hc : ∀ j, (∑ k, b k * M k j) ≤ r * a j) :
    cost b z ≤ r * cost a x := by
  classical
  calc
    cost b z ≤ cost b (mv M x) := by
      exact Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (hz k) (hb k)
    _ = ∑ j, (∑ k, b k * M k j) * x j := cost_mv M b x
    _ ≤ ∑ j, (r * a j) * x j := by
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hc j) (hx j)
    _ = r * cost a x := by
      simp only [cost, Finset.mul_sum, mul_assoc]

/-- y and z are the intermediate and final disagreement-probability vectors
    in the application. The algebra also allows zero weights. -/
theorem hamming_two_steps [Fintype V] [Fintype H]
    (B : V → H → ℝ) (A : H → V → ℝ)
    (w : V → ℝ) (v u : V → Bool) (y : H → ℝ) (z : V → ℝ) (r : ℝ)
    (hB : ∀ k i, 0 ≤ B k i) (hw : ∀ j, 0 ≤ w j)
    (hy : ∀ i, y i ≤ mv A (bitDiff v u) i)
    (hz : ∀ k, z k ≤ mv B y k)
    (hc : ∀ j, (∑ k, w k * comp B A k j) ≤ r * w j) :
    cost w z ≤ r * wham w v u := by
  have hd (j : V) : 0 ≤ bitDiff v u j := by
    by_cases h : v j = u j <;> simp [bitDiff, h]
  exact cost_of_columns (comp B A) w w (bitDiff v u) z r hw hd
    (two_steps B A (bitDiff v u) y z hB hy hz) hc

-- Example 2, with the first visible coordinate indexed by 0.
def exA (_i j : Fin 2) : ℝ := if j = 0 then 11 / 16 else 3 / 16
def exB (k _i : Fin 2) : ℝ := if k = 0 then 11 / 23 else 1 / 3
def exW (j : Fin 2) : ℝ := if j = 0 then 11 else 3

theorem ex_columns (j : Fin 2) :
    (∑ k, exW k * comp exB exA k j) = (18 / 23 : ℝ) * exW j := by
  fin_cases j <;> norm_num [comp, exA, exB, exW, Fin.sum_univ_two]

end TauCeti.RestrictedBoltzmannMachine.SweepBound
```

The formalization boundary is at `hy` and `hz`: the Lean core composes and weights them; equations (2)–(4) prove them mathematically for the supplied RBM kernels and identify the two visible marginals. The code does not declare a Mathlib coupling measure or a kernel-level Wasserstein theorem. The source’s `visibleChain_singleton` is the bridge to this particular sweep; neither positivity nor the single-site `MeasureTheory.Measure.invariant_gibbsSweep` in the other diff supplies the coupling.