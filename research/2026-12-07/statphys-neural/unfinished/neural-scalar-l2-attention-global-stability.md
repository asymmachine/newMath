## 1. The scalar global-stability theorem

Write \(N\) for the number of tokens. For \(N\ge 1\), define
\[
 p_{ij}(x)=\frac{\exp(-(x_j-x_i)^2)}
                 {\sum_{k=1}^N\exp(-(x_k-x_i)^2)},\qquad
 F_i(x)=\sum_{j=1}^N p_{ij}(x)x_j .
\]

**Theorem.** Suppose \(c\in\mathbb R\) and
\[
 N-1\le c e^{c+1}.
 \tag{1}
\]
Then \(c\ge0\), \(F:\mathbb R^N\to\mathbb R^N\) is smooth, and, uniformly over all \(x\in\mathbb R^N\) and all rows \(i\),
\[
 \boxed{\ \sum_{j=1}^N\left|\frac{\partial F_i}{\partial x_j}(x)\right|
          \le 1+4c.\ }
 \tag{2}
\]
Consequently, for every \(x,y\in\mathbb R^N\),
\[
 \boxed{\ \|F(x)-F(y)\|_\infty
          \le(1+4c)\|x-y\|_\infty,\ }
 \tag{3}
\]
and
\[
 \boxed{\ \|F(x)-F(y)\|_2
          \le\sqrt N(1+4c)\|x-y\|_2.\ }
 \tag{4}
\]

There is **no bounded-input assumption**. The anchor \(x_i\) is one of the keys, and the values are the same input scalars.

This is the \(D=m=1,\ W=(1)\) head in the supplied roadmap §2.5. It is not a claim about a general multihead architecture.

### Source references and scope

The relevant exact supplied references are:

- `TauCeti.hasFDerivAt_softmax`,
  `TauCeti.softmaxJacobian_action`, and
  `TauCeti.fderiv_softmax_apply` in `SoftmaxJacobian.lean`;
- `TauCeti.gaussianMoment_le`,
  `TauCeti.gaussian_parameter_nonneg`, and
  `TauCeti.gaussian_budget_zero_iff` in
  `GaussianAttentionMomentCandidate.lean`;
- roadmap §2.5: the scalar specializations of equations (25), (26), and inequality (33), and the moment route attributed there to Appendix F.2.1, Lemmas F.3–F.4.

The proof below is independent mathematical reasoning, including a proof of the needed Gaussian moment inequality. Thus its mathematical validity does not depend on the candidate Lean file having compiled.

---

## 2. Complete proof

Fix a row \(i\), and abbreviate
\[
 p_j=p_{ij}(x),\qquad d_j=x_j-x_i,\qquad
 \mu=\sum_jp_jd_j,
\]
\[
 M=\sum_jp_jd_j^2,\qquad
 V=\sum_jp_j(d_j-\mu)^2=M-\mu^2.
\]
Here \(p_j>0,\ \sum_jp_j=1,\ d_i=0\), and
\[
 F_i(x)=x_i+\mu.
\]

### 2.1 Anchored Gaussian second moment

We first prove
\[
 0\le V\le M\le c.
 \tag{5}
\]

For arbitrary real \(t,c\), the inequality \(1+u\le e^u\), with
\(u=t-c-1\), gives
\[
 t-c\le e^{t-c-1}.
\]
Multiplying by \(e^{-t}>0\),
\[
 (t-c)e^{-t}\le e^{-(c+1)}.
 \tag{6}
\]

Apply this to \(t=d_j^2\) for \(j\ne i\). The distinguished summand is instead exactly
\[
 (d_i^2-c)e^{-d_i^2}=-c.
\]
Therefore
\[
\begin{aligned}
 \sum_j(d_j^2-c)e^{-d_j^2}
 &\le -c+(N-1)e^{-(c+1)}\\
 &\le0
\end{aligned}
\]
by (1). Dividing by the positive partition function proves \(M\le c\).

Also,
\[
 \sum_jp_j(d_j-\mu)^2
 =M-2\mu\sum_jp_jd_j+\mu^2\sum_jp_j
 =M-\mu^2.
\]
Thus \(0\le V\le M\), proving (5).

For \(N\ge1\), (1) itself forces \(c\ge0\): its left side is nonnegative and \(e^{c+1}>0\).

**Why the anchor matters:** it supplied the exact negative term \(-c\), not merely another upper bound from (6). Without an anchored zero energy, the corresponding moment assertion is false; the supplied candidate's constant-energy counterexample already demonstrates this.

### 2.2 Actual differentiation of the softmax-weighted values

Let \(h\in\mathbb R^N\). For the logits
\[
 \ell_j(x)=-(x_j-x_i)^2
\]
the directional derivative is
\[
 D\ell_j(x)[h]=-2d_j(h_j-h_i).
 \tag{7}
\]

The actual softmax derivative from the supplied source is
\[
 Dp_j(x)[h]
 =p_j\left(D\ell_j(x)[h]
             -\sum_kp_kD\ell_k(x)[h]\right).
\]
Differentiating both the probabilities **and the values** gives
\[
\begin{aligned}
 DF_i(x)[h]
 &=\sum_jp_jh_j+\sum_jx_jDp_j(x)[h]\\
 &=\sum_jp_jh_j+
     \sum_jp_j(x_j-F_i(x))D\ell_j(x)[h]\\
 &=\sum_jp_jh_j
     -2\sum_jp_j(d_j-\mu)d_j(h_j-h_i).
\end{aligned}
\]
Since
\[
 \sum_jp_j(d_j-\mu)d_j=M-\mu^2=V,
\]
we obtain the exact formula
\[
 \boxed{
 DF_i(x)[h]
 =\sum_jp_j\bigl(1-2(d_j-\mu)d_j\bigr)h_j+2Vh_i.
 }
 \tag{8}
\]

In particular,
\[
 \boxed{
 J_{ij}
 =p_j\bigl(1-2(d_j-\mu)d_j\bigr)
       +2V\,\mathbf1_{\{j=i\}}.
 }
 \tag{9}
\]
Because \(d_i=0\), this says
\[
 J_{ii}=p_i+2V,
 \qquad
 J_{ij}=p_j-2p_j(d_j-\mu)d_j\quad(j\ne i).
\]
These are precisely the relevant scalar forms of the roadmap's block formulas.

Notice the two separate factors of \(2\):

1. differentiating the squared distance produces the factor \(2\) in the key term;
2. moving the query anchor produces the additional \(2Vh_i\).

Neither may be dropped.

### 2.3 Uniform row-\(\ell_1\) bound

Put
\[
 S=\sum_jp_j|d_j-\mu|\,|d_j|.
\]
From (9), nonnegativity of \(p_j,V\), and the triangle inequality,
\[
 \sum_j|J_{ij}|\le1+2V+2S.
 \tag{10}
\]

Weighted Cauchy–Schwarz gives \(S\le\sqrt{VM}\le c\), immediately proving (2).

For the Lean proof below, an equivalent bound avoiding square roots is convenient. The elementary inequality \(2|ab|\le a^2+b^2\) gives
\[
 2S\le V+M.
\]
Hence
\[
 \sum_j|J_{ij}|
 \le1+3V+M
 \le1+4c.
\]
This proves (2) with all constants accounted for.

As another consistency check, (9) gives
\[
 \sum_jJ_{ij}=1.
\]
This agrees with the exact translation equivariance
\(F(x+a\mathbf1)=F(x)+a\mathbf1\).

### 2.4 From derivatives to the actual global map

The partition function is everywhere positive, so \(F\) is smooth.

For \(z(t)=x+t(y-x)\), \(0\le t\le1\), (2) implies
\[
 \left|\frac{d}{dt}F_i(z(t))\right|
 \le\sum_j|J_{ij}(z(t))|\,|y_j-x_j|
 \le(1+4c)\|y-x\|_\infty.
\]
Integrating and taking the maximum over \(i\) proves (3).

Finally,
\[
\begin{aligned}
 \|F(x)-F(y)\|_2
 &\le\sqrt N\,\|F(x)-F(y)\|_\infty\\
 &\le\sqrt N(1+4c)\|x-y\|_\infty\\
 &\le\sqrt N(1+4c)\|x-y\|_2,
\end{aligned}
\]
which proves (4).

For every finite \(N\ge1\), an admissible \(c\) exists—for example \(c=N-1\). The smallest admissible nonnegative \(c\) is the unique solution of
\(c e^{c+1}=N-1\). Sharpness of the moment bound does **not** establish sharpness of \(1+4c\).

---

## 3. Boundary cases and exact two-token check

### \(N=1\)

The only weight is \(1\), so \(F(x)=x\). The budget forces \(c\ge0\), and \(c=0\) is admissible. The resulting constant \(1\) is exact.

### \(c=0\)

For \(N\ge1\), the budget becomes \(N-1\le0\), so it holds exactly when \(N=1\).

### \(N=0\)

The input and output spaces each have one element. The map is \(0\)-Lipschitz and the row assertion is vacuous.

If the budget is written using the real expression \((N:\mathbb R)-1\), it does **not** force \(c\ge0\) when \(N=0\). Accordingly, one should not form an `ℝ≥0` Lipschitz constant from \(1+4c\) without a nonnegativity proof. The direct numerical max-norm inequality is still \(0\le(1+4c)0=0\).

### Exact \(N=2\) calculation

Let \(x=(a,a+d)\) and
\[
 q=\frac1{1+e^{d^2}}.
\]
Then
\[
 F(x)=\bigl(a+qd,\ a+(1-q)d\bigr).
\]
Set
\[
 b=q\bigl(1-2(1-q)d^2\bigr).
\]
Direct differentiation gives
\[
 \boxed{
 J(x)=
 \begin{pmatrix}
  1-b&b\\
  b&1-b
 \end{pmatrix}.
 }
\]
Since \(b\le q\le\frac12\), its exact max-norm operator norm is
\[
 \boxed{
 \|J(x)\|_{\infty\to\infty}
 =1+2\max\{0,-b\}.
 }
\]

For example, at \(d=1\),
\[
 b=\frac{1-e}{(1+e)^2}<0,\qquad
 \|J(x)\|_{\infty\to\infty}
 =1+\frac{2(e-1)}{(1+e)^2}>1.
\]
Thus the map is not globally nonexpansive. At \(d=0\), its Jacobian has every entry \(1/2\), as required.

### This is not standard dot-product attention

For comparison, let
\[
 G_i(x)=\sum_j\operatorname{softmax}_j(x_ix_j)x_j.
\]
At the two-token input \((0,R)\),
\[
 \frac{\partial G_1}{\partial x_1}(0,R)
 =\frac12+\frac{R^2}{4}.
\]
The direct value derivative contributes \(1/2\), and differentiation of the query logits contributes \(R^2/4\). Consequently this standard scalar dot-product map has unbounded Jacobian and is not globally Lipschitz.

---

## 4. Lean artifact: actual derivative, row bound, and global max-norm theorem

**Validation status: uncompiled.** No Lean 4.33.1 compilation logs were supplied or produced here. The following is a complete proof-script candidate, not a kernel-validation claim. It contains no `sorry`, no new axioms, and no assumed final Jacobian bound.

Its project dependencies are the two supplied modules. In particular, importing the Gaussian candidate is not evidence that that candidate has passed the kernel.

The code establishes:

1. a finite weighted algebra inequality;
2. the actual derivative of the defined scalar attention, by composition with `hasFDerivAt_softmax`;
3. the actual row-derivative \(\ell_1\) bound;
4. an operator-norm bound and a global `LipschitzWith` theorem for the ordinary finite Pi-space norm, which is the max norm.

The Euclidean consequence above is mathematically proved but is not included in this Lean artifact.

```lean
import Mathlib
import SoftmaxJacobian
import GaussianAttentionMomentCandidate

noncomputable section

open scoped BigOperators
open ContinuousLinearMap

namespace TauCeti

attribute [local instance] Classical.propDecidable

variable {ι : Type*} [Fintype ι]

/-! Finite weighted algebra. -/

def scalarWMean (p d : ι → ℝ) : ℝ :=
  ∑ j, p j * d j

def scalarWSecond (p d : ι → ℝ) : ℝ :=
  ∑ j, p j * d j ^ 2

def scalarWVar (p d : ι → ℝ) : ℝ :=
  scalarWSecond p d - scalarWMean p d ^ 2

def scalarRowCoeff (p d : ι → ℝ) (i j : ι) : ℝ :=
  p j * (1 - 2 * (d j - scalarWMean p d) * d j) +
    if j = i then 2 * scalarWVar p d else 0

theorem scalar_variance_identity
    (p d : ι → ℝ) (hs : ∑ j, p j = 1) :
    (∑ j, p j * (d j - scalarWMean p d) ^ 2) =
      scalarWVar p d := by
  calc
    _ = ∑ j,
        (p j * d j ^ 2 -
          (2 * scalarWMean p d) * (p j * d j) +
          scalarWMean p d ^ 2 * p j) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = scalarWVar p d := by
      simp only [Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, hs, mul_one]
      unfold scalarWVar scalarWSecond scalarWMean
      ring

theorem scalarRowCoeff_sum
    (p d v : ι → ℝ) (i : ι) :
    (∑ j, scalarRowCoeff p d i j * v j) =
      (∑ j,
        p j * (1 - 2 * (d j - scalarWMean p d) * d j) * v j) +
        2 * scalarWVar p d * v i := by
  simp [scalarRowCoeff, add_mul, Finset.sum_add_distrib, ite_mul]

/--
Algebraic simplification of the actual product/softmax derivative.
The slope of logit j is -2*d_j*(v_j-v_i).
-/
theorem scalar_weighted_raw_derivative
    (p d v : ι → ℝ) (i : ι) (a : ℝ)
    (hs : ∑ j, p j = 1) :
    (∑ j,
      ((a + d j) *
          (p j * (-2 * d j * (v j - v i)) -
            p j * (∑ k, p k * (-2 * d k * (v k - v i)))) +
        p j * v j) =
      (∑ j,
        p j * (1 - 2 * (d j - scalarWMean p d) * d j) * v j) +
        2 * scalarWVar p d * v i := by
  let m := scalarWMean p d
  let M := scalarWSecond p d
  let T : ℝ := ∑ j, p j * d j * v j
  let U : ℝ := ∑ j, p j * d j ^ 2 * v j
  let B : ℝ := ∑ j, p j * v j
  let s : ℝ := ∑ j, p j * (-2 * d j * (v j - v i))

  have hslope : s = -2 * T + (2 * v i) * m := by
    change (∑ j, p j * (-2 * d j * (v j - v i))) = _
    calc
      _ = ∑ j,
          (-2 * (p j * d j * v j) +
            (2 * v i) * (p j * d j)) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        rfl

  have hraw :
      (∑ j,
        (a + d j) *
            (p j * (-2 * d j * (v j - v i)) - p j * s) +
          p j * v j) =
        B - 2 * a * T + 2 * a * v i * m -
          2 * U + 2 * v i * M - a * s - s * m := by
    calc
      _ = ∑ j,
          (p j * v j -
            (2 * a) * (p j * d j * v j) +
            (2 * a * v i) * (p j * d j) -
            2 * (p j * d j ^ 2 * v j) +
            (2 * v i) * (p j * d j ^ 2) -
            (a * s) * p j -
            s * (p j * d j)) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib,
          Finset.sum_sub_distrib, ← Finset.mul_sum, hs, mul_one]
        dsimp [B, T, U, m, M]
        ring

  have hbase :
      (∑ j, p j * (1 - 2 * (d j - m) * d j) * v j) =
        B - 2 * U + 2 * m * T := by
    calc
      _ = ∑ j,
          (p j * v j -
            2 * (p j * d j ^ 2 * v j) +
            (2 * m) * (p j * d j * v j)) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib,
          Finset.sum_sub_distrib, ← Finset.mul_sum]
        rfl

  change
    (∑ j,
      (a + d j) *
          (p j * (-2 * d j * (v j - v i)) - p j * s) +
        p j * v j) =
      (∑ j, p j * (1 - 2 * (d j - m) * d j) * v j) +
        2 * (M - m ^ 2) * v i
  rw [hraw, hbase, hslope]
  ring

/--
The row inequality, proved from positivity, normalization, and
the second-moment bound; not assumed as a Jacobian estimate.
-/
theorem scalarRowCoeff_l1_le
    (p d : ι → ℝ) (i : ι) (c : ℝ)
    (hp : ∀ j, 0 ≤ p j)
    (hs : ∑ j, p j = 1)
    (hM : scalarWSecond p d ≤ c) :
    (∑ j, |scalarRowCoeff p d i j|) ≤ 1 + 4 * c := by
  have hV0 : 0 ≤ scalarWVar p d := by
    rw [← scalar_variance_identity p d hs]
    exact Finset.sum_nonneg
      (fun j _ ↦ mul_nonneg (hp j) (sq_nonneg _))

  have hVM : scalarWVar p d ≤ scalarWSecond p d := by
    unfold scalarWVar
    nlinarith only [sq_nonneg (scalarWMean p d)]

  have hYoungTerm (j : ι) :
      2 * p j * |(d j - scalarWMean p d) * d j| ≤
        p j * (d j - scalarWMean p d) ^ 2 +
          p j * d j ^ 2 := by
    have h :
        2 * |(d j - scalarWMean p d) * d j| ≤
          (d j - scalarWMean p d) ^ 2 + d j ^ 2 := by
      rw [abs_mul]
      nlinarith only [
        sq_nonneg (|d j - scalarWMean p d| - |d j|),
        sq_abs (d j - scalarWMean p d), sq_abs (d j)]
    have hm := mul_le_mul_of_nonneg_left h (hp j)
    nlinarith only [hm]

  have hYoung :
      2 * (∑ j, p j * |(d j - scalarWMean p d) * d j|) ≤
        scalarWVar p d + scalarWSecond p d := by
    calc
      _ = ∑ j,
          2 * p j * |(d j - scalarWMean p d) * d j| := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ ∑ j,
          (p j * (d j - scalarWMean p d) ^ 2 +
            p j * d j ^ 2) :=
        Finset.sum_le_sum (fun j _ ↦ hYoungTerm j)
      _ = _ := by
        rw [Finset.sum_add_distrib,
          scalar_variance_identity p d hs]
        rfl

  have hbase (j : ι) :
      |p j * (1 - 2 * (d j - scalarWMean p d) * d j)| ≤
        p j + 2 * p j * |(d j - scalarWMean p d) * d j| := by
    calc
      _ = p j * |1 + -(2 * ((d j - scalarWMean p d) * d j))| := by
        rw [abs_mul, abs_of_nonneg (hp j)]
        congr 1
        congr 1
        ring
      _ ≤ p j *
          (|1| + |-(2 * ((d j - scalarWMean p d) * d j))|) :=
        mul_le_mul_of_nonneg_left (abs_add _ _) (hp j)
      _ = _ := by
        norm_num [abs_mul]
        <;> ring

  have hdelta (j : ι) :
      0 ≤ (if j = i then 2 * scalarWVar p d else 0) := by
    split_ifs <;> positivity

  have hpoint (j : ι) :
      |scalarRowCoeff p d i j| ≤
        p j + 2 * p j * |(d j - scalarWMean p d) * d j| +
          (if j = i then 2 * scalarWVar p d else 0) := by
    unfold scalarRowCoeff
    exact (abs_add _ _).trans
      (add_le_add (hbase j)
        (le_of_eq (abs_of_nonneg (hdelta j))))

  have htwo :
      (∑ j, 2 * p j * |(d j - scalarWMean p d) * d j|) =
        2 * (∑ j, p j * |(d j - scalarWMean p d) * d j|) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

  have hrow :
      (∑ j, |scalarRowCoeff p d i j|) ≤
        1 + 2 * (∑ j, p j * |(d j - scalarWMean p d) * d j|) +
          2 * scalarWVar p d := by
    calc
      _ ≤ ∑ j,
          (p j + 2 * p j * |(d j - scalarWMean p d) * d j| +
            (if j = i then 2 * scalarWVar p d else 0)) :=
        Finset.sum_le_sum (fun j _ ↦ hpoint j)
      _ = _ := by
        simp only [Finset.sum_add_distrib]
        rw [hs, htwo]
        simp

  nlinarith only [hrow, hYoung, hVM, hM]

/-! The actual scalar attention function and its derivative. -/

def scalarLogits (x : ι → ℝ) (i : ι) : ι → ℝ :=
  fun j ↦ -(x j - x i) ^ 2

def scalarP (x : ι → ℝ) (i : ι) : ι → ℝ :=
  softmax (scalarLogits x i)

def scalarAttention (x : ι → ℝ) : ι → ℝ :=
  fun i ↦ ∑ j, scalarP x i j * x j

private def scalarCoord (j : ι) : (ι → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj j

private theorem scalarCoord_apply (j : ι) (v : ι → ℝ) :
    scalarCoord j v = v j := rfl

def scalarLogitDerivative (x : ι → ℝ) (i : ι) :
    (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun j ↦
    (-2 * (x j - x i)) • (scalarCoord j - scalarCoord i)

theorem scalarLogitDerivative_apply
    (x v : ι → ℝ) (i j : ι) :
    scalarLogitDerivative x i v j =
      -2 * (x j - x i) * (v j - v i) := rfl

theorem hasFDerivAt_scalarLogits (x : ι → ℝ) (i : ι) :
    HasFDerivAt (fun y ↦ scalarLogits y i)
      (scalarLogitDerivative x i) x := by
  apply hasFDerivAt_pi'.2
  intro j
  have hd :
      HasFDerivAt (fun y : ι → ℝ ↦ y j - y i)
        (scalarCoord j - scalarCoord i) x :=
    (scalarCoord j).hasFDerivAt.sub (scalarCoord i).hasFDerivAt
  have h := (hd.pow 2).neg
  refine h.congr_fderiv ?_
  ext v
  simp [scalarLogitDerivative, scalarCoord, pow_two]
  <;> ring

def scalarRowDerivative (x : ι → ℝ) (i : ι) :
    (ι → ℝ) →L[ℝ] ℝ :=
  ∑ j,
    scalarRowCoeff (scalarP x i) (fun k ↦ x k - x i) i j •
      scalarCoord j

theorem scalarRowDerivative_apply (x v : ι → ℝ) (i : ι) :
    scalarRowDerivative x i v =
      ∑ j,
        scalarRowCoeff (scalarP x i) (fun k ↦ x k - x i) i j *
          v j := by
  simp only [scalarRowDerivative, sum_apply, smul_apply,
    smul_eq_mul, scalarCoord_apply]

/--
Actual derivative theorem: composition with the supplied softmax
derivative, followed by the product rule for the input-valued values.
-/
theorem hasFDerivAt_scalarAttention_row
    (x : ι → ℝ) (i : ι) :
    HasFDerivAt (fun y ↦ scalarAttention y i)
      (scalarRowDerivative x i) x := by
  letI : Nonempty ι := ⟨i⟩
  let p := scalarP x i
  let S :=
    LinearMap.toContinuousLinearMap
      (Matrix.toLin' (softmaxJacobian p))
  let P := S.comp (scalarLogitDerivative x i)

  have hp :
      HasFDerivAt (fun y : ι → ℝ ↦ scalarP y i) P x := by
    exact (hasFDerivAt_softmax (scalarLogits x i)).comp x
      (hasFDerivAt_scalarLogits x i)

  have hP (v : ι → ℝ) (j : ι) :
      P v j =
        p j * (-2 * (x j - x i) * (v j - v i)) -
          p j * (∑ k,
            p k * (-2 * (x k - x i) * (v k - v i))) := by
    change
      LinearMap.toContinuousLinearMap
        (Matrix.toLin' (softmaxJacobian p))
        (scalarLogitDerivative x i v) j = _
    rw [softmaxJacobian_action]
    simp only [scalarLogitDerivative_apply]

  have ht (j : ι) :
      HasFDerivAt
        (fun y : ι → ℝ ↦ scalarP y i j * y j)
        (x j • ((scalarCoord j).comp P) +
          p j • scalarCoord j) x := by
    have h :=
      ((scalarCoord j).hasFDerivAt.comp x hp).mul
        (scalarCoord j).hasFDerivAt
    refine h.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul,
      comp_apply, scalarCoord_apply]
    dsimp [p]
    ring

  have hsum :=
    HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ ht j)
  change HasFDerivAt (fun y ↦ scalarAttention y i) _ x at hsum
  refine hsum.congr_fderiv ?_
  ext v
  simp only [sum_apply, add_apply, smul_apply,
    smul_eq_mul, comp_apply, scalarCoord_apply]
  simp only [hP]
  rw [scalarRowDerivative_apply, scalarRowCoeff_sum]
  have hx (j : ι) : x i + (x j - x i) = x j := by ring
  simpa only [hx] using
    (scalar_weighted_raw_derivative p (fun j ↦ x j - x i)
      v i (x i) (sum_softmax (scalarLogits x i)))

theorem fderiv_scalarAttention_row_basis
    (x : ι → ℝ) (i j : ι) :
    fderiv ℝ (fun y ↦ scalarAttention y i) x
        (fun k ↦ if k = j then 1 else 0) =
      scalarRowCoeff (scalarP x i) (fun k ↦ x k - x i) i j := by
  rw [(hasFDerivAt_scalarAttention_row x i).fderiv,
    scalarRowDerivative_apply]
  simp [mul_ite]

/-! Instantiate the Gaussian moment bound. -/

theorem scalarAttention_coeff_l1_le
    (x : ι → ℝ) (i : ι) (c : ℝ)
    (hcard :
      (Fintype.card ι : ℝ) - 1 ≤ c * Real.exp (c + 1)) :
    (∑ j,
      |scalarRowCoeff (scalarP x i) (fun k ↦ x k - x i) i j|) ≤
        1 + 4 * c := by
  letI : Nonempty ι := ⟨i⟩
  have hM :
      scalarWSecond (scalarP x i) (fun k ↦ x k - x i) ≤ c := by
    simpa only [scalarWSecond, gaussianMoment, scalarP, scalarLogits]
      using
        (gaussianMoment_le i (fun j ↦ (x j - x i) ^ 2)
          (by simp) c hcard)
  exact scalarRowCoeff_l1_le
    (scalarP x i) (fun k ↦ x k - x i) i c
    (fun j ↦ (softmax_pos (scalarLogits x i) j).le)
    (sum_softmax (scalarLogits x i)) hM

/-- Uniform l1 bound on the actual derivative's coordinate entries. -/
theorem scalarAttention_actual_row_l1_le
    (x : ι → ℝ) (i : ι) (c : ℝ)
    (hcard :
      (Fintype.card ι : ℝ) - 1 ≤ c * Real.exp (c + 1)) :
    (∑ j,
      |fderiv ℝ (fun y ↦ scalarAttention y i) x
        (fun k ↦ if k = j then 1 else 0)|) ≤ 1 + 4 * c := by
  simp_rw [fderiv_scalarAttention_row_basis]
  exact scalarAttention_coeff_l1_le x i c hcard

/-! Operator norm and the global max-norm theorem. -/

theorem scalarRowDerivative_action_le
    (x v : ι → ℝ) (i : ι) (c : ℝ)
    (hcard :
      (Fintype.card ι : ℝ) - 1 ≤ c * Real.exp (c + 1)) :
    ‖scalarRowDerivative x i v‖ ≤ (1 + 4 * c) * ‖v‖ := by
  calc
    _ = ‖∑ j,
        scalarRowCoeff (scalarP x i) (fun k ↦ x k - x i) i j *
          v j‖ := by rw [scalarRowDerivative_apply]
    _ ≤ ∑ j,
        ‖scalarRowCoeff (scalarP x i) (fun k ↦ x k - x i) i j *
          v j‖ := norm_sum_le _ _
    _ = ∑ j,
        |scalarRowCoeff (scalarP x i) (fun k ↦ x k - x i) i j| *
          |v j| := by simp only [Real.norm_eq_abs, abs_mul]
    _ ≤ ∑ j,
        |scalarRowCoeff (scalarP x i) (fun k ↦ x k - x i) i j| *
          ‖v‖ := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm v j
    _ = (∑ j,
        |scalarRowCoeff (scalarP x i) (fun k ↦ x k - x i) i j|) *
          ‖v‖ := by rw [Finset.sum_mul]
    _ ≤ (1 + 4 * c) * ‖v‖ :=
      mul_le_mul_of_nonneg_right
        (scalarAttention_coeff_l1_le x i c hcard) (norm_nonneg v)

def scalarAttentionDerivative (x : ι → ℝ) :
    (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi (scalarRowDerivative x)

theorem hasFDerivAt_scalarAttention (x : ι → ℝ) :
    HasFDerivAt scalarAttention (scalarAttentionDerivative x) x := by
  exact hasFDerivAt_pi'.2 (hasFDerivAt_scalarAttention_row x)

theorem scalarAttention_fderiv_norm_le
    (x : ι → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hcard :
      (Fintype.card ι : ℝ) - 1 ≤ c * Real.exp (c + 1)) :
    ‖fderiv ℝ scalarAttention x‖ ≤ 1 + 4 * c := by
  rw [(hasFDerivAt_scalarAttention x).fderiv]
  have hL : 0 ≤ 1 + 4 * c := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hL
  intro v
  change ‖(fun i ↦ scalarRowDerivative x i v)‖ ≤
    (1 + 4 * c) * ‖v‖
  apply (pi_norm_le_iff_of_nonneg
    (mul_nonneg hL (norm_nonneg v))).2
  intro i
  exact scalarRowDerivative_action_le x v i c hcard

/--
For an inhabited token space, hc follows from hcard using the supplied
gaussian_parameter_nonneg. It is explicit here so the theorem also has
a simple statement for an empty token space.
-/
theorem scalarAttention_lipschitz
    (c : ℝ) (hc : 0 ≤ c)
    (hcard :
      (Fintype.card ι : ℝ) - 1 ≤ c * Real.exp (c + 1)) :
    LipschitzWith
      (⟨1 + 4 * c, by positivity⟩ : ℝ≥0)
      (scalarAttention (ι := ι)) := by
  apply lipschitzWith_of_nnnorm_fderiv_le
    (fun x ↦ (hasFDerivAt_scalarAttention x).differentiableAt)
  intro x
  change ‖fderiv ℝ scalarAttention x‖ ≤ 1 + 4 * c
  exact scalarAttention_fderiv_norm_le x c hc hcard

/-! Empty and singleton boundaries. -/

theorem scalarAttention_of_isEmpty [IsEmpty ι] (x : ι → ℝ) :
    scalarAttention x = 0 := by
  funext i
  exact isEmptyElim i

/-- Includes the singleton identity case; vacuously true when empty. -/
theorem scalarAttention_of_subsingleton [Subsingleton ι]
    (x : ι → ℝ) :
    scalarAttention x = x := by
  funext i
  letI : Nonempty ι := ⟨i⟩
  calc
    scalarAttention x i =
        ∑ j, scalarP x i j * x i := by
      unfold scalarAttention
      apply Finset.sum_congr rfl
      intro j _
      rw [Subsingleton.elim j i]
    _ = x i := by
      rw [← Finset.sum_mul]
      have hs : ∑ j, scalarP x i j = 1 :=
        sum_softmax (scalarLogits x i)
      rw [hs, one_mul]

end TauCeti

end
```

### Dependency and limitation accounting

- **Mathematically proved here:** the anchored moment inequality, actual Jacobian, uniform row bound, global max-norm bound, Euclidean consequence, boundaries, and exact two-token formulas.
- **Used by the Lean script:** the supplied actual softmax derivative and supplied Gaussian moment theorem. The latter's required mathematical argument was reproduced above.
- **Not assumed:** the attention Jacobian formula, the row bound, or global Lipschitzness.
- **Not kernel-validated here:** either supplied module or the new script.
- **Not claimed:** sharpness of \(1+4c\), a full multihead theorem, a result for untied query/key maps, or hardware/distributed-training validation.