Let \(X\) be a complex Banach space and let \(\operatorname{finrank}_{\mathbb R}V=0\), with `volume` as in the diff. Then the exact criterion is
\[
\boxed{\quad
\texttt{TauCeti.FourierBound}\ X\ V\ p\ q\ A
\quad\Longleftrightarrow\quad
\operatorname{Subsingleton}(X)\ \lor\ 1\le A .
\quad}
\]
Here \(A:\mathbb R_{\ge0}\), and \(p,q:\mathbb R_{\ge0}^{\infty}\) satisfy only the source assumptions \(1\le p,\ 1\le q\). In particular this includes \(p=\infty\), \(q=\infty\), and \(p>q\). The best constant is **attained**: it is \(0\) for a subsingleton target and \(1\) otherwise. In particular, \(A=0\) works **exactly** for a subsingleton target.

### Proof under the source normalization

The only vector of \(V\) is \(0\). It matters that this point has mass **one**, not merely that `volume` is a Haar measure. One way to fix the normalization directly from the diff is to take its \(g(v)=\exp(-\pi\|v\|^2)\). The computation of `h₁` in `TauCeti.FourierBound.one_le`, using `SchwartzMap.eLpNorm_gaussian` at exponent \(1\), gives \(\|g\|_1=1\) without a positive-dimension assumption. Here \(g\equiv1\), so
\[
\operatorname{volume}(\{0\})=\int_V 1\,d\operatorname{volume}=1.
\]
This uses just the scalar Gaussian computation, not the conclusion of `FourierBound.one_le`, which is about the particular exponents \((1,\infty)\).

Consequently a.e. equality is pointwise equality. For every admitted exponent \(r\), evaluation \(E_r f=f(0)\) is a complex linear isometric bijection \(L^r(V;X)\to X\), with inverse the constant-function map. Indeed, for finite \(r\) the norm is \((1\cdot\|f(0)\|^r)^{1/r}=\|f(0)\|\), and for \(r=\infty\) the essential supremum is \(\|f(0)\|\). Every such function is Bochner integrable. By the Fourier integral formula `Real.fourier_eq`, the character at the only pair \((0,0)\) is \(1\), so
\[
(\mathcal Ff)(0)=\int_{\{0\}}1\cdot f(0)\,d\operatorname{volume}=f(0).
\]

Now use the operator-witness criterion `TauCeti.fourierBound_iff`, as used in `TauCeti.FourierBound.of_linearIsometryEquiv`. The operator
\[
U=E_q^{-1}E_p
\]
agrees with the integral transform, and it is the **only** possible witness apart from the norm condition: agreement is required on integrable inputs, which here are *all* inputs. Thus there is no density argument or extension assumption at \(p=\infty\). If \(X\) is nontrivial, \(U\) preserves every norm, and testing on the constant function with any value \(x\ne0\) gives \(\|U\|\ge\|x\|/\|x\|=1\); hence \(\|U\|=1\). If \(X\) is subsingleton, \(U=0\) and \(\|U\|=0\), also in agreement with `TauCeti.fourierBound_of_subsingleton`. Comparing these norms with \(A\) proves the criterion.

### Independent finite one-point calculation

Take the finite group \(S=\{*\}\) and its one-character dual. Give the input point mass \(m>0\) and the output point mass \(n>0\), both finite. The finite Fourier matrix has single entry \(\overline{\chi(*)}=1\); the **integral** operator includes the input weight and hence sends \(x\) to \(mx\). Writing \(1/\infty=0\), the two norms are
\[
\|f\|_{p,m}=m^{1/p}\|x\|,
\qquad
\|\widehat f\|_{q,n}=n^{1/q}m\|x\|.
\]
For an infinite exponent the corresponding mass factor is \(1\) because the point is not null. Thus for nonzero \(X\) the operator norm is exactly \(m^{1-1/p}n^{1/q}\): every nonzero input attains this ratio. For the zero target the operator norm is \(0\), without taking any ratio. Specializing to counting measure on each singleton, \(m=n=1\), recovers the criterion without Euclidean Fourier theory. The weighted calculation distinguishes the mass in the Fourier integral from the masses in the two norms.

### Where positive dimension is essential

In `TauCeti.fourierBound_euclideanSpace_dimension`, the **upward implication from dimension one** poses no problem if its destination is \(d=0\): its proposed constant is \(A^0=1\), always a bound there. It is the **reverse implication from dimension zero to one** that fails, even if one asks only for existence of *some* finite constant rather than the stated quantitative transfer.

In fact the same target gives a counterexample for every \(1<p\le2,\ q=p'\). Take \(X=\ell^1(\mathbb N;\mathbb C)\), let \(g=\mathbf 1_{[0,1)}\), and on \(\mathbb R\) put
\[
f_N(t)=\sum_{k=1}^N g(t-k)e_k .
\]
These are integrable \(L^p\) inputs. The disjoint intervals give \(\|f_N\|_{L^p(X)}=N^{1/p}\). Substitution in each of the finitely many Fourier integrals gives
\[
\widehat f_N(\xi)=\widehat g(\xi)\sum_{k=1}^N e^{-2\pi i k\xi}e_k,
\qquad
\|\widehat f_N(\xi)\|_X=N|\widehat g(\xi)|.
\]
Since \(\widehat g(0)=1\) and \(\widehat g\) is continuous by dominated convergence, there is a bounded interval \(I\) of positive length about zero on which \(|\widehat g|\ge1/2\). Any Fourier bound \(A\) would therefore imply, by the necessary estimate `TauCeti.FourierBound.eLpNorm_fourier_le`,
\[
\tfrac12 |I|^{1/q}N\ \le\ A N^{1/p}\qquad(N\ge1).
\]
This is impossible since \(1-1/p>0\). By `TauCeti.fourierBound_congr_of_finrank_eq` this applies to the source's `EuclideanSpace ℝ (Fin 1)` as well. Yet the very same \(X,p,q\) admit bound \(1\) in dimension zero.

Thus adding dimension zero to a requirement of Fourier type in **every** positive dimension does not strengthen it; allowing dimension zero as the **sole dimension witnessing** Fourier type destroys the equivalence. At the endpoint \(p=1,q=\infty\) there is no such obstruction: `TauCeti.fourierBound_one_top` supplies bound \(1\) in every dimension.

### Standalone Lean finite-sum operator-norm model

The following is a single Lean file targeting Lean 4.33.1 with Mathlib, without TauCeti imports. It models the spaces **after** the one-point norm calculation: each `PointLp` is a one-coordinate function space with its usual norm. It defines agreement with a finite Fourier sum, proves that agreement forces a specific continuous linear operator, and computes its actual operator norm in both target cases. It is not a formalization of the identification of Mathlib's measure-theoretic `Lp` with `PointLp`. No compilation log is available, so no compilation claim is made.

```lean
import Mathlib

open scoped BigOperators NNReal ENNReal

namespace OnePointFourier

noncomputable section

-- On a unit-mass singleton the evaluated norm is independent of r.
abbrev PointLp (X : Type*) (_r : ℝ≥0∞) := Unit → X

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]

def fourierSum (f : Unit → X) : Unit → X :=
  fun _ => ∑ j : Unit, (1 : ℂ) • f j

theorem fourierSum_eq (f : Unit → X) : fourierSum X f = f := by
  funext i
  cases i
  simp [fourierSum]

def pointOp : (Unit → X) →L[ℂ] (Unit → X) :=
  ContinuousLinearMap.id ℂ (Unit → X)

theorem pointOp_sum (f : Unit → X) : pointOp X f = fourierSum X f := by
  change f = fourierSum X f
  exact (fourierSum_eq X f).symm

theorem norm_pointOp_le : ‖pointOp X‖ ≤ 1 := by
  refine (pointOp X).opNorm_le_bound zero_le_one ?_
  intro f
  change ‖f‖ ≤ 1 * ‖f‖
  simp

theorem norm_pointOp_nontrivial [Nontrivial X] : ‖pointOp X‖ = 1 := by
  refine le_antisymm (norm_pointOp_le X) ?_
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  let f : Unit → X := fun _ => x
  have hf : f ≠ 0 := by
    intro e
    exact hx (congrFun e ())
  have hp : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have h := (pointOp X).le_opNorm f
  change ‖f‖ ≤ ‖pointOp X‖ * ‖f‖ at h
  by_contra! hlt
  have hbad := mul_lt_mul_of_pos_right hlt hp
  rw [one_mul] at hbad
  exact (not_lt_of_ge h) hbad

theorem norm_pointOp_subsingleton [Subsingleton X] : ‖pointOp X‖ = 0 := by
  have hz : pointOp X = 0 := by
    apply ContinuousLinearMap.ext
    intro f
    exact Subsingleton.elim _ _
  rw [hz, norm_zero]

def Bound (p q : ℝ≥0∞) (A : ℝ≥0) : Prop :=
  ∃ T : PointLp X p →L[ℂ] PointLp X q,
    ‖T‖ ≤ (A : ℝ) ∧ ∀ f : PointLp X p, T f = fourierSum X f

theorem bound_iff_norm (p q : ℝ≥0∞) (A : ℝ≥0) :
    Bound X p q A ↔ ‖pointOp X‖ ≤ (A : ℝ) := by
  constructor
  · rintro ⟨T, hA, hsum⟩
    have he : T = pointOp X := by
      apply ContinuousLinearMap.ext
      intro f
      exact (hsum f).trans (pointOp_sum X f).symm
    simpa only [he] using hA
  · intro h
    exact ⟨pointOp X, h, pointOp_sum X⟩

theorem bound_iff (p q : ℝ≥0∞) (A : ℝ≥0) :
    Bound X p q A ↔ Subsingleton X ∨ 1 ≤ A := by
  rw [bound_iff_norm]
  constructor
  · intro h
    rcases subsingleton_or_nontrivial X with hs | hn
    · exact Or.inl hs
    · letI : Nontrivial X := hn
      rw [norm_pointOp_nontrivial X] at h
      exact Or.inr (by exact_mod_cast h)
  · rintro (hs | ha)
    · letI : Subsingleton X := hs
      rw [norm_pointOp_subsingleton X]
      exact A.property
    · exact (norm_pointOp_le X).trans (by exact_mod_cast ha)

theorem bound_zero_iff (p q : ℝ≥0∞) :
    Bound X p q 0 ↔ Subsingleton X := by
  simpa using (bound_iff X p q 0)

end

end OnePointFourier
```