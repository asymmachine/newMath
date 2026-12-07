**Two-radius corollary.** The mollification proof in `TauCeti/Analysis/Sobolev/GraphStep/RealInterpolation.lean` gives an estimate in which the \(K\)-parameter \(t\) and the observation radius \(r\) are independent. Moreover, one can use the *full* observation radius for the kernel cutoff, even though the private mollification lemma requires a strict inequality. The supplied review file has no comments or reviews.

Use the whole-space hypotheses of `TauCeti.CompatibleCouple.exists_kFunctional_lpWeakDerivStep_le_setAverage`, in particular additive Haar measure and \(1\le p<\infty\). Write
\[
 N=\|f\|_p,\qquad
 A_f(r)=\fint_{B(0,r)}\|\mu.\mathrm{translateLp}(p,h)f-f\|_p\,d\mu(h),
 \qquad d=\dim_{\mathbb R}E .
\]
Write \(K(t,f)\) for the PR's `kFunctional` applied to `fstToSum f`. Use **the same constants as the proof**:
\[
 V=\mu(B(0,1)),\qquad M_0=\frac{4^d}{\mu(\overline B(0,1))},\qquad
 M_1\ \ge\ \sup_y\|D(\psi.\mathrm{normed}\,\mu)(y)\|,
\]
where \(\psi\) has inner and outer radii \(1/4,1/2\), and ball measures here are real-valued. Then for **every \(r>0\) and \(t\ge0\)**,
\[
 \boxed{\displaystyle
 K(t,f)\ \le\ \min\!\left\{N,\quad
 tN+\frac{V}{2^d}\left(M_0+\frac{t}{2r}M_1\right)A_f(r)\right\}.}
 \tag{1}
\]
Thus on the diagonal \(r=t>0\), a permissible \(B\) in the public theorem is
\(\max\{1,\,2^{-d}V(M_0+M_1/2)\}\), in place of the proof's \(1+(M_0+M_1)V\). Off the diagonal, only the **derivative** coefficient pays \(t/r\); in particular the coefficient of \(N\) stays \(t\) even when observing at \(r\gg t\). This is a change in the mollification scale, not just a rearrangement of the public theorem's conclusion.

**Proof.** Fix \(0<s<2r\). Use the PR's bump \(\phi\) with radii \(s/4,s/2\), and let \(\rho_s=\phi.\mathrm{normed}\,\mu\). The `φ.norm_normed_le μ 2` estimate simplified in `hfw` gives \(\|\rho_s\|_\infty\le M_0s^{-d}\). The ratio of outer to inner radii is unchanged and \(\psi.rIn/\phi.rIn=1/s\), so `ContDiffBump.norm_fderiv_normed_le_of_rOut_div_rIn_eq` gives \(\|D\rho_s\|_\infty\le M_1s^{-(d+1)}\).

Now apply the private `exists_weakDerivStep_mollification` with its **ball parameter set to \(r\)**, not \(s\). Its strict support premise is exactly \(s/2<r\). Put \(J(r)=Vr^dA_f(r)\); by the private `toReal_setLIntegral_eNorm_translateLp_sub` this is the unnormalized integral in its conclusion. The resulting graph element \(w\) satisfies
\[
 \|f-w\|_p\le M_0s^{-d}J(r),\qquad
 \|w\|_p\le N,\qquad
 \|Dw\|_p\le M_1s^{-(d+1)}J(r),
\]
where \(w\) in the first two norms denotes its base field. Applying `kFunctional_lpWeakDerivStep_le_of_norm_prev_le` with **cost parameter \(t\)** gives, on setting \(q=r/s\),
\[
 K(t,f)\le tN+q^d V\bigl(M_0+(t/r)qM_1\bigr)A_f(r).
 \tag{2}
\]
Every \(q>1/2\) occurs. The left side is independent of \(q\) and the right side is a polynomial in \(q\), so (2) holds at \(q=1/2\). This step neither substitutes equality into the strict support premise nor takes a limit of Sobolev witnesses. Finally, \(w=0\) in `kFunctional_lpWeakDerivStep_fstToSum` gives \(K(t,f)\le N\). This proves (1).

**Boundary and factor-of-two audit.**

* In dimension zero, every positive-radius ball is the singleton space, \(A_f(r)=0\), and one can take \(M_1=0\). In fact \(K(t,f)=\min(1,t)N\): the graph consists of \((w,0)\) with norm \(\|w\|_p\). The triangle inequality gives the lower bound for every decomposition, and \(w=0,f\) give the upper bound. Thus the coefficient \(1\) of \(tN\) cannot be uniformly reduced.
* In dimension one take Lebesgue measure, \(p=1\), and \(f=\mathbf 1_{[0,1]}\). The symmetric difference of two translated unit intervals has length \(2\min(|h|,1)\), so direct integration gives
  \[
  A_f(r)=
  \begin{cases}r,&0<r\le1,\\ 2-1/r,&r\ge1.\end{cases}
  \]
  Here \(K(1/2,f)=1\) **exactly**. Indeed for every \(W^{1,1}\) field \(w\),
  \[
  2=\|\tau_1f-f\|_1
  \le 2\|f-w\|_1+\|\tau_1w-w\|_1
  \le 2\|f-w\|_1+\|w'\|_1.
  \]
  The last bound follows by integrating \(|w(x+1)-w(x)|\le\int_x^{x+1}|w'(y)|\,dy\) for the absolutely continuous representative. The graph norm dominates its derivative coordinate, so division by two bounds every decomposition cost at \(t=1/2\) from below by \(1\); \(w=0\) attains it. Consequently any bound \(K(t,f)\le tN+C(t,r)A_f(r)\) requires \(C(1/2,r)\ge 1/(2r)=t/r\) for \(0<r\le1\). The order of the off-diagonal loss is necessary, and taking the empty-ball average at \(r=0\) to be zero cannot extend the estimate.
* One can check the **kernel cutoff** independently on this same example. Use the test kernel \(\rho_s(x)=(1+\cos(2\pi x/s))/s\) on \(|x|\le s/2\), zero outside. This is a normalized \(C^1\) test kernel, not an assertion about the formula for Lean's bump. Its height is \(2/s\), and its derivative height is \(2\pi/s^2\). At observation radius \(r=1\), the raw increment integral is \(J(1)=2\). At cost \(t=1/2\), the two height-based budgets \((\|\rho_s\|_\infty J,\,t\|\rho_s'\|_\infty J)\) are \((4,2\pi)\) for \(s=1\), and tend to \((2,\pi/2)\) for \(s\uparrow2\). The limiting support radius is **one**, not two. Thus in \(d=1\) the gains are \(1/2\) on value error and \(1/4\) on derivative cost, not \(1/2\) on both. These are gains in the proof's budgets, not claims that the budgets equal the actual errors.

**Standalone Lean 4.33.1 scalar core** (Mathlib; no compilation log or compilation claim). `budget` cancels the finite ball-volume and dilation factors; `fullCutoff` takes the strict-cutoff family to its endpoint and applies the zero-witness cap. Its inputs are real inequalities, with no Tau Ceti imports.

```lean
import Mathlib

namespace PR55036Scalar

open Set

theorem budget (d : ℕ) {r t q V M₀ M₁ A N e D K : ℝ}
    (hr : 0 < r) (ht : 0 ≤ t)
    (he : e ≤ (q / r) ^ d * M₀ * (r ^ d * V * A))
    (hD : D ≤ (q / r) ^ (d + 1) * M₁ * (r ^ d * V * A))
    (hk : K ≤ e + t * N + t * D) :
    K ≤ t * N + q ^ d * V * (M₀ + (t / r) * q * M₁) * A := by
  calc
    K ≤ e + t * N + t * D := hk
    _ ≤ (q / r) ^ d * M₀ * (r ^ d * V * A) + t * N +
        t * ((q / r) ^ (d + 1) * M₁ * (r ^ d * V * A)) := by
          linarith [mul_le_mul_of_nonneg_left hD ht]
    _ = _ := by
          simp only [pow_succ, div_pow]
          field_simp [hr.ne'] <;> ring

theorem fullCutoff (d : ℕ) {r t V M₀ M₁ A N K : ℝ}
    (hr : 0 < r) (ht : 0 ≤ t) (hzero : K ≤ N)
    (hm : ∀ q : ℝ, 1 / 2 < q → ∃ e D : ℝ,
      e ≤ (q / r) ^ d * M₀ * (r ^ d * V * A) ∧
      D ≤ (q / r) ^ (d + 1) * M₁ * (r ^ d * V * A) ∧
      K ≤ e + t * N + t * D) :
    K ≤ min N (t * N + (1 / 2 : ℝ) ^ d * V *
      (M₀ + (t / r) * (1 / 2) * M₁) * A) := by
  let S : Set ℝ :=
    {q | K ≤ t * N + q ^ d * V * (M₀ + (t / r) * q * M₁) * A}
  have hc : IsClosed S := by
    dsimp [S]
    apply isClosed_le <;> fun_prop
  have hi : Ioi (1 / 2 : ℝ) ⊆ S := by
    intro q hq
    obtain ⟨e, D, he, hD, hk⟩ := hm q hq
    exact budget d hr ht he hD hk
  have hx : (1 / 2 : ℝ) ∈ closure (Ioi (1 / 2 : ℝ)) := by
    rw [closure_Ioi] <;> exact le_rfl
  exact le_min hzero ((closure_minimal hi hc) hx)

end PR55036Scalar
```

The endpoint \(1/2\) is sharp for the **cutoff constraint of this bump family**. The argument does not optimize over bump shapes, prove best constants \(M_0,M_1\), or extend the PR's analytic estimates to \(p=\infty\).