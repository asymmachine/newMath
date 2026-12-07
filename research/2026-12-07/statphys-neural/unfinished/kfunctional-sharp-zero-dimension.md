On the one-point space, the translation average is zero at **every** positive scale, whereas for the usual unweighted graph norm the K-functional is
\[
K(t,f)=\min(1,t)\,\|f\|_p \qquad (t\ge 0).
\]
Thus for \(0<t\le 1\), the term \(t\|f\|_p\) is not just needed for positivity: it is the **entire** K-functional. There is a graph-norm normalization issue in transferring the coefficient \(1\) to the source, which can be isolated exactly.

### Reduction of the source infimum to a scalar infimum

Take \(E=\mathbb R^0\), \(F=\mathbb R\), \(1\le p<\infty\), and \(\mu=m\delta_0\) with \(0<m<\infty\). This is additive Haar measure: translations are identities, compact sets have finite measure, and the only nonempty open set has positive measure. Write \(f_a(0)=a\). Every \(L^p\) element is of this form, and \(f_a\mapsto x=m^{1/p}a\) is a linear isometry onto \(\mathbb R\).

For \(t>0\), \(B(0,t)=E\) has mass \(m\), and \(\mu.\mathrm{translateLp}\ p\ h\ f=f\) since \(h=0\). Consequently
\[
A_t(f):=\dashint_{B(0,t)}\|\tau_h f-f\|_p\,d\mu(h)=0.
\]
This is an average over a set of **positive finite** measure, not a convention for an empty ball.

The graph over the whole space consists of the pairs \((f_a,0)\). Indeed, the constant representative is differentiable with derivative zero, and both the representative and its derivative belong to \(L^p\). This is precisely the lift used in the diff via `WeakDerivStep.exists_prev_ae_eq_and_weakFDeriv_ae_eq_of_differentiableOn`. Conversely, a derivative field has values in \(E\to_L\mathbb R\), which contains only the zero map. Restricting the base measure to the top open set does not change it (`Measure.restrict_coe_opens_top`).

In `TauCeti/Analysis/Sobolev/GraphStep/RealInterpolation.lean`, the rewrite `TauCeti.CompatibleCouple.kFunctional_lpWeakDerivStep_fstToSum` used in `kFunctional_lpWeakDerivStep_le_of_norm_prev_le` gives the infimum of
\[
\|f-\mathrm{topBaseL}(w)\|_p+t\|w\|.
\]
Let \(\lambda\) be the graph norm of the lift of the element with **isometric coordinate** \(1\), i.e. of \((f_{m^{-1/p}},0)\). Then \(\lambda>0\) by definiteness, and the lift with coordinate \(y\) has norm \(\lambda |y|\) by homogeneity. Thus the exact scalar problem, *before assuming any normalization*, is
\[
K(t,f_a)=\inf_{y\in\mathbb R}\bigl(|x-y|+t\lambda |y|\bigr),\qquad x=m^{1/p}a.
\]
Put \(s=t\lambda\) and \(q=\min(1,s)\). For every \(y\),
\[
q|x|\le q|x-y|+q|y|\le |x-y|+s|y|.
\]
For the reverse bound, \(y=0\) costs \(|x|\), and \(y=x\) costs \(s|x|\). Hence
\[
\boxed{K(t,f)=\min(1,\lambda t)\|f\|_p.}
\]

**Normalization audit.** For the unweighted product graph norm, \(\|(g,0)\|=\max(\|g\|_p,0)=\|g\|_p\); the unweighted sum norm gives exactly the same answer. Thus \(\lambda=1\) for either, without needing to identify max with sum on the rest of a graph. The explicit graph-norm lemma used in the supplied diff is `WeakDerivStep.norm_le_norm_prev_add_norm_weakFDeriv`. On this example it proves \(\lambda\le 1\), **not** \(\lambda\ge 1\). Contractivity of `prev`, or the defining norm on the graph axis, would give the other inequality. That definition is not displayed in the diff. For example, \(\tfrac12\|g\|_p+\|Dg\|_p\) satisfies the displayed upper bound but gives \(\lambda=\tfrac12\). The non-removability conclusion for `TauCeti.CompatibleCouple.exists_kFunctional_lpWeakDerivStep_le_setAverage` does not depend on resolving this missing normalization: for \(f\ne0\) and \(t>0\), the boxed quantity is strictly positive and \(B A_t(f)=0\) for every finite \(B\).

### Standalone Lean scalar theorem and sharp corollary

The file below targets Lean 4.33.1 with Mathlib; no compilation log is supplied or claimed. `pointK` takes the effective price \(s\) of the graph coordinate. In `pointAvg`, `u` is already in mass-scaled coordinates, so `‖u h - u 0‖` is the norm of the translated difference evaluated in the one-point model. The code proves the infimum and an iff for **all** candidate norm coefficients, not just a contradiction for a selected constant. It is a standalone reduction, not a claimed Lean rewrite of the imported TauCeti graph type.

```lean
import Mathlib

open MeasureTheory Metric

namespace PR55036Point

noncomputable section

def pointK (s x : ℝ) : ℝ :=
  ⨅ y : ℝ, ‖x - y‖ + s * ‖y‖

theorem pointK_eq {s : ℝ} (hs : 0 ≤ s) (x : ℝ) :
    pointK s x = min 1 s * ‖x‖ := by
  unfold pointK
  have hb : BddBelow (Set.range (fun y : ℝ => ‖x - y‖ + s * ‖y‖)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact add_nonneg (norm_nonneg _) (mul_nonneg hs (norm_nonneg _))
  apply le_antisymm
  · by_cases h : 1 ≤ s
    · rw [min_eq_left h, one_mul]
      simpa using (ciInf_le hb (0 : ℝ))
    · rw [min_eq_right (le_of_lt (lt_of_not_ge h))]
      simpa using (ciInf_le hb x)
  · refine le_ciInf ?_
    intro y
    have hxy : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
      simpa only [sub_add_cancel] using (norm_add_le (x - y) y)
    calc
      min 1 s * ‖x‖ ≤ min 1 s * (‖x - y‖ + ‖y‖) :=
        mul_le_mul_of_nonneg_left hxy (le_min zero_le_one hs)
      _ = min 1 s * ‖x - y‖ + min 1 s * ‖y‖ := mul_add _ _ _
      _ ≤ 1 * ‖x - y‖ + s * ‖y‖ :=
        add_le_add
          (mul_le_mul_of_nonneg_right (min_le_left 1 s) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (min_le_right 1 s) (norm_nonneg _))
      _ = ‖x - y‖ + s * ‖y‖ := by rw [one_mul]

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

def pointAvg (μ : Measure E) (t : ℝ) (u : E → ℝ) : ℝ :=
  ⨍ h in ball (0 : E) t, ‖u h - u 0‖ ∂μ

variable [Subsingleton E]

theorem pointAvg_zero (μ : Measure E) (t : ℝ) (u : E → ℝ) :
    pointAvg μ t u = 0 := by
  have hz : (fun h : E => ‖u h - u 0‖) = fun _ => (0 : ℝ) := by
    funext h
    rw [Subsingleton.elim h (0 : E), sub_self, norm_zero]
  rw [pointAvg, hz] <;> simp [setAverage_eq]

theorem sharp_at_scale (μ : Measure E) {s : ℝ} (hs : 0 ≤ s)
    (t a B : ℝ) :
    (∀ u : E → ℝ, pointK s (u 0) ≤ a * ‖u 0‖ + B * pointAvg μ t u) ↔
      min 1 s ≤ a := by
  constructor
  · intro h
    simpa only [pointK_eq hs, pointAvg_zero, norm_one, mul_one, mul_zero,
      add_zero] using (h (fun _ => (1 : ℝ)))
  · intro ha u
    rw [pointK_eq hs, pointAvg_zero, mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)

theorem no_average_only (μ : Measure E) {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    ¬ ∃ B : ℝ, ∀ u : E → ℝ,
      pointK (t * c) (u 0) ≤ B * pointAvg μ t u := by
  rintro ⟨B, hB⟩
  have hs : 0 < t * c := mul_pos ht hc
  have h := (sharp_at_scale μ hs.le t 0 B).1 (by
    simpa only [zero_mul, zero_add] using hB)
  exact (not_le_of_gt (lt_min one_pos hs)) h

end

end PR55036Point
```

In particular, in the unweighted normalization, a bound \(K(t,f)\le B(r(t)\|f\|_p+A_t(f))\) on this space holds for every \(f\) exactly when \(B\,r(t)\ge\min(1,t)\). Thus \(r(t)=t\) has optimal uniform prefactor \(B=1\), and no \(r(t)=o(t)\) at zero can work with a fixed finite prefactor.