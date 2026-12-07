Let \(I\) be nonempty, let \(e_i,n_i\) be finite nonnegative reals, and put
\[
K(t)=\inf_{i\in I}(e_i+t n_i),\qquad t\ge 0.
\]
Then \(K\) is nonnegative, nondecreasing and concave on \([0,\infty)\), and \(K(t)/t\) is nonincreasing on \((0,\infty)\). In particular, for \(s,t>0\),
\[
\boxed{\quad
\min(1,t/s)K(s)\ \le\ K(t)\ \le\ \max(1,t/s)K(s).
\quad}
\]
The upper bound also holds for \(t=0<s\). Both factors are sharp, even among one-element families.

**Infimum argument.** The cost set at each \(t\ge0\) has lower bound zero and contains a finite cost. No upper bound on the *family* is required. For \(a,b\ge0\), \(a+b=1\), fix any \(i\). Then
\[
aK(s)+bK(t)
 \le a(e_i+s n_i)+b(e_i+t n_i)
 =e_i+(as+bt)n_i.
\]
The left side is therefore a lower bound for the entire cost set at \(as+bt\), which proves concavity. For \(0<s\le t\), the two comparisons responsible for the scale bounds are
\[
e_i+s n_i\le e_i+t n_i,\qquad
s(e_i+t n_i)\le t(e_i+s n_i).
\]
The first uses \(n_i\ge0\); the second uses \(e_i\ge0\). In the second comparison one can replace the cost at \(t\) on the left by \(K(t)\), divide by \(t\), and take the infimum on the right at \(s\). This proves ratio monotonicity without dividing by \(K(s)\), which could be zero.

The models \((e,n)=(1,0)\) and \((0,1)\) give \(K(r)=1\) and \(K(r)=r\), respectively. Thus the two possible ratios \(1,t/s\) are both realized. For a genuinely **unattained** example, take \(I=(0,\infty)\), \(e_i=i\), \(n_i=1\). Then \(K(t)=t\): \(t\) is a lower bound, and any proposed lower bound \(q>t\) fails at \(i=(q-t)/2\). No cost equals \(K(t)\).

### Standalone real-infimum source

The following file targets Lean 4.33.1 with Mathlib. It uses `csInf_le` on the real `sInf` of the range, and `le_ciInf` in the other direction. The latter's premise itself supplies a lower bound. There is no compilation log for this answer; I do not claim a checked build.

```lean
import Mathlib

namespace PR55036Affine

noncomputable section

structure Costs (ι : Type*) where
  err : ι → ℝ
  pen : ι → ℝ
  err_nn : ∀ i, 0 ≤ err i
  pen_nn : ∀ i, 0 ≤ pen i

namespace Costs

variable {ι : Type*} (c : Costs ι)

def K (t : ℝ) : ℝ :=
  ⨅ i : ι, c.err i + t * c.pen i

theorem range_nonempty [Nonempty ι] (t : ℝ) :
    (Set.range (fun i : ι => c.err i + t * c.pen i)).Nonempty := by
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  exact ⟨_, ⟨i, rfl⟩⟩

theorem cost_nonneg {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    0 ≤ c.err i + t * c.pen i :=
  add_nonneg (c.err_nn i) (mul_nonneg ht (c.pen_nn i))

theorem range_bddBelow {t : ℝ} (ht : 0 ≤ t) :
    BddBelow (Set.range (fun i : ι => c.err i + t * c.pen i)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact c.cost_nonneg ht i

-- No typeclass for nonemptiness is needed in this direction:
-- the argument i itself witnesses membership.
theorem K_le_cost {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    c.K t ≤ c.err i + t * c.pen i := by
  change sInf (Set.range (fun j : ι => c.err j + t * c.pen j)) ≤ _
  exact csInf_le (c.range_bddBelow ht) ⟨i, rfl⟩

-- Here h is the boundedness certificate, at any real parameter t.
theorem le_K [Nonempty ι] {t r : ℝ}
    (h : ∀ i, r ≤ c.err i + t * c.pen i) : r ≤ c.K t := by
  unfold K
  exact le_ciInf h

theorem K_nonneg [Nonempty ι] {t : ℝ} (ht : 0 ≤ t) : 0 ≤ c.K t :=
  c.le_K (c.cost_nonneg ht)

theorem monoOn [Nonempty ι] : MonotoneOn c.K (Set.Ici (0 : ℝ)) := by
  intro s hs t ht hst
  apply c.le_K
  intro i
  exact (c.K_le_cost hs i).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right hst (c.pen_nn i)) _)

theorem chord [Nonempty ι] {s t a b : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    a * c.K s + b * c.K t ≤ c.K (a * s + b * t) := by
  apply c.le_K
  intro i
  calc
    a * c.K s + b * c.K t ≤
        a * (c.err i + s * c.pen i) + b * (c.err i + t * c.pen i) :=
      add_le_add
        (mul_le_mul_of_nonneg_left (c.K_le_cost hs i) ha)
        (mul_le_mul_of_nonneg_left (c.K_le_cost ht i) hb)
    _ = (a + b) * c.err i + (a * s + b * t) * c.pen i := by ring
    _ = c.err i + (a * s + b * t) * c.pen i := by rw [hab, one_mul]

theorem concaveOn [Nonempty ι] :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) c.K := by
  constructor
  · apply convex_Ici
  · intro s hs t ht a b ha hb hab
    simpa only [smul_eq_mul] using c.chord hs ht ha hb hab

theorem ratioAnti [Nonempty ι] :
    AntitoneOn (fun t : ℝ => c.K t / t) (Set.Ioi (0 : ℝ)) := by
  intro s hs t ht hst
  change 0 < s at hs
  change 0 < t at ht
  apply (le_div_iff₀ hs).2
  apply c.le_K
  intro i
  have hcross : c.K t * s ≤ (c.err i + s * c.pen i) * t := by
    calc
      c.K t * s ≤ (c.err i + t * c.pen i) * s :=
        mul_le_mul_of_nonneg_right (c.K_le_cost ht.le i) hs.le
      _ ≤ (c.err i + s * c.pen i) * t := by
        nlinarith only [mul_nonneg (c.err_nn i) (sub_nonneg.mpr hst)]
  calc
    c.K t / t * s = c.K t * s / t := by ring
    _ ≤ c.err i + s * c.pen i := (div_le_iff₀ ht).2 hcross

theorem twoScale [Nonempty ι] {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    c.K t ≤ max 1 (t / s) * c.K s := by
  rcases le_total t s with h | h
  · have hr : t / s ≤ 1 := (div_le_iff₀ hs).2 (by simpa using h)
    rw [max_eq_left hr, one_mul]
    exact c.monoOn ht hs.le h
  · have ht' : 0 < t := lt_of_lt_of_le hs h
    have hr : 1 ≤ t / s := (le_div_iff₀ hs).2 (by simpa using h)
    rw [max_eq_right hr]
    have hd : c.K t / t ≤ c.K s / s := c.ratioAnti hs ht' h
    calc
      c.K t ≤ (c.K s * t) / s :=
        (le_div_iff₀ hs).2 ((div_le_div_iff₀ ht' hs).1 hd)
      _ = (t / s) * c.K s := by ring

theorem sandwich [Nonempty ι] {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    min 1 (t / s) * c.K s ≤ c.K t ∧
      c.K t ≤ max 1 (t / s) * c.K s := by
  refine ⟨?_, c.twoScale hs ht.le⟩
  rcases le_total t s with h | h
  · have hr : t / s ≤ 1 := (div_le_iff₀ hs).2 (by simpa using h)
    rw [min_eq_right hr]
    have hd : c.K s / s ≤ c.K t / t := c.ratioAnti ht hs h
    calc
      (t / s) * c.K s = (c.K s / s) * t := by ring
      _ ≤ c.K t := (le_div_iff₀ ht).1 hd
  · have hr : 1 ≤ t / s := (le_div_iff₀ hs).2 (by simpa using h)
    rw [min_eq_left hr, one_mul]
    exact c.monoOn hs.le ht.le h

-- Transport any upper estimate from its observation scale s to t.
theorem transport [Nonempty ι] {s t U : ℝ}
    (hs : 0 < s) (ht : 0 ≤ t) (hU : c.K s ≤ U) :
    c.K t ≤ max 1 (t / s) * U :=
  (c.twoScale hs ht).trans
    (mul_le_mul_of_nonneg_left hU
      ((zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_left _ _)))

-- If there is a budget at every positive radius, optimize the observation
-- radius. The common lower bound for this second infimum is K(t).
theorem transport_iInf [Nonempty ι] {U : ℝ → ℝ}
    (hU : ∀ s, 0 < s → c.K s ≤ U s) {t : ℝ} (ht : 0 ≤ t) :
    c.K t ≤ ⨅ s : Set.Ioi (0 : ℝ), max 1 (t / (s : ℝ)) * U s := by
  letI : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, zero_lt_one⟩⟩
  apply le_ciInf
  intro s
  exact c.transport s.property ht (hU s s.property)

def single (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Costs Unit where
  err := fun _ => a
  pen := fun _ => b
  err_nn := fun _ => ha
  pen_nn := fun _ => hb

theorem single_K {a b t : ℝ} {ha : 0 ≤ a} {hb : 0 ≤ b} (ht : 0 ≤ t) :
    (single a b ha hb).K t = a + t * b := by
  apply le_antisymm
  · exact (single a b ha hb).K_le_cost ht ()
  · exact (single a b ha hb).le_K (fun _ => le_rfl)

-- Even if the proposed universal bound only has to work on Unit,
-- its factor cannot be improved.
theorem factor_iff {s t C : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    (∀ d : Costs Unit, d.K t ≤ C * d.K s) ↔ max 1 (t / s) ≤ C := by
  constructor
  · intro h
    have h₁ := h (single 1 0 (by norm_num) (by norm_num))
    have h₂ := h (single 0 1 (by norm_num) (by norm_num))
    simp only [single_K ht, single_K hs.le, mul_zero, add_zero,
      mul_one, zero_add] at h₁ h₂
    exact max_le h₁ ((div_le_iff₀ hs).2 h₂)
  · intro h d
    exact (d.twoScale hs ht).trans
      (mul_le_mul_of_nonneg_right h (d.K_nonneg hs.le))

end Costs
end
end PR55036Affine
```

### Consequence for `pr55036.diff`: decouple the two radii

In `TauCeti/Analysis/Sobolev/GraphStep/RealInterpolation.lean`, the relevant rewrite is `TauCeti.CompatibleCouple.kFunctional_lpWeakDerivStep_fstToSum`, used with a **nonnegative** parameter in the proof of the private `kFunctional_lpWeakDerivStep_le_of_norm_prev_le`. For fixed \(f\), its index is the whole-space `WeakDerivStep` element \(w\), and its two costs are
\[
e_w=\|f-\texttt{WeakDerivStep.topBaseL}\,\_\,w\|,\qquad n_w=\|w\|.
\]
Here \(w=0\) witnesses nonemptiness. The slope is the **whole graph norm**, not just the norm of `weakFDeriv`. The source uses `WeakDerivStep.norm_le_norm_prev_add_norm_weakFDeriv` to *estimate* that slope for the mollified competitor, not to define it.

Write \(A_f(s)=\fint_{B(0,s)}\|\mu.\mathrm{translateLp}\ p\ h\ f-f\|\,d\mu(h)\). Under exactly the hypotheses of `TauCeti.CompatibleCouple.exists_kFunctional_lpWeakDerivStep_le_setAverage` (in particular \(1\le p<\infty\)), take its single constant \(B\) and apply `transport` with \(U=B(s\|f\|+A_f(s))\). This gives
\[
K(t,f)\ \le\ \max(1,t/s)\,B\bigl(s\|f\|+A_f(s)\bigr)
\qquad (s>0,\ t\ge0).
\]
Thus the radius of the **observed average** need not equal the interpolation parameter. In particular `transport_iInf` allows taking the infimum of these right sides over \(s>0\); it requires neither an optimal radius nor any monotonicity of the ball averages.

Concretely, the following is the local corollary in the source's `section Mollification`, after `exists_kFunctional_lpWeakDerivStep_le_setAverage`, with the standalone declarations above in scope:

```lean
theorem exists_kFunctional_lpWeakDerivStep_le_setAverage_twoScale (hp : p ≠ ∞) :
    ∃ B : ℝ≥0, ∀ (f : Lp F p μ) {s t : ℝ}, 0 < s → 0 ≤ t →
      (lpWeakDerivStep F μ p).kFunctional t ((lpWeakDerivStep F μ p).fstToSum f) ≤
        max 1 (t / s) *
          (B * (s * ‖f‖ + ⨍ h in ball (0 : E) s, ‖μ.translateLp p h f - f‖ ∂μ)) := by
  obtain ⟨B, hB⟩ :=
    exists_kFunctional_lpWeakDerivStep_le_setAverage (F := F) (μ := μ) hp
  refine ⟨B, ?_⟩
  intro f s t hs ht
  let W := WeakDerivStep μ ⊤ p
    (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E))))
  letI : Nonempty W := ⟨(0 : W)⟩
  let c : PR55036Affine.Costs W :=
    { err := fun w => ‖f - WeakDerivStep.topBaseL _ w‖
      pen := fun w => ‖w‖
      err_nn := fun _ => norm_nonneg _
      pen_nn := fun _ => norm_nonneg _ }
  have reprK (r : ℝ) (hr : 0 ≤ r) :
      (lpWeakDerivStep F μ p).kFunctional r ((lpWeakDerivStep F μ p).fstToSum f) =
        c.K r := by
    rw [kFunctional_lpWeakDerivStep_fstToSum hr] <;> rfl
  have h := hB f hs
  rw [reprK s hs.le] at h
  rw [reprK t ht]
  exact c.transport hs ht h
```

Sharpness here concerns the **structural transport factor**, not optimality of the PR's analytic constant \(B\). Nor does transport eliminate the inhomogeneous term: in the supplied point model, `PR55036Point.pointK_eq` gives \(K(s,x)=\min(1,s)\|x\|\), while `PR55036Point.pointAvg_zero` makes every average vanish. This is precisely the obstruction formalized by `PR55036Point.no_average_only`.