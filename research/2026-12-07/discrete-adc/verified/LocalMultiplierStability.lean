import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Woomou: local contraction at a real fixed point

The analytic inputs are mathlib's real mean value theorem
`exists_deriv_eq_slope` and geometric convergence
`tendsto_pow_atTop_nhds_zero_of_lt_one`.
-/

open Function Set Filter
open scoped Topology

namespace Woomou

/-- The four conclusions on one specified ball, for one specified rate. -/
structure ClosedBallDynamics (f : ℝ → ℝ) (p r q : ℝ) : Prop where
  mapsTo_ball :
    MapsTo f (Metric.closedBall p r) (Metric.closedBall p r)
  iterate_mem :
    ∀ x ∈ Metric.closedBall p r, ∀ n : ℕ,
      f^[n] x ∈ Metric.closedBall p r
  error_le :
    ∀ x ∈ Metric.closedBall p r, ∀ n : ℕ,
      |f^[n] x - p| ≤ q ^ n * |x - p|
  attracts :
    ∀ x ∈ Metric.closedBall p r,
      Tendsto (fun n : ℕ => f^[n] x) atTop (𝓝 p)

/-- Mean value bound for two points of the ball. Neither a fixed point nor
the strict upper bound `q < 1` is needed for this step. -/
theorem abs_sub_le_on_closedBall
    {f : ℝ → ℝ} {p r q : ℝ}
    (hD : ∀ z ∈ Metric.closedBall p r, DifferentiableAt ℝ f z)
    (hB : ∀ z ∈ Metric.closedBall p r, |deriv f z| ≤ q)
    {x y : ℝ} (hx : x ∈ Metric.closedBall p r)
    (hy : y ∈ Metric.closedBall p r) :
    |f x - f y| ≤ q * |x - y| := by
  have ordered {a b : ℝ} (ha : a ∈ Metric.closedBall p r)
      (hb : b ∈ Metric.closedBall p r) (hab : a < b) :
      |f b - f a| ≤ q * |b - a| := by
    have ha' : |a - p| ≤ r := by
      simpa only [Metric.mem_closedBall, Real.dist_eq] using ha
    have hb' : |b - p| ≤ r := by
      simpa only [Metric.mem_closedBall, Real.dist_eq] using hb
    have hseg : Icc a b ⊆ Metric.closedBall p r := by
      intro t ht
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      exact ⟨(abs_le.mp ha').1.trans (sub_le_sub_right ht.1 p),
        (sub_le_sub_right ht.2 p).trans (abs_le.mp hb').2⟩
    have hinterior {t : ℝ} (ht : t ∈ Ioo a b) :
        t ∈ Metric.closedBall p r :=
      hseg (show t ∈ Icc a b from ⟨ht.1.le, ht.2.le⟩)
    have hcont : ContinuousOn f (Icc a b) :=
      fun t ht => (hD t (hseg ht)).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ f (Ioo a b) :=
      fun t ht => (hD t (hinterior ht)).differentiableWithinAt
    have hmvt : ∃ t ∈ Ioo a b, deriv f t = (f b - f a) / (b - a) := by
      apply exists_deriv_eq_slope <;> assumption
    obtain ⟨t, ht, he⟩ := hmvt
    have hden : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
    have hmul : deriv f t * (b - a) = f b - f a := by
      rw [he]
      field_simp [hden] <;> ring
    calc
      |f b - f a| = |deriv f t * (b - a)| := by rw [hmul]
      _ = |deriv f t| * |b - a| := abs_mul _ _
      _ ≤ q * |b - a| :=
        mul_le_mul_of_nonneg_right (hB t (hinterior ht)) (abs_nonneg _)
  rcases lt_trichotomy x y with h | h | h
  · rw [abs_sub_comm (f x) (f y), abs_sub_comm x y]
    exact ordered hx hy h
  · subst y
    simp
  · exact ordered hy hx h

/-- Local contraction stability, including the rate with prefactor exactly
`|x - p|`. The radius may even be zero. -/
theorem local_contraction_on_ball
    {f : ℝ → ℝ} {p r q : ℝ}
    (hr : 0 ≤ r) (hfix : f p = p) (hq : q < 1)
    (hD : ∀ z ∈ Metric.closedBall p r, DifferentiableAt ℝ f z)
    (hB : ∀ z ∈ Metric.closedBall p r, |deriv f z| ≤ q) :
    ClosedBallDynamics f p r q := by
  have hp : p ∈ Metric.closedBall p r := by
    simpa only [Metric.mem_closedBall, dist_self] using hr
  have hq0 : 0 ≤ q := (abs_nonneg _).trans (hB p hp)
  have hstep (x : ℝ) (hx : x ∈ Metric.closedBall p r) :
      |f x - p| ≤ q * |x - p| := by
    simpa only [hfix] using abs_sub_le_on_closedBall hD hB hx hp

  have hinv : MapsTo f (Metric.closedBall p r) (Metric.closedBall p r) := by
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq]
    calc
      |f x - p| ≤ q * |x - p| := hstep x hx
      _ ≤ 1 * |x - p| := mul_le_mul_of_nonneg_right hq.le (abs_nonneg _)
      _ ≤ r := by
        simpa only [one_mul, Metric.mem_closedBall, Real.dist_eq] using hx

  have hmem (x : ℝ) (hx : x ∈ Metric.closedBall p r) (n : ℕ) :
      f^[n] x ∈ Metric.closedBall p r := by
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hinv ih

  have herr (x : ℝ) (hx : x ∈ Metric.closedBall p r) (n : ℕ) :
      |f^[n] x - p| ≤ q ^ n * |x - p| := by
    induction n with
    | zero =>
      change |x - p| ≤ q ^ 0 * |x - p|
      simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ]
      calc
        |f (f^[n] x) - p| ≤ q * |f^[n] x - p| := hstep _ (hmem x hx n)
        _ ≤ q * (q ^ n * |x - p|) := mul_le_mul_of_nonneg_left ih hq0
        _ = q ^ n * q * |x - p| := by ring

  refine ⟨hinv, hmem, herr, ?_⟩
  intro x hx
  have hgeom : Tendsto (fun n : ℕ => q ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq
  have hconst : Tendsto (fun _ : ℕ => |x - p|) atTop (𝓝 (|x - p|)) :=
    tendsto_const_nhds
  have hscaled : Tendsto (fun n : ℕ => q ^ n * |x - p|) atTop (𝓝 0) := by
    simpa only [zero_mul] using hgeom.mul hconst
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have heps : ∀ᶠ n : ℕ in atTop, q ^ n * |x - p| < ε :=
    (tendsto_order.mp hscaled).2 ε hε
  filter_upwards [heps] with n hn
  simpa only [Real.dist_eq] using (herr x hx n).trans_lt hn

/-- Version with the model hypotheses stated on an open neighborhood `U`
of the entire closed ball. -/
theorem local_contraction_on_open
    {f : ℝ → ℝ} {p r q : ℝ} {U : Set ℝ}
    (hr : 0 ≤ r) (hfix : f p = p) (hq : q < 1)
    (hU : IsOpen U) (hBU : Metric.closedBall p r ⊆ U)
    (hD : DifferentiableOn ℝ f U) (hB : ∀ z ∈ U, |deriv f z| ≤ q) :
    ClosedBallDynamics f p r q := by
  apply local_contraction_on_ball hr hfix hq
  · intro z hz
    exact (hD z (hBU hz)).differentiableAt (hU.mem_nhds (hBU hz))
  · intro z hz
    exact hB z (hBU hz)

/-- Given a derivative function near `p`, continuous at `p`, any rate
strictly between the absolute multiplier and one works on some positive
closed ball. We shrink the open-ball radius before using the ball theorem. -/
theorem exists_radius_of_continuous_multiplier
    {f d : ℝ → ℝ} {p q : ℝ}
    (hfix : f p = p)
    (hD : ∀ᶠ x in 𝓝 p, HasDerivAt f (d x) x)
    (hc : ContinuousAt d p) (hpq : |d p| < q) (hq : q < 1) :
    ∃ r : ℝ, 0 < r ∧ ClosedBallDynamics f p r q := by
  have hlim : Tendsto (fun x : ℝ => |d x|) (𝓝 p) (𝓝 (|d p|)) := by
    simpa only [Real.norm_eq_abs] using hc.tendsto.norm
  have hsmall : ∀ᶠ x in 𝓝 p, |d x| < q :=
    (tendsto_order.mp hlim).2 q hpq
  have hgood : {x : ℝ | HasDerivAt f (d x) x ∧ |d x| < q} ∈ 𝓝 p :=
    hD.and hsmall
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hgood
  have hlocal (x : ℝ) (hx : x ∈ Metric.closedBall p (δ / 2)) :
      HasDerivAt f (d x) x ∧ |d x| < q := by
    have hdist : dist x p ≤ δ / 2 := Metric.mem_closedBall.mp hx
    have hx' : x ∈ Metric.ball p δ := Metric.mem_ball.mpr (by linarith)
    exact hball hx'
  have hr : 0 < δ / 2 := by linarith
  refine ⟨δ / 2, hr, local_contraction_on_ball hr.le hfix hq ?_ ?_⟩
  · intro x hx
    exact (hlocal x hx).1.differentiableAt
  · intro x hx
    rw [(hlocal x hx).1.deriv]
    exact (hlocal x hx).2.le

/-- Polynomial validation: a fixed point whose polynomial multiplier has
absolute value strictly below one has a positive ball with all four
conclusions. There is no derivative-bound-on-a-ball assumption here. -/
theorem polynomial_multiplier_stability
    (P : Polynomial ℝ) {p : ℝ}
    (hfix : P.eval p = p) (hsmall : |P.derivative.eval p| < 1) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∃ r : ℝ, 0 < r ∧
      ClosedBallDynamics (fun x : ℝ => P.eval x) p r q := by
  let q : ℝ := (|P.derivative.eval p| + 1) / 2
  have hpq : |P.derivative.eval p| < q := by
    dsimp only [q]
    linarith
  have hq : q < 1 := by
    dsimp only [q]
    linarith
  have polyD (R : Polynomial ℝ) (x : ℝ) :
      HasDerivAt (fun t : ℝ => R.eval t) (R.derivative.eval x) x := by
    apply Polynomial.hasDerivAt
  refine ⟨q, (abs_nonneg _).trans hpq.le, hq, ?_⟩
  exact exists_radius_of_continuous_multiplier
    (f := fun x : ℝ => P.eval x) (d := fun x : ℝ => P.derivative.eval x)
    hfix (Eventually.of_forall (polyD P)) (polyD P.derivative p).continuousAt hpq hq

end Woomou

#print axioms Woomou.abs_sub_le_on_closedBall
#print axioms Woomou.local_contraction_on_ball
#print axioms Woomou.local_contraction_on_open
#print axioms Woomou.exists_radius_of_continuous_multiplier
#print axioms Woomou.polynomial_multiplier_stability
