-- WoomouScalar.lean
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section

open Set

namespace Woomou.SampledScalar

def scalarFlow (a h x : ℝ) : ℝ := Real.exp (a * h) * x

def eulerStep (a h x : ℝ) : ℝ := (1 + a * h) * x

private theorem linear_hd (t s : ℝ) :
    HasDerivAt (fun r : ℝ => t * r) t s := by
  have hi : HasDerivAt (fun r : ℝ => r) 1 s := hasDerivAt_id s
  simpa using hi.const_mul t

private theorem expLinear_hd (t s : ℝ) :
    HasDerivAt (fun r : ℝ => Real.exp (t * r)) (Real.exp (t * s) * t) s := by
  convert! (Real.hasDerivAt_exp (t * s)).comp s (linear_hd t s) using 1 <;> ring

theorem scalarFlow_at_zero (a x : ℝ) : scalarFlow a 0 x = x := by
  simp [scalarFlow]

theorem scalarFlow_hasDerivAt (a h x : ℝ) :
    HasDerivAt (fun r : ℝ => scalarFlow a r x) (a * scalarFlow a h x) h := by
  unfold scalarFlow
  convert! (expLinear_hd a h).mul (hasDerivAt_const h x) using 1 <;> ring

private theorem unit_left : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩

private theorem unit_right : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩

private theorem monoOn_unit {f d : ℝ → ℝ}
    (hf : ∀ s, HasDerivAt f (d s) s)
    (hn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ d s) :
    MonotoneOn f (Icc (0 : ℝ) 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1)
  · exact fun s _ => (hf s).continuousAt.continuousWithinAt
  · exact fun s _ => (hf s).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [(hf s).deriv]
    exact hn s (interior_subset hs)

/- Parameterize the segment from 0 to t by s ↦ t*s. The quadratic
   cap uses the same curvature bound t² exp |t| for either sign of t.
   capGap is the cap minus the exponential remainder, and capSlope
   is its derivative with respect to s. -/

private def capGap (t s : ℝ) : ℝ :=
  (t ^ 2 * Real.exp |t| / 2) * (s * s) - Real.exp (t * s) + (1 + t * s)

private def capSlope (t s : ℝ) : ℝ :=
  (t ^ 2 * Real.exp |t|) * s - Real.exp (t * s) * t + t

private theorem capGap_hd (t s : ℝ) :
    HasDerivAt (capGap t) (capSlope t s) s := by
  have hi : HasDerivAt (fun r : ℝ => r) 1 s := hasDerivAt_id s
  have hq := (hasDerivAt_const s (t ^ 2 * Real.exp |t| / 2)).mul (hi.mul hi)
  have hl := (hasDerivAt_const s (1 : ℝ)).add (linear_hd t s)
  unfold capGap capSlope
  convert! (hq.sub (expLinear_hd t s)).add hl using 1 <;> ring

private theorem capSlope_hd (t s : ℝ) :
    HasDerivAt (capSlope t) (t ^ 2 * (Real.exp |t| - Real.exp (t * s))) s := by
  have hl := linear_hd (t ^ 2 * Real.exp |t|) s
  have he := (expLinear_hd t s).mul (hasDerivAt_const s t)
  unfold capSlope
  convert! (hl.sub he).add (hasDerivAt_const s t) using 1 <;> ring

theorem exp_first_order_error (t : ℝ) :
    |Real.exp t - (1 + t)| ≤ t ^ 2 * Real.exp |t| / 2 := by
  have hm : MonotoneOn (capSlope t) (Icc (0 : ℝ) 1) := by
    refine monoOn_unit
      (d := fun s => t ^ 2 * (Real.exp |t| - Real.exp (t * s)))
      (capSlope_hd t) ?_
    intro s hs
    have hseg : t * s ≤ |t| := calc
      t * s ≤ |t| * s := mul_le_mul_of_nonneg_right (le_abs_self t) hs.1
      _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left hs.2 (abs_nonneg t)
      _ = |t| := mul_one _
    exact mul_nonneg (sq_nonneg t) (sub_nonneg.mpr (Real.exp_le_exp.mpr hseg))
  have hg : MonotoneOn (capGap t) (Icc (0 : ℝ) 1) := by
    refine monoOn_unit (capGap_hd t) ?_
    intro s hs
    simpa [capSlope] using (hm unit_left hs hs.1)
  have hend : 0 ≤ t ^ 2 * Real.exp |t| / 2 - Real.exp t + (1 + t) := by
    simpa [capGap] using (hg unit_left unit_right zero_le_one)
  have hsign : 0 ≤ Real.exp t - (1 + t) := by
    linarith only [Real.add_one_le_exp t]
  rw [abs_of_nonneg hsign]
  linarith only [hend]

/-- One-step state error, with no sign or size restriction on the step. -/
theorem one_step_error (a h x : ℝ) :
    |scalarFlow a h x - eulerStep a h x| ≤
      |x| * (a * h) ^ 2 * Real.exp |a * h| / 2 := by
  unfold scalarFlow eulerStep
  rw [← sub_mul, abs_mul]
  calc
    |Real.exp (a * h) - (1 + a * h)| * |x|
        ≤ ((a * h) ^ 2 * Real.exp |a * h| / 2) * |x| :=
          mul_le_mul_of_nonneg_right (exp_first_order_error (a * h)) (abs_nonneg x)
    _ = _ := by ring

private theorem unit_ends_of_zero_derivative {v : ℝ → ℝ}
    (hd : ∀ s, HasDerivAt v 0 s) : v 1 = v 0 := by
  have hm : MonotoneOn v (Icc (0 : ℝ) 1) :=
    monoOn_unit (d := fun _ => 0) hd (fun _ _ => le_rfl)
  have hdneg : ∀ s, HasDerivAt (fun r => -(v r)) 0 s := by
    intro s
    convert! (hd s).neg using 1 <;> simp
  have hn : MonotoneOn (fun r => -(v r)) (Icc (0 : ℝ) 1) :=
    monoOn_unit (d := fun _ => 0) hdneg (fun _ _ => le_rfl)
  have hp : v 0 ≤ v 1 := hm unit_left unit_right zero_le_one
  have hq : -(v 0) ≤ -(v 1) := hn unit_left unit_right zero_le_one
  exact le_antisymm (by linarith only [hq]) hp

/-- Identify the flow from the differential equation itself.
    Along s ↦ h*s, the weighted state exp ((a*h)*(1-s)) * y (h*s)
    has zero derivative; its two endpoint values give the formula. -/
theorem solution_eq_scalarFlow {y : ℝ → ℝ} (a h : ℝ)
    (hy : ∀ t, HasDerivAt y (a * y t) t) :
    y h = scalarFlow a h (y 0) := by
  have hd : ∀ s, HasDerivAt
      (fun r : ℝ => Real.exp ((a * h) * (1 - r)) * y (h * r)) 0 s := by
    intro s
    have hi : HasDerivAt (fun r : ℝ => r) 1 s := hasDerivAt_id s
    have harg : HasDerivAt (fun r : ℝ => (a * h) * (1 - r)) (-(a * h)) s := by
      convert! (hasDerivAt_const s (a * h)).mul ((hasDerivAt_const s (1 : ℝ)).sub hi)
        using 1 <;> ring
    have he := (Real.hasDerivAt_exp ((a * h) * (1 - s))).comp s harg
    have hyh := (hy (h * s)).comp s (linear_hd h s)
    convert! he.mul hyh using 1 <;> (try simp [Function.comp_def]) <;> ring
  simpa [scalarFlow] using (unit_ends_of_zero_derivative hd)

/-- Version for any trajectory satisfying the scalar IVP, without
    assuming an exponential formula for the trajectory. -/
theorem one_step_error_of_ode {y : ℝ → ℝ} (a h x : ℝ)
    (hy0 : y 0 = x) (hy : ∀ t, HasDerivAt y (a * y t) t) :
    |y h - eulerStep a h x| ≤ |x| * (a * h) ^ 2 * Real.exp |a * h| / 2 := by
  rw [solution_eq_scalarFlow a h hy, hy0]
  exact one_step_error a h x

end Woomou.SampledScalar

#print axioms Woomou.SampledScalar.scalarFlow_hasDerivAt
#print axioms Woomou.SampledScalar.exp_first_order_error
#print axioms Woomou.SampledScalar.one_step_error
#print axioms Woomou.SampledScalar.solution_eq_scalarFlow
#print axioms Woomou.SampledScalar.one_step_error_of_ode
