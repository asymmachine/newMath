import Mathlib.Data.Rat.Cast.Order
import FiniteCycleWindow
import Mathmatica.PeriodTwoMultiplier

/-! Woomou: exact finite quantization and the continuum two-cycle multiplier.
The parameter is rational; its real cast is used in the existing logistic map.
This is a comparison of specified models, not a claim about continuum chaos.
-/
namespace WoomouBifADC

theorem quantized_cycle_beyond_continuum_linear_stability
    (r : ℚ) (hr0 : 0≤r) (hr4 : r≤4)
    (hc : gridStep 16 r (11 : Fin 17)=12 ∧ gridStep 16 r (12 : Fin 17)=11) :
    1 < |deriv (Mathmatica.PeriodDoubling.logistic (r : ℝ))
        (Mathmatica.PeriodDoubling.periodTwoPos (r : ℝ)) *
      deriv (Mathmatica.PeriodDoubling.logistic (r : ℝ))
        (Mathmatica.PeriodDoubling.periodTwoNeg (r : ℝ))| := by
  have hr := (edges16_parameter_iff r hr0 hr4).mp hc
  have hlow : (7/2 : ℝ) ≤ (r : ℝ) := by
    have hh : (((7/2 : ℚ) : ℝ)) ≤ (r : ℝ) := Rat.cast_mono hr.1
    norm_num at hh
    exact hh
  have h3 : 3 < (r : ℝ) := by linarith
  rw [Mathmatica.PeriodDoubling.cycle_multiplier h3]
  have hp : 0 ≤ ((r : ℝ)-7/2)*((r : ℝ)+3/2) :=
    mul_nonneg (by linarith) (by linarith)
  have hu : 4+2*(r : ℝ)-(r : ℝ)^2 ≤ -(5/4 : ℝ) := by nlinarith only [hp]
  rw [abs_of_neg (by linarith : 4+2*(r : ℝ)-(r : ℝ)^2<0)]
  linarith

end WoomouBifADC
#print axioms WoomouBifADC.quantized_cycle_beyond_continuum_linear_stability
