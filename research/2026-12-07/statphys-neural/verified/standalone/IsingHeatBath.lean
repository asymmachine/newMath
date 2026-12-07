import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.Complex.Trigonometric

noncomputable section

namespace TauCeti.IsingHeatBath

-- Algebraic core; b may even be below one here.
def oddsGap (a b : ℝ) : ℝ :=
  a * b / (1 + a * b) - a / (a + b)

theorem oddsGap_factor {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    oddsGap a b =
      ((b - 1) / (1 + b)) *
        (a * (1 + b)^2 / ((1 + a*b) * (a + b))) := by
  have h₁ : 1 + a*b ≠ 0 := by positivity
  have h₂ : a + b ≠ 0 := by positivity
  have h₃ : 1 + b ≠ 0 := by positivity
  unfold oddsGap
  field_simp [h₁, h₂, h₃, mul_ne_zero h₁ h₂] <;> ring

theorem oddsGap_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |oddsGap a b| ≤ |(b - 1) / (1 + b)| := by
  have hd : 0 < (1 + a*b) * (a + b) := by positivity
  have hf : 0 ≤ a * (1 + b)^2 / ((1 + a*b) * (a + b)) := by
    positivity
  have hle : a * (1 + b)^2 / ((1 + a*b) * (a + b)) ≤ 1 := by
    apply (div_le_iff₀ hd).2
    nlinarith only [mul_nonneg hb.le (sq_nonneg (a - 1))]
  rw [oddsGap_factor ha hb, abs_mul, abs_of_nonneg hf]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hle (abs_nonneg ((b - 1) / (1 + b)))

theorem oddsGap_one (b : ℝ) : oddsGap 1 b = (b - 1) / (1 + b) := by
  simp only [oddsGap, one_mul, sub_div]

-- Positive odds obtained by dividing two positive weights.
private theorem odds_div {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (u / v) / (1 + u / v) = u / (u + v) := by
  have h₁ : 1 + u / v ≠ 0 := by positivity
  have h₂ : u + v ≠ 0 := by positivity
  apply (div_eq_div_iff h₁ h₂).2
  field_simp [hv.ne'] <;> ring

def heat (x : ℝ) : ℝ :=
  Real.exp (2*x) / (1 + Real.exp (2*x))

theorem heat_mass (x : ℝ) :
    heat x = Real.exp x / (Real.exp x + Real.exp (-x)) := by
  have e : Real.exp (2*x) = Real.exp x / Real.exp (-x) := by
    rw [← Real.exp_sub, sub_neg_eq_add, two_mul]
  simpa only [heat, e] using
    (odds_div (Real.exp_pos x) (Real.exp_pos (-x)))

theorem sigmoid_eq_heat (x : ℝ) : Real.sigmoid (2*x) = heat x := by
  let t := Real.exp (2*x)
  have ht : 0 < t := Real.exp_pos _
  have e : Real.sigmoid (Real.log t) = t / (1 + t) := by
    rw [Real.sigmoid_def, Real.exp_neg, Real.exp_log ht] <;>
      field_simp [ht.ne', (by positivity : 1 + t ≠ 0),
        (by positivity : t + 1 ≠ 0)] <;> ring
  simpa only [t, Real.log_exp, heat] using e

theorem tanh_mean (x : ℝ) : Real.tanh x = 2 * heat x - 1 := by
  have ht : Real.tanh x = Real.sinh x / Real.cosh x := by
    first | rfl | exact?
  have hs : Real.sinh x = (Real.exp x - Real.exp (-x)) / 2 := by
    first | rfl | exact?
  have hc : Real.cosh x = (Real.exp x + Real.exp (-x)) / 2 := by
    first | rfl | exact?
  have hd : Real.exp x + Real.exp (-x) ≠ 0 := by positivity
  have hd' : (Real.exp x + Real.exp (-x)) / 2 ≠ 0 := by positivity
  rw [ht, hs, hc, heat_mass]
  field_simp [hd, hd'] <;> ring

theorem tanh_ratio (x : ℝ) :
    Real.tanh x = (Real.exp (2*x) - 1) / (1 + Real.exp (2*x)) := by
  rw [tanh_mean, heat]
  field_simp [(by positivity : 1 + Real.exp (2*x) ≠ 0)] <;> ring

private theorem abs_ratio {x : ℝ} (hx : 0 ≤ x) :
    |(Real.exp (2*x) - 1) / (1 + Real.exp (2*x))| = Real.tanh x := by
  have he : (1 : ℝ) ≤ Real.exp (2*x) := by
    simpa only [Real.exp_zero] using
      (Real.exp_le_exp.2 (show (0 : ℝ) ≤ 2*x by linarith))
  rw [tanh_ratio]
  exact abs_of_nonneg (div_nonneg (sub_nonneg.mpr he) (by positivity))

theorem heat_gap (h J : ℝ) :
    heat (h + J) - heat (h - J) =
      oddsGap (Real.exp (2*h)) (Real.exp (2*J)) := by
  simp only [heat, oddsGap, mul_add, mul_sub, Real.exp_add, Real.exp_sub,
    odds_div (Real.exp_pos (2*h)) (Real.exp_pos (2*J))]

def tv (h J : ℝ) : ℝ := |heat (h + J) - heat (h - J)|

theorem tv_odds (h J : ℝ) :
    tv h J = |oddsGap (Real.exp (2*h)) (Real.exp (2 * |J|))| := by
  calc
    tv h J = tv h |J| := by
      rcases le_total 0 J with hJ | hJ
      · rw [abs_of_nonneg hJ]
      · simpa only [tv, abs_of_nonpos hJ, sub_neg_eq_add, ← sub_eq_add_neg]
          using (abs_sub_comm (heat (h + J)) (heat (h - J)))
    _ = _ := congrArg (fun z : ℝ => |z|) (heat_gap h |J|)

theorem tv_le (h J : ℝ) : tv h J ≤ Real.tanh |J| := by
  rw [tv_odds, ← abs_ratio (abs_nonneg J)]
  exact oddsGap_le (Real.exp_pos _) (Real.exp_pos _)

theorem tv_zero (J : ℝ) : tv 0 J = Real.tanh |J| := by
  rw [tv_odds, mul_zero, Real.exp_zero, oddsGap_one]
  exact abs_ratio (abs_nonneg J)

theorem greatestTV (J : ℝ) :
    IsGreatest (Set.range (fun h : ℝ => tv h J)) (Real.tanh |J|) := by
  constructor
  · exact ⟨0, tv_zero J⟩
  · rintro t ⟨h, rfl⟩
    exact tv_le h J

end TauCeti.IsingHeatBath

end
#print axioms TauCeti.IsingHeatBath.greatestTV
