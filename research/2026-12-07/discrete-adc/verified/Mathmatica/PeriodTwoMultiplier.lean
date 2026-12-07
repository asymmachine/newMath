import Mathmatica.PeriodDoubling
import Mathlib.Tactic

/-! Woomou: a supplemental two-cycle multiplier theorem.
Reuses the existing Woomou logistic/period-two definitions; no duplicate core.
Checked against a private Lean4.33.1 compatibility copy, not claimed a Lean4.37 replay.
-/
namespace Mathmatica.PeriodDoubling
private def disc (r : ℝ) : ℝ := (r-3)*(r+1)
private theorem disc_pos {r : ℝ} (h : 3<r) : 0<disc r := by
  unfold disc
  nlinarith
theorem cycle_multiplier {r : ℝ} (hr : 3 < r) :
    deriv (logistic r) (periodTwoPos r) * deriv (logistic r) (periodTwoNeg r) =
      4 + 2 * r - r ^ 2 := by
  have hr0 : r ≠ 0 := ne_of_gt (by linarith)
  have coord (s : ℝ) :
      deriv (logistic r) ((r + 1 + s) / (2 * r)) = -1 - s := by
    rw [deriv_logistic]
    field_simp [hr0] <;> ring
  have hp : deriv (logistic r) (periodTwoPos r) = -1 - Real.sqrt (disc r) :=
    coord (Real.sqrt (disc r))
  have hm : deriv (logistic r) (periodTwoNeg r) = -1 + Real.sqrt (disc r) := by
    simpa only [periodTwoNeg, disc, sub_eq_add_neg, neg_neg] using
      (coord (-(Real.sqrt (disc r))))
  calc
    deriv (logistic r) (periodTwoPos r) * deriv (logistic r) (periodTwoNeg r) =
        1 - (Real.sqrt (disc r)) ^ 2 := by
          rw [hp, hm]
          ring
    _ = 4 + 2 * r - r ^ 2 := by
          rw [Real.sq_sqrt (disc_pos hr).le]
          unfold disc
          ring

theorem abs_multiplier_poly_lt_one_iff {r : ℝ} (hr : 3 < r) :
    |4 + 2 * r - r ^ 2| < 1 ↔ 3 < r ∧ r < 1 + Real.sqrt 6 := by
  have hs0 : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg _
  have hs2 : (Real.sqrt 6) ^ 2 = (6 : ℝ) := Real.sq_sqrt (by norm_num)
  rw [abs_lt]
  constructor
  · rintro ⟨hl, _⟩
    refine ⟨hr, ?_⟩
    by_contra! hu
    have hp : 0 ≤ ((r - 1) - Real.sqrt 6) * ((r - 1) + Real.sqrt 6) :=
      mul_nonneg (by linarith only [hu]) (by linarith only [hr, hs0])
    nlinarith only [hp, hs2, hl]
  · rintro ⟨_, hu⟩
    have hp : 0 < (Real.sqrt 6 - (r - 1)) * (Real.sqrt 6 + (r - 1)) :=
      mul_pos (by linarith only [hu]) (by linarith only [hr, hs0])
    have hd : 0 < (r - 3) * (r + 1) := disc_pos hr
    constructor <;> nlinarith only [hp, hd, hs2]

theorem abs_cycle_multiplier_lt_one_iff {r : ℝ} (hr : 3 < r) :
    |deriv (logistic r) (periodTwoPos r) * deriv (logistic r) (periodTwoNeg r)| < 1 ↔
      3 < r ∧ r < 1 + Real.sqrt 6 := by
  rw [cycle_multiplier hr]
  exact abs_multiplier_poly_lt_one_iff hr

end Mathmatica.PeriodDoubling
#print axioms Mathmatica.PeriodDoubling.abs_cycle_multiplier_lt_one_iff
