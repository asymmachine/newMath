import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Average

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

#print axioms PR55036Point.pointK_eq

#print axioms PR55036Point.no_average_only
