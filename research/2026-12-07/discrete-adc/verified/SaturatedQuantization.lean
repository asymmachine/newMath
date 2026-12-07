import Mathlib.Tactic

/-!
# Woomou: clipping and ideal saturated scalar quantization

Known real-variable model lemmas. The interval endpoints need not be
quantization levels, and the interval is allowed to be a singleton.
-/

set_option autoImplicit false

namespace Woomou.BifADC

open Set

noncomputable section

def clip (L U x : ℝ) : ℝ :=
  min U (max L x)

def overload (L U x : ℝ) : ℝ :=
  max (L - x) (max 0 (x - U))

theorem clip_mem {L U : ℝ} (hLU : L ≤ U) (x : ℝ) :
    clip L U x ∈ Icc L U := by
  change L ≤ min U (max L x) ∧ min U (max L x) ≤ U
  exact ⟨le_min hLU (le_max_left L x), min_le_left _ _⟩

theorem clip_fix {L U x : ℝ} (hx : x ∈ Icc L U) :
    clip L U x = x := by
  rw [clip, max_eq_right hx.1, min_eq_right hx.2]

theorem clip_singleton (a x : ℝ) : clip a a x = a :=
  min_eq_left (le_max_left a x)

/-- A one-sided displacement bound survives both cutoffs. -/
private theorem clip_sub_le {L U a b r : ℝ}
    (hr : 0 ≤ r) (hab : a - b ≤ r) :
    clip L U a - clip L U b ≤ r := by
  have hm : max L a ≤ max L b + r := by
    apply max_le
    · linarith only [le_max_left L b, hr]
    · linarith only [le_max_right L b, hab]
  unfold clip
  rcases le_total U (max L b) with h | h
  · rw [min_eq_left h]
    linarith only [min_le_left U (max L a), hr]
  · rw [min_eq_right h]
    linarith only [min_le_right U (max L a), hm]

/-- Nonexpansiveness itself does not need an ordering assumption on the rails. -/
theorem clip_nonexpansive (L U x y : ℝ) :
    |clip L U x - clip L U y| ≤ |x - y| := by
  have hb := abs_le.mp (le_rfl : |x - y| ≤ |x - y|)
  have hf := clip_sub_le (L := L) (U := U) (a := x) (b := y)
    (abs_nonneg (x - y)) hb.2
  have hyx : y - x ≤ |x - y| := by linarith only [hb.1]
  have hr := clip_sub_le (L := L) (U := U) (a := y) (b := x)
    (abs_nonneg (x - y)) hyx
  exact abs_le.mpr ⟨by linarith only [hr], hf⟩

theorem overload_zero {L U x : ℝ} (hx : x ∈ Icc L U) :
    overload L U x = 0 := by
  rw [overload, max_eq_left (sub_nonpos.mpr hx.2),
    max_eq_right (sub_nonpos.mpr hx.1)]

theorem clip_residual {L U : ℝ} (hLU : L ≤ U) (x : ℝ) :
    |clip L U x - x| = overload L U x := by
  rcases le_total x L with hxL | hLx
  · have hu : x - U ≤ 0 := sub_nonpos.mpr (hxL.trans hLU)
    have hl : 0 ≤ L - x := sub_nonneg.mpr hxL
    rw [clip, max_eq_left hxL, min_eq_right hLU, abs_of_nonneg hl,
      overload, max_eq_left hu, max_eq_left hl]
  · rcases le_total x U with hxU | hUx
    · have hx : x ∈ Icc L U := ⟨hLx, hxU⟩
      rw [clip_fix hx, sub_self, abs_zero, overload_zero hx]
    · have hu : 0 ≤ x - U := sub_nonneg.mpr hUx
      have hl : L - x ≤ x - U := (sub_nonpos.mpr hLx).trans hu
      rw [clip, max_eq_right hLx, min_eq_left hUx,
        abs_of_nonpos (sub_nonpos.mpr hUx), overload,
        max_eq_right hu, max_eq_right hl] <;> ring

/-- Lower bound on the distance to *every* candidate point in the interval. -/
theorem overload_le_dist {L U x z : ℝ} (hz : z ∈ Icc L U) :
    overload L U x ≤ dist x z := by
  have hb := abs_le.mp (le_rfl : |x - z| ≤ |x - z|)
  rw [overload, Real.dist_eq]
  refine max_le ?_ (max_le (abs_nonneg _) ?_)
  · linarith only [hz.1, hb.1]
  · linarith only [hz.2, hb.2]

/-- The lower bound is attained; it is not merely an infimum estimate. -/
theorem overload_isLeast {L U : ℝ} (hLU : L ≤ U) (x : ℝ) :
    IsLeast ((dist x) '' Icc L U) (overload L U x) := by
  constructor
  · refine ⟨clip L U x, clip_mem hLU x, ?_⟩
    rw [Real.dist_eq, abs_sub_comm x (clip L U x)]
    exact clip_residual hLU x
  · rintro d ⟨z, hz, rfl⟩
    exact overload_le_dist hz

theorem interval_distance_formula {L U : ℝ} (hLU : L ≤ U) (x : ℝ) :
    sInf ((dist x) '' Icc L U) = max (L - x) (max 0 (x - U)) := by
  change sInf ((dist x) '' Icc L U) = overload L U x
  have hm := overload_isLeast hLU x
  apply le_antisymm
  · exact csInf_le ⟨overload L U x, hm.2⟩ hm.1
  · apply le_csInf ⟨overload L U x, hm.1⟩
    rintro d ⟨z, hz, rfl⟩
    exact overload_le_dist hz

def Qsat (L U : ℝ) (Q : ℝ → ℝ) (x : ℝ) : ℝ :=
  clip L U (Q x)

/-- Transfer a pointwise unsaturated error budget through saturation. -/
theorem Qsat_error {L U Δ x : ℝ} {Q : ℝ → ℝ}
    (hLU : L ≤ U) (hQ : |Q x - x| ≤ Δ / 2) :
    |Qsat L U Q x - x| ≤ Δ / 2 + overload L U x := by
  calc
    |Qsat L U Q x - x| ≤
        |clip L U (Q x) - clip L U x| + |clip L U x - x| := by
          simpa only [Qsat, Real.dist_eq] using
            (dist_triangle (clip L U (Q x)) (clip L U x) x)
    _ ≤ Δ / 2 + overload L U x :=
      add_le_add ((clip_nonexpansive L U (Q x) x).trans hQ)
        (le_of_eq (clip_residual hLU x))

theorem Qsat_error_of_mem {L U Δ x : ℝ} {Q : ℝ → ℝ}
    (hx : x ∈ Icc L U) (hQ : |Q x - x| ≤ Δ / 2) :
    |Qsat L U Q x - x| ≤ Δ / 2 := by
  simpa only [overload_zero hx, add_zero] using
    (Qsat_error (L := L) (U := U) (Q := Q) (Δ := Δ) (x := x)
      (hx.1.trans hx.2) hQ)

/-- If even the upper end of the rounding budget is below the lower
rail, the error is exactly the lower overload distance. -/
theorem Qsat_error_low {L U Δ x : ℝ} {Q : ℝ → ℝ}
    (hLU : L ≤ U) (hQ : |Q x - x| ≤ Δ / 2) (hfar : x + Δ / 2 ≤ L) :
    |Qsat L U Q x - x| = L - x := by
  have hqL : Q x ≤ L := by linarith only [hfar, (abs_le.mp hQ).2]
  have hxL : x ≤ L := by linarith only [hfar, hQ, abs_nonneg (Q x - x)]
  rw [Qsat, clip, max_eq_left hqL, min_eq_right hLU,
    abs_of_nonneg (sub_nonneg.mpr hxL)]

/-- Corresponding exact error beyond the upper rail. -/
theorem Qsat_error_high {L U Δ x : ℝ} {Q : ℝ → ℝ}
    (hQ : |Q x - x| ≤ Δ / 2) (hfar : U ≤ x - Δ / 2) :
    |Qsat L U Q x - x| = x - U := by
  have hUq : U ≤ Q x := by linarith only [hfar, (abs_le.mp hQ).1]
  have hUx : U ≤ x := by linarith only [hfar, hQ, abs_nonneg (Q x - x)]
  have hm : U ≤ max L (Q x) := hUq.trans (le_max_right L (Q x))
  rw [Qsat, clip, min_eq_left hm, abs_of_nonpos (sub_nonpos.mpr hUx)] <;> ring

/-- Ideal uniform quantizer on the zero-offset `Δ` grid. At a half step
it takes the larger grid point (for `0 < Δ`). -/
def nearest (Δ x : ℝ) : ℝ :=
  Δ * (⌊x / Δ + 1 / 2⌋ : ℝ)

theorem nearest_error {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) :
    |nearest Δ x - x| ≤ Δ / 2 := by
  let t : ℝ := x / Δ + 1 / 2
  have hlo : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
  have hhi : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
  have h₁ := mul_le_mul_of_nonneg_left hlo hΔ.le
  have h₂ := mul_lt_mul_of_pos_left hhi hΔ
  have ht : Δ * t = x + Δ / 2 := by
    change Δ * (x / Δ + 1 / 2) = x + Δ / 2
    field_simp [ne_of_gt hΔ] <;> ring
  rw [ht] at h₁ h₂
  rw [mul_add, mul_one] at h₂
  change |Δ * (⌊t⌋ : ℝ) - x| ≤ Δ / 2
  exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩

/-- Concrete saturated-quantizer estimate with no rounding-error hypothesis. -/
theorem nearest_Qsat_error {L U Δ : ℝ} (hLU : L ≤ U) (hΔ : 0 < Δ) (x : ℝ) :
    |Qsat L U (nearest Δ) x - x| ≤ Δ / 2 + max (L - x) (max 0 (x - U)) :=
  Qsat_error (Q := nearest Δ) (Δ := Δ) hLU (nearest_error hΔ x)

theorem nearest_Qsat_error_of_mem {L U Δ x : ℝ}
    (hΔ : 0 < Δ) (hx : x ∈ Icc L U) :
    |Qsat L U (nearest Δ) x - x| ≤ Δ / 2 :=
  Qsat_error_of_mem (Q := nearest Δ) (Δ := Δ) hx (nearest_error hΔ x)

-- Exact rational checks: both tails, both endpoints, and an interior point.
example :
    List.map (clip (-1) 1) [-(3 / 2), -1, 1 / 4, 1, 3 / 2] =
      [-1, -1, 1 / 4, 1, 1] := by
  norm_num [List.map, clip, min_def, max_def]

example :
    List.map (clip (1 / 4) (1 / 4)) [-(3 / 2), -1, 1 / 4, 1, 3 / 2] =
      [1 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / 4] := by
  simp only [List.map, clip_singleton]

example :
    |Qsat (-1) 1 (nearest (1 / 4)) (7 / 4) - 7 / 4| = 3 / 4 := by
  calc
    _ = (7 / 4 : ℝ) - 1 := by
      apply Qsat_error_high (Δ := (1 / 4 : ℝ))
      · exact nearest_error (by norm_num) _
      · norm_num
    _ = _ := by norm_num

end
end Woomou.BifADC

#print axioms Woomou.BifADC.clip_mem
#print axioms Woomou.BifADC.clip_fix
#print axioms Woomou.BifADC.clip_nonexpansive
#print axioms Woomou.BifADC.clip_residual
#print axioms Woomou.BifADC.overload_isLeast
#print axioms Woomou.BifADC.interval_distance_formula
#print axioms Woomou.BifADC.Qsat_error
#print axioms Woomou.BifADC.Qsat_error_of_mem
#print axioms Woomou.BifADC.Qsat_error_low
#print axioms Woomou.BifADC.Qsat_error_high
#print axioms Woomou.BifADC.nearest_error
#print axioms Woomou.BifADC.nearest_Qsat_error
#print axioms Woomou.BifADC.nearest_Qsat_error_of_mem
