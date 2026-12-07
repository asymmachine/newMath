import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Woomou: gain/offset reconstruction and sample-and-hold estimates

The abstract bounds require a quantization-error hypothesis only at the
input actually quantized. The `nearest` corollaries discharge that
hypothesis for an unbounded uniform grid with positive step.

Two distinct saturation conventions are treated: clipping the quantized
output, and clipping the input before quantization.

These are ideal real-valued model lemmas.
-/

open scoped NNReal

namespace Woomou.BifADC.Chain

private theorem triSub (a b c : ℝ) :
    |a - c| ≤ |a - b| + |b - c| := by
  simpa only [Real.dist_eq] using (dist_triangle a b c)

private theorem triAdd (a b : ℝ) :
    |a + b| ≤ |a| + |b| := by
  first
  | exact?
  | simpa using (triSub (a + b) b 0)

/-! ## Gain and offset -/

noncomputable def reconstruct (q : ℝ → ℝ) (g o x : ℝ) : ℝ :=
  g * q x + o

/-- Transfer any pointwise absolute-error bound through affine reconstruction. -/
theorem gain_offset_of_error (q : ℝ → ℝ) (g o x ε : ℝ)
    (hx : |q x - x| ≤ ε) :
    |reconstruct q g o x - x| ≤
      |g - 1| * |x| + |o| + |g| * ε := by
  have hid : reconstruct q g o x - x =
      (g - 1) * x + o + g * (q x - x) := by
    unfold reconstruct
    ring
  calc
    |reconstruct q g o x - x|
        = |(g - 1) * x + o + g * (q x - x)| := by rw [hid]
    _ ≤ |(g - 1) * x + o| + |g * (q x - x)| := triAdd _ _
    _ ≤ (|(g - 1) * x| + |o|) + |g * (q x - x)| :=
      add_le_add (triAdd _ _) (le_refl _)
    _ = |g - 1| * |x| + |o| + |g| * |q x - x| := by
      simp only [abs_mul]
    _ ≤ |g - 1| * |x| + |o| + |g| * ε :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hx (abs_nonneg g))

/-- Half-step gain/offset bound, with unrestricted signs for `g`, `o`, and `x`. -/
theorem gain_offset (q : ℝ → ℝ) (g o Δ x : ℝ)
    (hq : |q x - x| ≤ Δ / 2) :
    |reconstruct q g o x - x| ≤
      |g - 1| * |x| + |o| + |g| * Δ / 2 := by
  calc
    |reconstruct q g o x - x|
        ≤ |g - 1| * |x| + |o| + |g| * (Δ / 2) :=
      gain_offset_of_error q g o x (Δ / 2) hq
    _ = _ := by ring

/-- If the actual quantizer is `qs`, retain its deviation from the ideal `q`.
No half-step hypothesis is imposed on `qs`. -/
theorem gain_offset_sat (q qs : ℝ → ℝ) (g o Δ x : ℝ)
    (hq : |q x - x| ≤ Δ / 2) :
    |reconstruct qs g o x - x| ≤
      |g - 1| * |x| + |o| + |g| * Δ / 2 + |g| * |qs x - q x| := by
  have hs : |qs x - x| ≤ |qs x - q x| + Δ / 2 :=
    (triSub (qs x) (q x) x).trans (add_le_add (le_refl _) hq)
  calc
    |reconstruct qs g o x - x|
        ≤ |g - 1| * |x| + |o| + |g| * (|qs x - q x| + Δ / 2) :=
      gain_offset_of_error qs g o x _ hs
    _ = _ := by ring

/-! ## Explicit saturation residuals -/

noncomputable def clip (lo hi y : ℝ) : ℝ :=
  min hi (max lo y)

/-- The discarded magnitude is exactly the sum of lower and upper overload.
When `lo ≤ hi`, at most one of these summands is positive. -/
theorem clip_residual (lo hi y : ℝ) (hord : lo ≤ hi) :
    |clip lo hi y - y| = max (lo - y) 0 + max (y - hi) 0 := by
  by_cases hyl : y ≤ lo
  · have hyh : y ≤ hi := hyl.trans hord
    simp only [clip, max_eq_left hyl, min_eq_right hord,
      abs_of_nonneg (sub_nonneg.mpr hyl), max_eq_left (sub_nonneg.mpr hyl),
      max_eq_right (sub_nonpos.mpr hyh), add_zero]
  · have hly : lo ≤ y := le_of_lt (lt_of_not_ge hyl)
    by_cases hyh : y ≤ hi
    · simp only [clip, max_eq_right hly, min_eq_right hyh, sub_self, abs_zero,
        max_eq_right (sub_nonpos.mpr hly), max_eq_right (sub_nonpos.mpr hyh),
        add_zero]
    · have hhy : hi ≤ y := le_of_lt (lt_of_not_ge hyh)
      simp only [clip, max_eq_right hly, min_eq_left hhy,
        abs_of_nonpos (sub_nonpos.mpr hhy), max_eq_right (sub_nonpos.mpr hly),
        max_eq_left (sub_nonneg.mpr hhy), zero_add] <;> ring

/-- Output clipping: the overload is evaluated at `q x`. -/
theorem gain_offset_clip_output (q : ℝ → ℝ) (g o Δ lo hi x : ℝ)
    (hord : lo ≤ hi) (hq : |q x - x| ≤ Δ / 2) :
    |reconstruct (fun z => clip lo hi (q z)) g o x - x| ≤
      |g - 1| * |x| + |o| + |g| * Δ / 2 +
        |g| * (max (lo - q x) 0 + max (q x - hi) 0) := by
  simpa only [clip_residual lo hi (q x) hord] using
    (gain_offset_sat q (fun z => clip lo hi (q z)) g o Δ x hq)

/-- Input clipping: the overload is evaluated at `x`. Only an error bound
at the clipped input is required; `q` need not approximate out-of-range inputs. -/
theorem gain_offset_clip_input (q : ℝ → ℝ) (g o Δ lo hi x : ℝ)
    (hord : lo ≤ hi)
    (hq : |q (clip lo hi x) - clip lo hi x| ≤ Δ / 2) :
    |reconstruct (fun z => q (clip lo hi z)) g o x - x| ≤
      |g - 1| * |x| + |o| + |g| * Δ / 2 +
        |g| * (max (lo - x) 0 + max (x - hi) 0) := by
  have hs : |q (clip lo hi x) - x| ≤ Δ / 2 + |clip lo hi x - x| :=
    (triSub (q (clip lo hi x)) (clip lo hi x) x).trans
      (add_le_add hq (le_refl _))
  calc
    |reconstruct (fun z => q (clip lo hi z)) g o x - x|
        ≤ |g - 1| * |x| + |o| + |g| * (Δ / 2 + |clip lo hi x - x|) :=
      gain_offset_of_error (fun z => q (clip lo hi z)) g o x _ hs
    _ = _ := by rw [clip_residual lo hi x hord]; ring

/-! ## Sample and hold -/

def held (q v : ℝ → ℝ) (tk : ℝ) : ℝ :=
  q (v tk)

/-- Real-constant version, spelling out the Lipschitz hypothesis.
The sample-age assumptions are inequalities on this particular pair of times. -/
theorem sample_hold_real (q v : ℝ → ℝ) (Δ L h J tk t : ℝ)
    (hq : |q (v tk) - v tk| ≤ Δ / 2)
    (hL : 0 ≤ L)
    (hv : ∀ a b : ℝ, |v a - v b| ≤ L * |a - b|)
    (htk : tk ≤ t) (hage : t - tk ≤ h + J) :
    |held q v tk - v t| ≤ Δ / 2 + L * (h + J) := by
  have hmove : |v tk - v t| ≤ L * (t - tk) := by
    calc
      |v tk - v t| ≤ L * |tk - t| := hv tk t
      _ = L * (t - tk) := by
        rw [abs_sub_comm tk t, abs_of_nonneg (sub_nonneg.mpr htk)]
  calc
    |held q v tk - v t| ≤ |q (v tk) - v tk| + |v tk - v t| :=
      triSub (q (v tk)) (v tk) (v t)
    _ ≤ Δ / 2 + L * (t - tk) := add_le_add hq hmove
    _ ≤ Δ / 2 + L * (h + J) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hage hL)

/-- The same estimate using mathlib's metric-space `LipschitzWith`. -/
theorem sample_hold_lipschitz (q v : ℝ → ℝ) (K : ℝ≥0) (Δ h J tk t : ℝ)
    (hq : |q (v tk) - v tk| ≤ Δ / 2)
    (hv : LipschitzWith K v)
    (htk : tk ≤ t) (hage : t - tk ≤ h + J) :
    |held q v tk - v t| ≤ Δ / 2 + (K : ℝ) * (h + J) := by
  refine sample_hold_real q v Δ (K : ℝ) h J tk t hq K.2 ?_ htk hage
  intro a b
  simpa only [Real.dist_eq] using (hv.dist_le_mul a b)

/-! ## Concrete ideal quantizer

`nearest Δ x` rounds `x / Δ` to an integer, with half-integer ties
going to the larger integer, and rescales by `Δ`.
-/

noncomputable def nearest (Δ x : ℝ) : ℝ :=
  Δ * (Int.floor (x / Δ + 1 / 2) : ℝ)

theorem nearest_half_step (Δ : ℝ) (hΔ : 0 < Δ) (x : ℝ) :
    |nearest Δ x - x| ≤ Δ / 2 := by
  let u : ℝ := x / Δ
  let n : ℤ := Int.floor (u + 1 / 2)
  have h₁ : (n : ℝ) ≤ u + 1 / 2 := Int.floor_le (u + 1 / 2)
  have h₂ : u + 1 / 2 < (n : ℝ) + 1 := by
    simpa [n] using (Int.lt_floor_add_one (u + 1 / 2))
  have hn : |(n : ℝ) - u| ≤ 1 / 2 := by
    apply abs_le.mpr
    constructor <;> linarith only [h₁, h₂]
  have hu : Δ * u = x := by
    change Δ * (x / Δ) = x
    field_simp [ne_of_gt hΔ] <;> ring
  calc
    |nearest Δ x - x| = |Δ * ((n : ℝ) - u)| := by
      change |Δ * (n : ℝ) - x| = |Δ * ((n : ℝ) - u)|
      rw [mul_sub, hu]
    _ = Δ * |(n : ℝ) - u| := by rw [abs_mul, abs_of_pos hΔ]
    _ ≤ Δ * (1 / 2) := mul_le_mul_of_nonneg_left hn hΔ.le
    _ = Δ / 2 := by ring

theorem nearest_gain_offset (g o Δ x : ℝ) (hΔ : 0 < Δ) :
    |reconstruct (nearest Δ) g o x - x| ≤
      |g - 1| * |x| + |o| + |g| * Δ / 2 :=
  gain_offset (nearest Δ) g o Δ x (nearest_half_step Δ hΔ x)

theorem nearest_sample_hold (v : ℝ → ℝ) (K : ℝ≥0) (Δ h J tk t : ℝ)
    (hΔ : 0 < Δ) (hv : LipschitzWith K v)
    (htk : tk ≤ t) (hage : t - tk ≤ h + J) :
    |held (nearest Δ) v tk - v t| ≤ Δ / 2 + (K : ℝ) * (h + J) :=
  sample_hold_lipschitz (nearest Δ) v K Δ h J tk t
    (nearest_half_step Δ hΔ (v tk)) hv htk hage

/-! ## Parameter checks -/

-- Both gain and input are negative; no quantizer-error premise is supplied.
example : |reconstruct (nearest 2) (-2) 1 (-3) - (-3)| ≤ 12 := by
  calc
    |reconstruct (nearest 2) (-2) 1 (-3) - (-3)|
        ≤ |(-2 : ℝ) - 1| * |(-3 : ℝ)| + |(1 : ℝ)| + |(-2 : ℝ)| * 2 / 2 :=
      nearest_gain_offset (-2) 1 2 (-3) (by norm_num)
    _ = 12 := by norm_num

-- The sample precedes time zero, and the age attains h + J exactly.
example (v : ℝ → ℝ) (K : ℝ≥0) (hv : LipschitzWith K v) :
    |held (nearest 1) v (-1) - v (1 / 2)| ≤
      1 / 2 + (K : ℝ) * (1 + 1 / 2) :=
  nearest_sample_hold v K 1 1 (1 / 2) (-1) (1 / 2)
    (by norm_num) hv (by norm_num) (by norm_num)

end Woomou.BifADC.Chain

#print axioms Woomou.BifADC.Chain.gain_offset_of_error
#print axioms Woomou.BifADC.Chain.gain_offset
#print axioms Woomou.BifADC.Chain.gain_offset_sat
#print axioms Woomou.BifADC.Chain.clip_residual
#print axioms Woomou.BifADC.Chain.gain_offset_clip_output
#print axioms Woomou.BifADC.Chain.gain_offset_clip_input
#print axioms Woomou.BifADC.Chain.sample_hold_real
#print axioms Woomou.BifADC.Chain.sample_hold_lipschitz
#print axioms Woomou.BifADC.Chain.nearest_half_step
#print axioms Woomou.BifADC.Chain.nearest_gain_offset
#print axioms Woomou.BifADC.Chain.nearest_sample_hold
