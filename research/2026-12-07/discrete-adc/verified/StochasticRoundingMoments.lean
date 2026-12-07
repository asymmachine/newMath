import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Woomou: moments of two-level stochastic rounding

This is a one-input, two-outcome model. The lower outcome `l` has weight
`1 - p` and the upper outcome `u` has weight `p`. There are no assumptions
about a sequence of inputs or about independence between rounding decisions.
-/

noncomputable section

namespace Woomou.StochasticRounding

def upperWeight (l u x : ℝ) : ℝ :=
  (x - l) / (u - l)

def twoMean (l u p : ℝ) : ℝ :=
  (1 - p) * l + p * u

/-- Weighted squared deviation from the weighted mean. -/
def twoVariance (l u p : ℝ) : ℝ :=
  (1 - p) * (l - twoMean l u p) ^ 2 +
    p * (u - twoMean l u p) ^ 2

theorem upperWeight_bounds (l u x : ℝ)
    (hlu : l < u) (hlx : l ≤ x) (hxu : x ≤ u) :
    0 ≤ upperWeight l u x ∧ upperWeight l u x ≤ 1 := by
  have hd : 0 < u - l := sub_pos.mpr hlu
  unfold upperWeight
  constructor
  · exact div_nonneg (sub_nonneg.mpr hlx) (le_of_lt hd)
  · apply (div_le_iff₀ hd).2
    simpa only [one_mul] using (sub_le_sub_right hxu l)

theorem rounded_mean (l u x : ℝ) (hlu : l < u) :
    twoMean l u (upperWeight l u x) = x := by
  have hd : u - l ≠ 0 := ne_of_gt (sub_pos.mpr hlu)
  have hstep : upperWeight l u x * (u - l) = x - l := by
    unfold upperWeight
    exact div_mul_cancel₀ _ hd
  calc
    twoMean l u (upperWeight l u x) =
        l + upperWeight l u x * (u - l) := by
          unfold twoMean
          ring
    _ = x := by
      rw [hstep]
      ring

/-- A polynomial identity for two weights summing to one.
Nonnegativity is needed for a probability interpretation, not for the identity. -/
theorem twoVariance_factor (l u p : ℝ) :
    twoVariance l u p =
      (twoMean l u p - l) * (u - twoMean l u p) := by
  unfold twoVariance twoMean
  ring

theorem rounded_variance (l u x : ℝ) (hlu : l < u) :
    twoVariance l u (upperWeight l u x) = (x - l) * (u - x) := by
  simp only [twoVariance_factor, rounded_mean l u x hlu]

theorem rounded_input_mse (l u x : ℝ) (hlu : l < u) :
    (1 - upperWeight l u x) * (l - x) ^ 2 +
        upperWeight l u x * (u - x) ^ 2 =
      (x - l) * (u - x) := by
  simpa only [twoVariance, rounded_mean l u x hlu] using
    (rounded_variance l u x hlu)

/-- The slack in the bound is exactly the squared distance to the midpoint. -/
theorem product_deficit (l u x : ℝ) :
    (u - l) ^ 2 / 4 - (x - l) * (u - x) =
      (x - (l + u) / 2) ^ 2 := by
  ring

theorem product_bound (l u x : ℝ) :
    (x - l) * (u - x) ≤ (u - l) ^ 2 / 4 := by
  apply sub_nonneg.mp
  rw [product_deficit l u x]
  exact sq_nonneg _

/-- The single-input model: normalized nonnegative weights, exact mean,
exact centered variance, and the variance bound. -/
theorem stochastic_rounding_moments (l u x : ℝ)
    (hlu : l < u) (hlx : l ≤ x) (hxu : x ≤ u) :
    let p : ℝ := (x - l) / (u - l)
    let m : ℝ := (1 - p) * l + p * u
    let v : ℝ := (1 - p) * (l - m) ^ 2 + p * (u - m) ^ 2
    (0 ≤ 1 - p ∧ 0 ≤ p ∧ (1 - p) + p = 1) ∧
      m = x ∧ v = (x - l) * (u - x) ∧ v ≤ (u - l) ^ 2 / 4 := by
  obtain ⟨hp0, hp1⟩ := upperWeight_bounds l u x hlu hlx hxu
  have hsum : (1 - upperWeight l u x) + upperWeight l u x = 1 := by
    ring
  have hm := rounded_mean l u x hlu
  have hv := rounded_variance l u x hlu
  have hb : twoVariance l u (upperWeight l u x) ≤ (u - l) ^ 2 / 4 := by
    rw [hv]
    exact product_bound l u x
  exact ⟨⟨sub_nonneg.mpr hp1, hp0, hsum⟩, hm, hv, hb⟩

theorem variance_eq_bound_iff_midpoint (l u x : ℝ) (hlu : l < u) :
    twoVariance l u (upperWeight l u x) = (u - l) ^ 2 / 4 ↔
      x = (l + u) / 2 := by
  rw [rounded_variance l u x hlu]
  constructor
  · intro h
    have hs : (x - (l + u) / 2) ^ 2 = 0 := by
      rw [← product_deficit l u x, h, sub_self]
    have hm : (x - (l + u) / 2) * (x - (l + u) / 2) = 0 := by
      simpa only [pow_two] using hs
    rcases mul_eq_zero.mp hm with hz | hz <;> exact sub_eq_zero.mp hz
  · intro hx
    rw [hx]
    ring

end Woomou.StochasticRounding

#print axioms Woomou.StochasticRounding.stochastic_rounding_moments
#print axioms Woomou.StochasticRounding.rounded_input_mse
#print axioms Woomou.StochasticRounding.variance_eq_bound_iff_midpoint
