import Mathlib.Tactic
import Mathlib.Data.Sign.Basic

namespace PR55006Test

section Scalar

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
variable {a b x y r t : K}

/-- Even the zero solution satisfies the sign equality. -/
theorem balance_sign (ha : 0 < a) (hb : 0 < b)
    (h : a * x + b * y = 0) :
    SignType.sign y = -SignType.sign x := by
  have e : b * y = -(a * x) := by linear_combination h
  simpa only [Left.sign_neg, sign_mul, sign_pos ha, sign_pos hb, one_mul]
    using congrArg SignType.sign e

theorem scalar_core (ha : 0 < a) (hb : 0 < b) (hx : x ≠ 0)
    (h : a * x + b * y = 0) :
    x * y < 0 ∧ SignType.sign y = -SignType.sign x := by
  refine ⟨?_, balance_sign ha hb h⟩
  rcases lt_trichotomy x 0 with hn | he | hp
  · have hy : 0 < y := by
      by_contra! hle
      exact (ne_of_lt (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha hn)
        (mul_nonpos_of_nonneg_of_nonpos hb.le hle))) h
    exact mul_neg_of_neg_of_pos hn hy
  · exact (hx he).elim
  · have hy : y < 0 := by
      by_contra! hle
      exact (ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos ha hp)
        (mul_nonneg hb.le hle))) h
    exact mul_neg_of_pos_of_neg hp hy

/-- Closing the t endpoint is sound: the balance itself excludes t = 0. -/
theorem cap_core (hr : r < 1) (ht : 0 ≤ t) (hx : x ≠ 0)
    (h : (1 - r) * x + t * y = 0) :
    x * y < 0 ∧ SignType.sign y = -SignType.sign x := by
  have ha : 0 < 1 - r := sub_pos.mpr hr
  have hn : t ≠ 0 := by
    intro he
    exact (mul_ne_zero ha.ne' hx) (by simpa [he] using h)
  exact scalar_core ha (lt_of_le_of_ne ht hn.symm) hx h

end Scalar

example : (3 : ℤ) * (-2) < 0 ∧
    SignType.sign (-2 : ℤ) = -SignType.sign (3 : ℤ) :=
  scalar_core (a := 2) (b := 3) (by decide) (by decide) (by decide) (by decide)

#print axioms PR55006Test.scalar_core
#print axioms PR55006Test.cap_core
end PR55006Test
