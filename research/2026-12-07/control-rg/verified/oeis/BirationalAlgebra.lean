import Mathlib.Tactic

namespace LeanMathContribution

/-- The elementary change of variables underlying the proposed X₁(11) model.
This proves only a polynomial identity, not moduli representability or modularity. -/
theorem tate_to_cubic {K : Type*} [Field K] (r s t : K)
    (hs : s ≠ 1) (h₁ : t * (s - 1) = r - s)
    (h₂ : t * (r - 1) = r * (s - 1) ^ 2) :
    ((t + 1) * (s - 1)) ^ 2 + (t + 1) * (s - 1) =
      (t + 1) ^ 3 - (t + 1) ^ 2 := by
  have hx : (t + 1) * (s - 1) = r - 1 := by linear_combination h₁
  have hz : (s - 1) * ((t + 1) * t - r * (s - 1)) = 0 := by
    calc
      _ = t * ((t + 1) * (s - 1)) - r * (s - 1) ^ 2 := by ring
      _ = t * (r - 1) - r * (s - 1) ^ 2 := by rw [hx]
      _ = 0 := sub_eq_zero.mpr h₂
  have he : (t + 1) * t = r * (s - 1) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hs))
  have hr : r = 1 + (t + 1) * (s - 1) := by linear_combination -h₁
  rw [hr] at he
  linear_combination -(t + 1) * he

/-- The inverse rational substitution satisfies the two elementary Tate relations. -/
theorem cubic_to_tate {K : Type*} [Field K] (x y : K) (hx : x ≠ 0)
    (h : y ^ 2 + y = x ^ 3 - x ^ 2) :
    let r := 1 + y
    let s := 1 + y / x
    let t := x - 1
    t * (s - 1) = r - s ∧ t * (r - 1) = r * (s - 1) ^ 2 := by
  dsimp
  constructor
  · field_simp
    all_goals ring
  · field_simp
    linear_combination -y * h

end LeanMathContribution
