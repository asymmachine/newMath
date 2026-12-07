import Mathlib.Tactic
namespace TotalizedCocycle
variable {K : Type*} [Field K]
theorem sharp_cocycle (a b c ab bc abc : K) :
    (a*b/ab)*(ab*c/abc) = (b*c/bc)*(a*bc/abc) ↔
    abc=0 ∨ a*b*c=0 ∨ (ab≠0 ↔ bc≠0) := by
  by_cases hx : abc=0
  · simp [hx]
  by_cases hl : ab=0
  · by_cases hr : bc=0
    · simp [hl,hr]
    · simp only [hl, div_zero, zero_mul, ne_eq, not_true_eq_false, false_iff,
        not_not, hr, or_false, hx, false_or]
      have h : (b*c/bc)*(a*bc/abc) = a*b*c/abc := by
        field_simp [hr,hx]
      rw [h]
      simp [eq_comm, hx]
  · by_cases hr : bc=0
    · simp only [hr, div_zero, zero_mul, mul_zero, ne_eq, not_true_eq_false,
        iff_false, not_not, hl, or_false, hx, false_or]
      have h : (a*b/ab)*(ab*c/abc) = a*b*c/abc := by
        field_simp [hl,hx]
      rw [h]
      simp [hx]
    · simp only [hl,hr,ne_eq,not_false_eq_true,iff_self,or_true]
      field_simp [hl,hr,hx]
#print axioms sharp_cocycle
end TotalizedCocycle
