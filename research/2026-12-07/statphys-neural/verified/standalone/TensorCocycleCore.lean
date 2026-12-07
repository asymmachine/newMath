-- TensorCocycleCore.lean
import Mathlib.Tactic

namespace TensorCocycleCore

def factor {M K : Type*} [Mul M] [CommGroupWithZero K]
    (e : M → K) (a b : M) : K :=
  e a * e b / e (a * b)

private theorem mask_iff {K : Type*} [CommGroupWithZero K] (p u v : K) :
    p * (u * u⁻¹) = p * (v * v⁻¹) ↔
      p = 0 ∨ (u = 0 ↔ v = 0) := by
  classical
  by_cases hu : u = 0 <;> by_cases hv : v = 0 <;>
    simp [hu, hv, mul_inv_cancel₀] <;> exact eq_comm

theorem factor_cocycle_iff {M K : Type*} [Semigroup M] [CommGroupWithZero K]
    (e : M → K) (a b c : M) :
    factor e a b * factor e (a * b) c =
        factor e b c * factor e a (b * c) ↔
      e a * e b * e c / e (a * (b * c)) = 0 ∨
        (e (a * b) = 0 ↔ e (b * c) = 0) := by
  let p : K := e a * e b * e c / e (a * (b * c))
  have hL : factor e a b * factor e (a * b) c =
      p * (e (a * b) * (e (a * b))⁻¹) := by
    simp only [factor, p, mul_assoc a b c, div_eq_mul_inv] <;> simp only [mul_assoc, mul_left_comm, mul_comm]
  have hR : factor e b c * factor e a (b * c) =
      p * (e (b * c) * (e (b * c))⁻¹) := by
    simp only [factor, p, div_eq_mul_inv] <;> simp only [mul_assoc, mul_left_comm, mul_comm]
  rw [hL, hR]
  exact mask_iff p (e (a * b)) (e (b * c))

-- Independent rational example: only the intermediate at 2 * 3 vanishes.
example :
    let e : ℚ → ℚ := fun x => if x = 6 then 0 else 1
    factor e 2 3 * factor e (2 * 3) 5 = 0 ∧
      factor e 3 5 * factor e 2 (3 * 5) = 1 := by
  norm_num [factor]

end TensorCocycleCore

#print axioms TensorCocycleCore.factor_cocycle_iff
