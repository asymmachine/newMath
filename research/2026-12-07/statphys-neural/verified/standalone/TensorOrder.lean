import Mathlib.Tactic

namespace TensorOrder

def defect {S : Type*} [Mul S] (v : S → ℤ) (a b : S) : ℤ :=
  v a + v b - v (a * b)

theorem defect_cocycle {S : Type*} [Semigroup S]
    (v : S → ℤ) (a b c : S) :
    defect v a b + defect v (a * b) c =
      defect v b c + defect v a (b * c) := by
  simp only [defect, mul_assoc] <;> omega

theorem cocycle_of_order_formula {S : Type*} [Semigroup S]
    (v : S → ℤ) (t : S → S → ℤ)
    (ht : ∀ a b, t a b = defect v a b) (a b c : S) :
    t a b + t (a * b) c = t b c + t a (b * c) := by
  simpa only [ht] using (defect_cocycle v a b c)

def fourTerm {S : Type*} [Mul S] (I : S → ℤ) (z a b : S) : ℤ :=
  I z + I ((a * b) * z) - I (a * z) - I (b * z)

theorem fourTerm_eq_defect {S : Type*} [Mul S]
    (I : S → ℤ) (z a b : S) :
    fourTerm I z a b = defect (fun x : S => I z - I (x * z)) a b := by
  dsimp [fourTerm, defect]
  omega

theorem fourTerm_cocycle {S : Type*} [Semigroup S]
    (I : S → ℤ) (z a b c : S) :
    fourTerm I z a b + fourTerm I z (a * b) c =
      fourTerm I z b c + fourTerm I z a (b * c) :=
  cocycle_of_order_formula (fun x : S => I z - I (x * z))
    (fourTerm I z) (fourTerm_eq_defect I z) a b c

noncomputable def thetaHit (q w : ℂ) : ℤ := by
  classical
  exact if ∃ k : ℤ, w = -(q ^ k) then 1 else 0

theorem theta_integer_order_cocycle (q z a b c : ℂ) :
    fourTerm (thetaHit q) z a b + fourTerm (thetaHit q) z (a * b) c =
      fourTerm (thetaHit q) z b c + fourTerm (thetaHit q) z a (b * c) :=
  fourTerm_cocycle (thetaHit q) z a b c

end TensorOrder

#print axioms TensorOrder.theta_integer_order_cocycle
