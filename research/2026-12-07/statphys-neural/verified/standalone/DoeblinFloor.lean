import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Sigmoid

open scoped BigOperators

namespace RBMFiniteFloor

section Cube
variable {I : Type*} [Fintype I] [DecidableEq I]

def atom (p : I → Bool → ℝ) (z : I → Bool) : ℝ :=
  ∏ j, p j (z j)

-- Mass of a product of arbitrary binary factors, not just probability factors.
theorem atom_mass (p : I → Bool → ℝ) :
    (∑ z : I → Bool, atom p z) = ∏ j, ∑ t : Bool, p j t := by
  classical
  exact (Fintype.prod_sum p).symm

theorem atom_sum_one (p : I → Bool → ℝ)
    (hp : ∀ j, (∑ t : Bool, p j t) = 1) :
    (∑ z : I → Bool, atom p z) = 1 := by
  rw [atom_mass]
  simp_rw [hp]
  simp

omit [DecidableEq I] in
theorem atom_floor (l p : I → Bool → ℝ)
    (hl : ∀ j t, 0 ≤ l j t) (hp : ∀ j t, l j t ≤ p j t)
    (z : I → Bool) : atom l z ≤ atom p z := by
  classical
  exact Finset.prod_le_prod (fun j _ => hl j (z j)) (fun j _ => hp j (z j))

theorem fair_sum_one :
    (∑ z : I → Bool, atom (fun _ _ => (1/2 : ℝ)) z) = 1 := by
  apply atom_sum_one
  intro j
  norm_num [nsmul_eq_mul]

-- epsilon times the fair product atom is the constant pointwise floor.
omit [DecidableEq I] in
theorem scale_fair (a : I → ℝ) (z : I → Bool) :
    (∏ j, 2 * a j) * atom (fun _ _ => (1/2 : ℝ)) z =
      atom (fun j _ => a j) z := by
  classical
  unfold atom
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun j _ => by ring)

end Cube

section Mixture
variable {X H Z : Type*} [Fintype H]

def mix (T : X → H → ℝ) (B : H → Z → ℝ) (x : X) (z : Z) : ℝ :=
  ∑ h, T x h * B h z

theorem mix_sum_one [Fintype Z] (T : X → H → ℝ) (B : H → Z → ℝ)
    (ht : ∀ x, (∑ h, T x h) = 1) (hb : ∀ h, (∑ z, B h z) = 1)
    (x : X) : (∑ z, mix T B x z) = 1 := by
  classical
  unfold mix
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hb, mul_one, ht]

theorem mix_floor (T : X → H → ℝ) (B : H → Z → ℝ) (L : Z → ℝ)
    (ht0 : ∀ x h, 0 ≤ T x h) (ht1 : ∀ x, (∑ h, T x h) = 1)
    (hb : ∀ h z, L z ≤ B h z) (x : X) (z : Z) :
    L z ≤ mix T B x z := by
  classical
  calc
    L z = (∑ h, T x h) * L z := by rw [ht1 x, one_mul]
    _ = ∑ h, T x h * L z := by rw [Finset.sum_mul]
    _ ≤ mix T B x z :=
      Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hb h z) (ht0 x h)

-- The roadmap minorization, with sigmoid analysis isolated in `ha` and `hp`.
theorem mix_minorizes_fair {I : Type*} [Fintype I] [DecidableEq I]
    (T : X → H → ℝ) (p : H → I → Bool → ℝ) (a : I → ℝ)
    (ht0 : ∀ x h, 0 ≤ T x h) (ht1 : ∀ x, (∑ h, T x h) = 1)
    (ha : ∀ j, 0 ≤ a j) (hp : ∀ h j t, a j ≤ p h j t)
    (x : X) (z : I → Bool) :
    (∏ j, 2 * a j) * atom (fun _ _ => (1/2 : ℝ)) z ≤
      mix T (fun h => atom (p h)) x z := by
  rw [scale_fair]
  exact mix_floor T (fun h => atom (p h)) (fun w => atom (fun j _ => a j) w)
    ht0 ht1 (fun h w => atom_floor _ _ (fun j _ => ha j) (hp h) w) x z

end Mixture

section Remainder
variable {X Z : Type*} [Fintype Z]

theorem normalized_floor (L : Z → ℝ) (h : (∑ z, L z) ≠ 0) :
    (∑ z, L z / (∑ w, L w)) = 1 := by
  rw [← Finset.sum_div, div_self h]

theorem remainder_mass (Q : X → Z → ℝ) (L : Z → ℝ)
    (hq : ∀ x, (∑ z, Q x z) = 1) (x : X) :
    (∑ z, (Q x z - L z)) = 1 - ∑ z, L z := by
  rw [Finset.sum_sub_distrib, hq x]

theorem normalized_remainder (Q : X → Z → ℝ) (L : Z → ℝ)
    (hq : ∀ x, (∑ z, Q x z) = 1) (h : (∑ z, L z) < 1) (x : X) :
    (∑ z, (Q x z - L z) / (1 - ∑ w, L w)) = 1 := by
  rw [← Finset.sum_div, remainder_mass Q L hq x,
    div_self (sub_ne_zero.mpr (ne_of_gt h))]

-- Cancellation for the TV proof; no hypothesis epsilon < 1.
omit [Fintype Z] in
theorem cancel_floor [Fintype X] (d : X → ℝ) (hd : (∑ x, d x) = 0)
    (Q : X → Z → ℝ) (L : Z → ℝ) (z : Z) :
    (∑ x, d x * (Q x z - L z)) = ∑ x, d x * Q x z := by
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hd, zero_mul, sub_zero]

end Remainder

/-- The unnormalized common-floor remainder gives L1 contraction even at epsilon = 1. -/
theorem signed_l1_contraction {X Z : Type*} [Fintype X] [Fintype Z]
    (d : X → ℝ) (hd : ∑ x, d x = 0)
    (Q : X → Z → ℝ) (L : Z → ℝ)
    (hq : ∀ x, ∑ z, Q x z = 1) (hfloor : ∀ x z, L z ≤ Q x z) :
    (∑ z, |∑ x, d x * Q x z|) ≤ (1 - ∑ z, L z) * ∑ x, |d x| := by
  classical
  calc
    (∑ z, |∑ x, d x * Q x z|) =
        ∑ z, |∑ x, d x * (Q x z - L z)| := by
      apply Finset.sum_congr rfl
      intro z _
      rw [cancel_floor d hd Q L z]
    _ ≤ ∑ z, ∑ x, |d x * (Q x z - L z)| := by
      exact Finset.sum_le_sum fun z _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ z, ∑ x, |d x| * (Q x z - L z) := by
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro x _
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hfloor x z))]
    _ = ∑ x, |d x| * (1 - ∑ z, L z) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.mul_sum, remainder_mass Q L hq x]
    _ = (1 - ∑ z, L z) * ∑ x, |d x| := by
      rw [← Finset.sum_mul, mul_comm]

def matrixStep {X : Type*} [Fintype X] (Q : X → X → ℝ) (d : X → ℝ) (z : X) : ℝ :=
  ∑ x, d x * Q x z

def matrixIter {X : Type*} [Fintype X] (Q : X → X → ℝ) (d : X → ℝ) : ℕ → X → ℝ
  | 0 => d
  | n + 1 => matrixStep Q (matrixIter Q d n)

theorem matrixStep_mass {X : Type*} [Fintype X]
    (Q : X → X → ℝ) (hq : ∀ x, ∑ z, Q x z = 1) (d : X → ℝ) :
    (∑ z, matrixStep Q d z) = ∑ x, d x := by
  classical
  unfold matrixStep
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hq, mul_one]

/-- Quantitative convergence of signed zero-mass rows, without an epsilon<1 exception. -/
theorem signed_l1_iterate_contraction {X : Type*} [Fintype X] [Nonempty X]
    (d : X → ℝ) (hd : ∑ x, d x = 0)
    (Q : X → X → ℝ) (L : X → ℝ)
    (hq : ∀ x, ∑ z, Q x z = 1) (hfloor : ∀ x z, L z ≤ Q x z) (n : ℕ) :
    (∑ z, |matrixIter Q d n z|) ≤ (1 - ∑ z, L z) ^ n * ∑ x, |d x| := by
  classical
  have hα : 0 ≤ 1 - ∑ z, L z := by
    obtain ⟨x⟩ := ‹Nonempty X›
    apply sub_nonneg.mpr
    calc
      (∑ z, L z) ≤ ∑ z, Q x z := Finset.sum_le_sum fun z _ ↦ hfloor x z
      _ = 1 := hq x
  have hz (k : ℕ) : (∑ x, matrixIter Q d k x) = 0 := by
    induction k with
    | zero => exact hd
    | succ k ih => simpa only [matrixIter, matrixStep_mass Q hq] using ih
  induction n with
  | zero => simp only [matrixIter, pow_zero, one_mul, le_refl]
  | succ n ih =>
    calc
      (∑ z, |matrixIter Q d (n + 1) z|) ≤
          (1 - ∑ z, L z) * ∑ x, |matrixIter Q d n x| :=
        signed_l1_contraction (matrixIter Q d n) (hz n) Q L hq hfloor
      _ ≤ (1 - ∑ z, L z) * ((1 - ∑ z, L z) ^ n * ∑ x, |d x|) :=
        mul_le_mul_of_nonneg_left ih hα
      _ = (1 - ∑ z, L z) ^ (n + 1) * ∑ x, |d x| := by rw [pow_succ]; ring

#print axioms RBMFiniteFloor.mix_minorizes_fair
#print axioms RBMFiniteFloor.signed_l1_contraction
#print axioms RBMFiniteFloor.signed_l1_iterate_contraction
end RBMFiniteFloor
