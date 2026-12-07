Add this import to the header of the supplied file, keeping its existing imports (in particular `Mathlib.Tactic`):

```lean
import Mathlib.NumberTheory.LegendreSymbol.Basic
```

The assumptions are `[Fact p.Prime]` and `hp : p ≠ 2`. Both conclusions are in `ℤ`: in particular, the subtraction is not truncated natural-number subtraction. The proof uses the supplied `quadraticChar_card_sqrts` in its stated orientation, **root count = character + 1**, including when the discriminant is zero.

Append the following after the existing `affineCount` development. This is a source-grounded candidate; I did not run a Lean build or an external API query here.

```lean
namespace OMA.S_oeis_a366417

open scoped BigOperators
open ZMod

private theorem sum_one_test_eq_filter_card
    {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (∑ a : α, if P a then (1 : ℤ) else 0) =
      ((Finset.univ.filter P).card : ℤ) := by
  calc
    _ = ∑ _a ∈ Finset.univ.filter P, (1 : ℤ) := by
      rw [Finset.sum_filter]
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

theorem affineCount_eq_prime_add_quadraticChar_sum
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (affineCount p : ℤ) =
      (p : ℤ) + ∑ x : ZMod p,
        quadraticChar (ZMod p) (4 * x ^ 3 - 4 * x ^ 2 + 1) := by
  have hchar : ringChar (ZMod p) ≠ 2 :=
    (ringChar_zmod_n p).substr hp
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    apply Ring.neg_one_ne_one_of_char_ne_two hchar
    calc
      -(1 : ZMod p) = 1 - 2 := by ring
      _ = 1 := by rw [h, sub_zero]
  have hfour : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by ring]
    exact mul_ne_zero htwo htwo

  let D : ZMod p → ZMod p := fun x => 4 * x ^ 3 - 4 * x ^ 2 + 1
  let e : ZMod p ≃ ZMod p :=
    { toFun := fun y => 2 * y + 1
      invFun := fun t => (t - 1) / 2
      left_inv := by
        intro y
        change (2 * y + 1 - 1) / 2 = y
        apply (div_eq_iff htwo).2
        ring
      right_inv := by
        intro t
        change 2 * ((t - 1) / 2) + 1 = t
        rw [mul_comm (2 : ZMod p), div_mul_cancel₀ _ htwo, sub_add_cancel] }

  -- Use exactly the zero-test in the definition of affineCount.
  have hsquare (x y : ZMod p) :
      x ^ 3 - x ^ 2 - y ^ 2 - y = 0 ↔ (e y) ^ 2 = D x := by
    change x ^ 3 - x ^ 2 - y ^ 2 - y = 0 ↔
      (2 * y + 1) ^ 2 = 4 * x ^ 3 - 4 * x ^ 2 + 1
    constructor
    · intro h
      linear_combination -4 * h
    · intro h
      have hm : (4 : ZMod p) * (x ^ 3 - x ^ 2 - y ^ 2 - y) = 0 := by
        linear_combination -h
      exact (mul_eq_zero.mp hm).resolve_left hfour

  have hfiber (x : ZMod p) :
      (∑ y : ZMod p,
        if x ^ 3 - x ^ 2 - y ^ 2 - y = 0 then (1 : ℤ) else 0) =
        quadraticChar (ZMod p) (D x) + 1 := by
    calc
      _ = ∑ y : ZMod p, if (e y) ^ 2 = D x then (1 : ℤ) else 0 := by
        apply Finset.sum_congr rfl
        intro y _
        simp only [hsquare x y]
      _ = ∑ t : ZMod p, if t ^ 2 = D x then (1 : ℤ) else 0 :=
        e.sum_comp (fun t : ZMod p => if t ^ 2 = D x then (1 : ℤ) else 0)
      _ = ((Finset.univ.filter (fun t : ZMod p => t ^ 2 = D x)).card : ℤ) :=
        sum_one_test_eq_filter_card (fun t : ZMod p => t ^ 2 = D x)
      _ = quadraticChar (ZMod p) (D x) + 1 := by
        simpa only [Set.toFinset_ofPred] using
          (quadraticChar_card_sqrts hchar (D x))

  let W : ZMod p × ZMod p → ℤ := fun z =>
    if z.1 ^ 3 - z.1 ^ 2 - z.2 ^ 2 - z.2 = 0 then 1 else 0
  calc
    (affineCount p : ℤ) = ∑ z : ZMod p × ZMod p, W z :=
      (sum_one_test_eq_filter_card (fun z : ZMod p × ZMod p =>
        z.1 ^ 3 - z.1 ^ 2 - z.2 ^ 2 - z.2 = 0)).symm
    _ = ∑ x : ZMod p, ∑ y : ZMod p, W (x, y) :=
      Fintype.sum_prod_type W
    _ = ∑ x : ZMod p, (quadraticChar (ZMod p) (D x) + 1) :=
      Finset.sum_congr rfl (fun x _ => hfiber x)
    _ = _ := by
      simp [Finset.sum_add_distrib, D, add_comm]

theorem prime_sub_affineCount_eq_neg_quadraticChar_sum
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (p : ℤ) - (affineCount p : ℤ) =
      -(∑ x : ZMod p,
        quadraticChar (ZMod p) (4 * x ^ 3 - 4 * x ^ 2 + 1)) := by
  rw [affineCount_eq_prime_add_quadraticChar_sum hp]
  abel

end OMA.S_oeis_a366417
```