```lean
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace LeanMathContribution

open scoped BigOperators

/-- Weight `1 - q` on the `P`-locus and `1` elsewhere. -/
theorem weighted_count {α : Type*} (s : Finset α) (P : α → Prop)
    [DecidablePred P] (q : ℤ) :
    (∑ x ∈ s, if P x then 1 - q else 1) =
      (s.card : ℤ) - q * ((s.filter P).card : ℤ) := by
  have hpart :
      ((s.filter P).card : ℤ) + ((s.filter (fun x => ¬ P x)).card : ℤ) =
        (s.card : ℤ) := by
    simpa only [Nat.cast_add] using
      (congrArg (fun n : ℕ => (n : ℤ))
        (Finset.card_filter_add_card_filter_not (s := s) P))
  calc
    (∑ x ∈ s, if P x then 1 - q else 1) =
        ((s.filter P).card : ℤ) * (1 - q) +
          ((s.filter (fun x => ¬ P x)).card : ℤ) := by
      simp [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
    _ = _ := by
      rw [← hpart]
      ring

/-- A local space of size `p * p` contributes `p * (p - N)`,
where `N` counts the elements satisfying `P`. -/
theorem local_weight_factor {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] (p : ℕ) (hcard : Fintype.card α = p * p) :
    (∑ x : α, if P x then (1 : ℤ) - p else 1) =
      (p : ℤ) * ((p : ℤ) - ((Finset.univ.filter P).card : ℤ)) := by
  calc
    _ = (Fintype.card α : ℤ) -
          (p : ℤ) * ((Finset.univ.filter P).card : ℤ) :=
      weighted_count (Finset.univ : Finset α) P (p : ℤ)
    _ = _ := by
      simp only [hcard, Nat.cast_mul]
      ring

/-- Summing independent local weights over all tuples factors into local sums. -/
theorem independent_local_weights {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] (w : ∀ i, κ i → ℤ) :
    (∑ x : ∀ i, κ i, ∏ i, w i (x i)) = ∏ i, ∑ a, w i a := by
  exact (Fintype.prod_sum w).symm

/-- Transport a global sum along a supplied equivalence, then factor it.
`hW` must identify the weight at each global point, not just its total. -/
theorem weighted_sum_of_crt_equiv
    {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (e : A ≃ (∀ i, κ i)) (W : A → ℤ) (w : ∀ i, κ i → ℤ)
    (hW : ∀ a, W a = ∏ i, w i (e a i)) :
    (∑ a : A, W a) = ∏ i, ∑ b : κ i, w i b := by
  calc
    (∑ a : A, W a) = ∑ x : ∀ i, κ i, ∏ i, w i (x i) :=
      Fintype.sum_equiv e W (fun x => ∏ i, w i (x i)) hW
    _ = _ := independent_local_weights w

end LeanMathContribution
```

`∑ x ∈ s, f x` is **one sum**: `s.sum (fun x => f x)`. `Finset.sum_ite` splits it into two filtered sums. The partition identity is initially in `ℕ`; `congrArg` casts the *whole equality* to `ℤ`, and `Nat.cast_add` exposes the two integer counts. For `local_weight_factor`, applying `weighted_count` directly at `univ` works because `Fintype.card α` is definitionally the card of `univ`. Casting `p * p` before the ring calculation keeps subtraction in `ℤ`, even when the zero count exceeds `p`.

**Arithmetic obligations:** the caller must construct `e`, prove the pointwise identity `hW`, and, to evaluate each local sum with `local_weight_factor`, prove its cardinality hypothesis and identify its filtered count with the intended arithmetic count. The transport theorem constructs none of these from cardinalities alone.

I did not run Lean here. The compilation check in the target mathlib checkout is `lake env lean WeightedCount.lean`.