import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
Elementary finite-counting factors for the squarefree CRT identity. The global
arithmetic CRT equivalence is intentionally not assumed proved by these lemmas.
-/

namespace LeanMathContribution
open scoped BigOperators

/-- Weight `1-q` on the zero set and `1` elsewhere has total `card - q * zeros`. -/
theorem weighted_count {α : Type*} (s : Finset α) (P : α → Prop)
    [DecidablePred P] (q : ℤ) :
    (∑ x ∈ s, if P x then 1 - q else 1) =
      (s.card : ℤ) - q * ((s.filter P).card : ℤ) := by
  have hc : ((s.filter P).card : ℤ) + ((s.filter (fun x => ¬ P x)).card : ℤ) =
      (s.card : ℤ) := by
    exact_mod_cast s.card_filter_add_card_filter_not P
  calc
    (∑ x ∈ s, if P x then 1 - q else 1) =
        ((s.filter P).card : ℤ) * (1 - q) +
          ((s.filter (fun x => ¬ P x)).card : ℤ) := by
      rw [Finset.sum_ite]
      simp [Finset.sum_const]
      ring
    _ = (((s.filter P).card : ℤ) + ((s.filter (fun x => ¬ P x)).card : ℤ)) -
        q * ((s.filter P).card : ℤ) := by ring
    _ = (s.card : ℤ) - q * ((s.filter P).card : ℤ) := by rw [hc]

/-- Each local residue-pair space of cardinality `p²` contributes `p*(p-N)`. -/
theorem local_weight_factor {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] (p : ℕ) (hcard : Fintype.card α = p * p) :
    (∑ x : α, if P x then (1 : ℤ) - p else 1) =
      (p : ℤ) * ((p : ℤ) - ((Finset.univ.filter P).card : ℤ)) := by
  rw [weighted_count, Finset.card_univ, hcard]
  push_cast
  ring

/-- The finite sum-product theorem used after an independently proved CRT equivalence. -/
theorem independent_local_weights {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] (w : ∀ i, κ i → ℤ) :
    (∑ x : ∀ i, κ i, ∏ i, w i (x i)) = ∏ i, ∑ a, w i a := by
  exact (Fintype.prod_sum w).symm

/-- Sum factorization once a CRT equivalence and pointwise weight identity are established. -/
theorem weighted_sum_of_equiv {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] (e : α ≃ (∀ i, κ i))
    (f : α → ℤ) (w : ∀ i, κ i → ℤ)
    (hf : ∀ a, f a = ∏ i, w i (e a i)) :
    (∑ a, f a) = ∏ i, ∑ b, w i b := by
  calc
    (∑ a, f a) = ∑ x : ∀ i, κ i, ∏ i, w i (x i) :=
      Fintype.sum_equiv e f (fun x => ∏ i, w i (x i)) hf
    _ = ∏ i, ∑ b, w i b := independent_local_weights w

end LeanMathContribution
