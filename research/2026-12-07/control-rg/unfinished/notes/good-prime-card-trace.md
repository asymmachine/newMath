Append this after the `ElevenModel` and `OMA.S_oeis_a366417` developments. The first lemma uses `unfold affineCount`, so the equivalence is with the subtype of the **original filter**. The `+ 1` enters only when applying `goodPrimePoints`.

The excerpt does not include a declaration of `H1` or name its coefficient sequence, so the H1 equivalences take that sequence as `a : ℕ → ℤ`. The `h11` argument is the single equality needed from the finite certificate. I have not run Lean on the append here.

```lean
namespace OMA.S_oeis_a366417

open LeanMathContribution

local instance bridgeNeZero (p : ℕ) [Fact p.Prime] : NeZero p :=
  ⟨(Fact.out : p.Prime).ne_zero⟩

/-- Counting just the raw solution subtype does not require `p ≠ 11`. -/
theorem natCard_solution_eq_affineCount (p : ℕ) [Fact p.Prime] :
    Nat.card (ElevenModel.Solution (ZMod p)) = affineCount p := by
  classical
  have count (s : Finset (CRTResiduePair p))
      (hs : ∀ z : CRTResiduePair p,
        z ∈ s ↔ z.2 ^ 2 + z.2 = z.1 ^ 3 - z.1 ^ 2) :
      Nat.card (ElevenModel.Solution (ZMod p)) = s.card := by
    let e : ElevenModel.Solution (ZMod p) ≃ ↥s :=
      { toFun := fun z => ⟨z.val, (hs z.val).mpr z.property⟩
        invFun := fun z => ⟨z.val, (hs z.val).mp z.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    calc
      Nat.card (ElevenModel.Solution (ZMod p)) = Nat.card ↥s :=
        Nat.card_congr e
      _ = s.card := by simp [Nat.card_eq_fintype_card]
  unfold affineCount
  apply count
  intro z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> intro h <;> linear_combination -h

/-- At a good prime the extra Mathlib point is the point at infinity. -/
theorem natCard_points_eq_affineCount_add_one
    {p : ℕ} [Fact p.Prime] (hp11 : p ≠ 11) :
    Nat.card (ElevenModel.model (ZMod p)).toAffine.Point =
      affineCount p + 1 := by
  classical
  calc
    Nat.card (ElevenModel.model (ZMod p)).toAffine.Point =
        Nat.card (Option (ElevenModel.Solution (ZMod p))) :=
      (Nat.card_congr (ElevenModel.goodPrimePoints hp11)).symm
    _ = Nat.card (ElevenModel.Solution (ZMod p)) + 1 := by
      simp [Nat.card_eq_fintype_card, Nat.add_comm]
    _ = affineCount p + 1 := by rw [natCard_solution_eq_affineCount p]

/-- Both subtractions are in `ℤ`, not truncated subtractions in `ℕ`. -/
theorem sub_affineCount_eq_point_trace
    {p : ℕ} [Fact p.Prime] (hp11 : p ≠ 11) :
    (p : ℤ) - (affineCount p : ℤ) =
      (p : ℤ) + 1 -
        (Nat.card (ElevenModel.model (ZMod p)).toAffine.Point : ℤ) := by
  simp only [natCard_points_eq_affineCount_add_one hp11, Nat.cast_add,
    Nat.cast_one] <;> ring

/-- With the certificate at 11, the all-prime count assertion is equivalent
to the point-trace assertion just at primes other than 11. -/
theorem prime_count_H1_iff_good_point_trace (a : ℕ → ℤ)
    (h11 : (11 : ℤ) - (affineCount 11 : ℤ) = a 11) :
    (∀ (p : ℕ) (hp : p.Prime),
      letI : NeZero p := ⟨hp.ne_zero⟩
      (p : ℤ) - (affineCount p : ℤ) = a p) ↔
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 11 →
      (p : ℤ) + 1 -
        (Nat.card (ElevenModel.model (ZMod p)).toAffine.Point : ℤ) = a p) := by
  constructor
  · intro h p inst hp11
    rw [← sub_affineCount_eq_point_trace hp11]
    exact h p (Fact.out : p.Prime)
  · intro h p hp
    by_cases hb : p = 11
    · subst p
      exact h11
    · letI : Fact p.Prime := ⟨hp⟩
      exact (sub_affineCount_eq_point_trace hb).trans (h p hb)

/-- The bridge for the original rational-valued sequence itself. -/
theorem A366450_good_point_trace
    {p : ℕ} [Fact p.Prime] (hp11 : p ≠ 11) :
    A366450 p =
      (((p : ℤ) + 1 -
        (Nat.card (ElevenModel.model (ZMod p)).toAffine.Point : ℤ) : ℤ) : ℚ) := by
  rw [← sub_affineCount_eq_point_trace hp11]
  push_cast
  exact A366450_prime (Fact.out : p.Prime)

/-- Sequence form of the H1 equivalence: the left side is in `ℚ`,
while the good-prime trace equality on the right is in `ℤ`. -/
theorem A366450_prime_H1_iff_good_point_trace (a : ℕ → ℤ)
    (h11 : A366450 11 = (a 11 : ℚ)) :
    (∀ p : ℕ, p.Prime → A366450 p = (a p : ℚ)) ↔
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 11 →
      (p : ℤ) + 1 -
        (Nat.card (ElevenModel.model (ZMod p)).toAffine.Point : ℤ) = a p) := by
  constructor
  · intro h p inst hp11
    have hh := h p (Fact.out : p.Prime)
    rw [A366450_good_point_trace hp11] at hh
    exact_mod_cast hh
  · intro h p hp
    by_cases hb : p = 11
    · subst p
      exact h11
    · letI : Fact p.Prime := ⟨hp⟩
      rw [A366450_good_point_trace hb, h p hb]

end OMA.S_oeis_a366417
```