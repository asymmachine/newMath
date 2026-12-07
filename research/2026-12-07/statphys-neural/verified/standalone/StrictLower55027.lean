import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open scoped BigOperators Matrix

namespace StrictLower55027

section Levels

variable {ι α : Type*} [Fintype ι] [LinearOrder α]

private def lowerLevels (o : ι → α) (i : ι) : Finset α :=
  (Finset.univ.image o).filter (fun a => a < o i)

private theorem level_mem (o : ι → α) (i : ι) :
    o i ∈ Finset.univ.image o :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

private theorem rank_step (o : ι → α) {t i : ι} (h : o t < o i) :
    (lowerLevels o t).card < (lowerLevels o i).card := by
  apply Finset.card_lt_card
  refine lt_of_le_of_ne ?_ ?_
  · intro a ha
    simp only [lowerLevels, Finset.mem_filter] at ha ⊢
    exact ⟨ha.1, lt_trans ha.2 h⟩
  · intro e
    have ht : o t ∈ lowerLevels o i := by
      simpa only [lowerLevels, Finset.mem_filter] using
        And.intro (level_mem o t) h
    rw [← e] at ht
    simpa [lowerLevels] using ht

private theorem rank_bound (o : ι → α) (i : ι) :
    (lowerLevels o i).card < (Finset.univ.image o).card := by
  apply Finset.card_lt_card
  refine lt_of_le_of_ne (Finset.filter_subset _ _) ?_
  intro e
  have hi := level_mem o i
  rw [← e] at hi
  simpa [lowerLevels] using hi

variable [DecidableEq ι]

/-- Strictly raising support kills the power at the number of distinct
levels, or at any larger exponent. -/
theorem pow_zero_of_levels_le {R : Type*} [Semiring R]
    (o : ι → α) (A : Matrix ι ι R)
    (hA : ∀ i j, (¬ (o j < o i)) → A i j = 0)
    {m : ℕ} (hm : (Finset.univ.image o).card ≤ m) :
    A ^ m = 0 := by
  have vanish : ∀ k : ℕ, ∀ i j : ι,
      (lowerLevels o i).card < k → (A ^ k) i j = 0 := by
    intro k
    induction k with
    | zero =>
        intro i j hi
        omega
    | succ k ih =>
        intro i j hi
        rw [pow_succ', Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro t ht
        by_cases h : o t < o i
        · have hstep := rank_step o h
          have htk : (lowerLevels o t).card < k := by omega
          rw [ih t j htk, mul_zero]
        · rw [hA i t h, zero_mul]
  apply Matrix.ext
  intro i j
  exact vanish m i j (lt_of_lt_of_le (rank_bound o i) hm)

/-- In particular, card many factors suffice, without `[Nonempty ι]`. -/
theorem pow_card_zero {R : Type*} [Semiring R]
    (o : ι → α) (A : Matrix ι ι R)
    (hA : ∀ i j, (¬ (o j < o i)) → A i j = 0) :
    A ^ Fintype.card ι = 0 := by
  apply pow_zero_of_levels_le o A hA
  simpa only [Finset.card_univ] using
    (show (Finset.univ.image o).card ≤ (Finset.univ : Finset ι).card by
      apply Finset.card_image_le)

end Levels

private theorem telescope {S : Type*} [Ring S] (x : S) (m : ℕ) :
    (1 - x) * (∑ k ∈ Finset.range m, x ^ k) = 1 - x ^ m ∧
    (∑ k ∈ Finset.range m, x ^ k) * (1 - x) = 1 - x ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      constructor
      · rw [Finset.sum_range_succ, mul_add, ih.1, sub_mul, one_mul,
            ← pow_succ' x m] <;> abel
      · rw [Finset.sum_range_succ, add_mul, ih.2, mul_sub, mul_one,
            ← pow_succ x m] <;> abel

section Inversion

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder α]

/-- Both inverse equations, even for noncommutative coefficient rings. -/
theorem geom_pair {R : Type*} [Ring R]
    (o : ι → α) (L : Matrix ι ι R)
    (hL : ∀ i j, (¬ (o j < o i)) → L i j = 0) :
    (1 + L) * (∑ k ∈ Finset.range (Fintype.card ι), (-L) ^ k) = 1 ∧
    (∑ k ∈ Finset.range (Fintype.card ι), (-L) ^ k) * (1 + L) = 1 := by
  have hn := pow_card_zero o (-L) (by
    intro i j hij
    change -(L i j) = 0
    simp [hL i j hij])
  simpa only [sub_neg_eq_add, hn, sub_zero] using
    (telescope (-L) (Fintype.card ι))

/-- The complex matrix inverse, not just a formal series identity. -/
theorem inv_one_add_eq_geom (o : ι → α) (L : Matrix ι ι ℂ)
    (hL : ∀ i j, (¬ (o j < o i)) → L i j = 0) :
    (1 + L)⁻¹ = ∑ k ∈ Finset.range (Fintype.card ι), (-L) ^ k := by
  apply Matrix.inv_eq_left_inv
  exact (geom_pair o L hL).2

end Inversion

section Weights

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def weightDiag (s : ℂ) (v : ι → ℤ) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun i => s ^ (v i))

theorem weightDiag_inv {s : ℂ} (hs : s ≠ 0) (v : ι → ℤ) :
    (weightDiag s v)⁻¹ = weightDiag s (fun i => -(v i)) := by
  apply Matrix.inv_eq_left_inv
  apply Matrix.ext
  intro i j
  by_cases hij : i = j
  · subst j
    simp only [weightDiag, Matrix.diagonal_mul, Matrix.diagonal_apply_eq,
      Matrix.one_apply_eq]
    rw [← zpow_add₀ hs]
    simp
  · simp only [weightDiag, Matrix.diagonal_mul, Matrix.one_apply_ne hij] <;>
      simp [Matrix.diagonal, hij, Ne.symm hij]

theorem conjugate_apply {s : ℂ} (hs : s ≠ 0) (v : ι → ℤ)
    (A : Matrix ι ι ℂ) (i j : ι) :
    (weightDiag s v * A * (weightDiag s v)⁻¹) i j =
      s ^ (v i - v j) * A i j := by
  rw [weightDiag_inv hs v]
  simp only [weightDiag, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [sub_eq_add_neg, zpow_add₀ hs]
  ring

end Weights

end StrictLower55027

#print axioms StrictLower55027.pow_card_zero
#print axioms StrictLower55027.inv_one_add_eq_geom
#print axioms StrictLower55027.conjugate_apply
