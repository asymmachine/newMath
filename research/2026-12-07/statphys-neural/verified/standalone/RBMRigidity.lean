import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Sigmoid

open scoped BigOperators

namespace RBMRigidity

variable {α : Type*}

theorem prod_bounds (s : Finset α) (f : α → ℝ)
    (hf : ∀ i ∈ s, 0 < f i ∧ f i ≤ 1) :
    0 < (∏ i ∈ s, f i) ∧ (∏ i ∈ s, f i) ≤ 1 := by
  classical
  constructor
  · exact Finset.prod_pos (fun i hi => (hf i hi).1)
  · calc
      (∏ i ∈ s, f i) ≤ ∏ _i ∈ s, (1 : ℝ) :=
        Finset.prod_le_prod (fun i hi => (hf i hi).1.le)
          (fun i hi => (hf i hi).2)
      _ = 1 := by simp

theorem prod_le_entry (s : Finset α) (f : α → ℝ)
    (hf : ∀ i ∈ s, 0 < f i ∧ f i ≤ 1) {j : α} (hj : j ∈ s) :
    (∏ i ∈ s, f i) ≤ f j := by
  classical
  have hrest : (∏ i ∈ s.erase j, f i) ≤ 1 :=
    (prod_bounds (s.erase j) f
      (fun i hi => hf i (Finset.mem_erase.mp hi).2)).2
  calc
    (∏ i ∈ s, f i) = ∏ i ∈ insert j (s.erase j), f i :=
      congrArg (fun t : Finset α => ∏ i ∈ t, f i)
        (Finset.insert_erase hj).symm
    _ = f j * (∏ i ∈ s.erase j, f i) := Finset.prod_insert (by simp)
    _ ≤ f j * 1 := mul_le_mul_of_nonneg_left hrest (hf j hj).1.le
    _ = f j := mul_one _

theorem prod_eq_one_iff_entries (s : Finset α) (f : α → ℝ)
    (hf : ∀ i ∈ s, 0 < f i ∧ f i ≤ 1) :
    (∏ i ∈ s, f i) = 1 ↔ ∀ i ∈ s, f i = 1 := by
  classical
  constructor
  · intro h j hj
    have hle := prod_le_entry s f hf hj
    rw [h] at hle
    exact le_antisymm (hf j hj).2 hle
  · intro h
    calc
      (∏ i ∈ s, f i) = ∏ _i ∈ s, (1 : ℝ) := Finset.prod_congr rfl h
      _ = 1 := by simp

theorem sum_abs_eq_zero_iff_entries (s : Finset α) (w : α → ℝ) :
    (∑ i ∈ s, |w i|) = 0 ↔ ∀ i ∈ s, w i = 0 := by
  classical
  constructor
  · intro h i hi
    have hle : |w i| ≤ ∑ k ∈ s, |w k| :=
      Finset.single_le_sum (fun k _ => abs_nonneg (w k)) hi
    rw [h] at hle
    exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
  · intro h
    calc
      (∑ i ∈ s, |w i|) = ∑ _i ∈ s, (0 : ℝ) :=
        Finset.sum_congr rfl (fun i hi => by rw [h i hi, abs_zero])
      _ = 0 := by simp

end RBMRigidity


open scoped BigOperators

noncomputable section

namespace RBMRigidity

def factor (a : ℝ) : ℝ := 2 * Real.sigmoid (-a)

theorem factor_zero : factor 0 = 1 := by
  norm_num [factor, Real.sigmoid]

theorem factor_strictAnti : StrictAnti factor := by
  intro x y h
  exact mul_lt_mul_of_pos_left
    (Real.sigmoid_strictMono (neg_lt_neg h)) (by norm_num : (0 : ℝ) < 2)

theorem factor_bounds {a : ℝ} (ha : 0 ≤ a) :
    0 < factor a ∧ factor a ≤ 1 := by
  constructor
  · exact mul_pos (by norm_num : (0 : ℝ) < 2) (Real.sigmoid_pos (-a))
  · simpa only [factor_zero] using factor_strictAnti.antitone ha

theorem factor_eq_one_iff {a : ℝ} : factor a = 1 ↔ a = 0 := by
  constructor
  · intro h
    exact factor_strictAnti.injective (h.trans factor_zero.symm)
  · rintro rfl
    exact factor_zero

section Columns

variable {V H : Type*} [Fintype H] (W : H → V → ℝ) (b : V → ℝ)

def radius (j : V) : ℝ := |b j| + ∑ i, |W i j|

theorem radius_nonneg (j : V) : 0 ≤ radius W b j :=
  add_nonneg (abs_nonneg _) (Finset.sum_nonneg (fun i _ => abs_nonneg (W i j)))

theorem radius_eq_zero_iff (j : V) :
    radius W b j = 0 ↔ b j = 0 ∧ ∀ i, W i j = 0 := by
  constructor
  · intro h
    change |b j| + (∑ i, |W i j|) = 0 at h
    have hb : 0 ≤ |b j| := abs_nonneg _
    have hs : 0 ≤ ∑ i, |W i j| :=
      Finset.sum_nonneg (fun i _ => abs_nonneg (W i j))
    have hz : (∑ i, |W i j|) = 0 := by linarith
    refine ⟨abs_eq_zero.mp (by linarith), ?_⟩
    intro i
    exact (sum_abs_eq_zero_iff_entries Finset.univ
      (fun k => W k j)).mp hz i (Finset.mem_univ i)
  · rintro ⟨hb, hw⟩
    simp [radius, hb, hw]

variable [Fintype V]

def epsilon : ℝ := ∏ j, factor (radius W b j)

theorem epsilon_bounds : 0 < epsilon W b ∧ epsilon W b ≤ 1 :=
  prod_bounds Finset.univ (fun j => factor (radius W b j))
    (fun j _ => factor_bounds (radius_nonneg W b j))

/-- A lower bound on any one column radius gives an upper bound
    on the whole minorization constant. -/
theorem epsilon_le_factor_of_le_radius (j : V) {t : ℝ}
    (ht : t ≤ radius W b j) : epsilon W b ≤ factor t := by
  exact (prod_le_entry Finset.univ (fun k => factor (radius W b k))
    (fun k _ => factor_bounds (radius_nonneg W b k))
    (Finset.mem_univ j)).trans (factor_strictAnti.antitone ht)

theorem epsilon_eq_one_iff :
    epsilon W b = 1 ↔ (∀ j, b j = 0) ∧ (∀ i j, W i j = 0) := by
  have hall : epsilon W b = 1 ↔
      ∀ j ∈ (Finset.univ : Finset V), factor (radius W b j) = 1 :=
    prod_eq_one_iff_entries Finset.univ (fun j => factor (radius W b j))
      (fun j _ => factor_bounds (radius_nonneg W b j))
  constructor
  · intro h
    have hcol (j : V) : b j = 0 ∧ ∀ i, W i j = 0 :=
      (radius_eq_zero_iff W b j).mp
        (factor_eq_one_iff.mp (hall.mp h j (Finset.mem_univ j)))
    exact ⟨fun j => (hcol j).1, fun i j => (hcol j).2 i⟩
  · rintro ⟨hb, hw⟩
    apply hall.mpr
    intro j _
    exact factor_eq_one_iff.mpr
      ((radius_eq_zero_iff W b j).mpr ⟨hb j, fun i => hw i j⟩)

end Columns
end RBMRigidity


#print axioms RBMRigidity.epsilon_eq_one_iff
