import Mathlib.Tactic

open scoped BigOperators
namespace DataAugmentationResearch

/-- A positive finite weighted law has zero variance only for constant data. -/
theorem constant_of_mean_second_moment {H : Type*} [Fintype H]
    (w f : H → ℝ) (m : ℝ) (hw : ∀ i, 0 < w i)
    (hnorm : ∑ i, w i = 1) (hmean : ∑ i, w i * f i = m)
    (hsecond : ∑ i, w i * (f i) ^ 2 = m ^ 2) : ∀ i, f i = m := by
  classical
  have hterm (i : H) : w i * (f i - m) ^ 2 =
      w i * (f i) ^ 2 - (2 * m) * (w i * f i) + m ^ 2 * w i := by ring
  have hv : ∑ i, w i * (f i - m) ^ 2 = 0 := by
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hsecond, hmean, hnorm]
    ring
  intro i
  have hle : w i * (f i - m) ^ 2 ≤ ∑ j, w j * (f j - m) ^ 2 :=
    Finset.single_le_sum (f := fun j ↦ w j * (f j - m) ^ 2)
      (fun j _ ↦ mul_nonneg (hw j).le (sq_nonneg (f j - m)))
      (Finset.mem_univ i)
  rw [hv] at hle
  have heq : w i * (f i - m) ^ 2 = 0 :=
    le_antisymm hle (mul_nonneg (hw i).le (sq_nonneg _))
  have hs : (f i - m) ^ 2 = 0 :=
    (mul_eq_zero.mp heq).resolve_left (ne_of_gt (hw i))
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)

/-- For a data-augmentation kernel, exact stationary diagonal entries already force
    the return conditional to be independent of the hidden state. -/
theorem return_conditional_constant_of_stationary_diagonal
    {H V : Type*} [Fintype H]
    (ph : H → ℝ) (B : H → V → ℝ) (pv : V → ℝ) (T : V → H → ℝ)
    (hph : ∀ h, 0 < ph h) (hnorm : ∑ h, ph h = 1)
    (hmean : ∀ v, ∑ h, ph h * B h v = pv v)
    (bayes : ∀ v h, pv v * T v h = ph h * B h v)
    (hdiag : ∀ v, ∑ h, T v h * B h v = pv v) :
    ∀ h v, B h v = pv v := by
  classical
  intro h v
  have hsecond : ∑ k, ph k * (B k v) ^ 2 = (pv v) ^ 2 := by
    calc
      (∑ k, ph k * (B k v) ^ 2) = ∑ k, (pv v * T v k) * B k v := by
        apply Finset.sum_congr rfl
        intro k _
        rw [bayes]
        ring
      _ = pv v * ∑ k, T v k * B k v := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = (pv v) ^ 2 := by rw [hdiag]; ring
  exact constant_of_mean_second_moment ph (fun k ↦ B k v) (pv v)
    hph hnorm (hmean v) hsecond h

#print axioms constant_of_mean_second_moment
#print axioms return_conditional_constant_of_stationary_diagonal
end DataAugmentationResearch
