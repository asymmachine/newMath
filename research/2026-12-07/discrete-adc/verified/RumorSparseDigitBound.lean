import Mathlib.Tactic

open scoped BigOperators

namespace Woomou

noncomputable def digitSum {t b Q : ℕ} (c : Fin t → ZMod Q)
    (d : Fin t → Fin b) : ZMod Q :=
  ∑ i : Fin t, c i * ((d i).val : ZMod Q)

theorem card_image_digitSum_le
    {t b Q h : ℕ} (c : Fin t → ZMod Q)
    (s : Finset (Fin t)) (hs : s.card = h)
    (hz : ∀ i ∈ s, c i = 0)
    (words : Finset (Fin t → Fin b)) :
    (words.image (digitSum c)).card ≤ b ^ (t - h) := by
  classical
  let U : Finset (Fin t) := sᶜ
  let g : (↥U → Fin b) → ZMod Q := fun e =>
    ∑ i : Fin t,
      if hi : i ∈ U then c i * ((e ⟨i, hi⟩).val : ZMod Q) else 0

  have hsub : words.image (digitSum c) ⊆ Finset.univ.image g := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨d, _, rfl⟩
    -- Restrict d to U. No default digit on s is needed.
    refine Finset.mem_image.mpr
      ⟨fun i : ↥U => d i.val, Finset.mem_univ _, ?_⟩
    dsimp only [g, digitSum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ U
    · simp [hi]
    · have his : i ∈ s := by simpa [U] using hi
      simp [hi, hz i his]

  calc
    (words.image (digitSum c)).card ≤ (Finset.univ.image g).card :=
      Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (↥U → Fin b)).card :=
      Finset.card_image_le
    _ = b ^ U.card := by simp [Fintype.card_fun]
    _ = b ^ (t - h) := by simp [U, Finset.card_compl, hs]

theorem card_image_univ_digitSum_le
    {t b Q h : ℕ} (c : Fin t → ZMod Q)
    (s : Finset (Fin t)) (hs : s.card = h)
    (hz : ∀ i ∈ s, c i = 0) :
    ((Finset.univ : Finset (Fin t → Fin b)).image (digitSum c)).card
      ≤ b ^ (t - h) :=
  card_image_digitSum_le c s hs hz (Finset.univ : Finset (Fin t → Fin b))

end Woomou

#print axioms Woomou.card_image_univ_digitSum_le
