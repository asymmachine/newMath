import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Tactic

namespace TauCeti.FrobeniusReconstruction

open Finset YoungDiagram

/-- Only adjacent entries inside the input length are constrained. -/
def Falling (r : ℕ) (a : ℕ → ℕ) : Prop :=
  ∀ k, k + 1 < r → a (k + 1) < a k

private theorem end_le {r : ℕ} {a : ℕ → ℕ} (ha : Falling r a)
    {i k : ℕ} (hik : i ≤ k) (hk : k < r) : k + a k ≤ i + a i := by
  induction k with
  | zero =>
    have e : i = 0 := by omega
    subst i
    exact le_rfl
  | succ k ih =>
    by_cases e : i = k + 1
    · subst i
      exact le_rfl
    · have p := ih (by omega : i ≤ k) (by omega : k < r)
      have q := ha k hk
      omega

/-- Union of the inclusive horizontal and vertical diagonal segments. -/
def bands (r : ℕ) (a b : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  (range r).biUnion fun k =>
    ({k} ×ˢ Icc k (k + a k)) ∪ (Icc k (k + b k) ×ˢ {k})

theorem bands_iff (r : ℕ) (a b : ℕ → ℕ) (i j : ℕ) :
    (i, j) ∈ bands r a b ↔
      (i < r ∧ i ≤ j ∧ j ≤ i + a i) ∨
      (j < r ∧ j ≤ i ∧ i ≤ j + b j) := by
  simp only [bands, mem_biUnion, mem_range, mem_union, mem_product,
    mem_singleton, mem_Icc]
  constructor
  · rintro ⟨k, hk, h | h⟩
    · obtain ⟨e, u, v⟩ := h
      subst i
      exact Or.inl ⟨hk, u, v⟩
    · obtain ⟨⟨u, v⟩, e⟩ := h
      subst j
      exact Or.inr ⟨hk, u, v⟩
  · rintro (⟨h, u, v⟩ | ⟨h, u, v⟩)
    · exact ⟨i, h, Or.inl ⟨rfl, u, v⟩⟩
    · exact ⟨j, h, Or.inr ⟨⟨u, v⟩, rfl⟩⟩

variable {r : ℕ} {a b : ℕ → ℕ}

/-- With falling inputs the rectangles under the endpoints add no cells. -/
theorem rect_iff (ha : Falling r a) (hb : Falling r b) (i j : ℕ) :
    (i, j) ∈ bands r a b ↔ ∃ k, k < r ∧
      ((i ≤ k ∧ j ≤ k + a k) ∨ (i ≤ k + b k ∧ j ≤ k)) := by
  rw [bands_iff]
  constructor
  · rintro (⟨h, _, v⟩ | ⟨h, _, v⟩)
    · exact ⟨i, h, Or.inl ⟨le_rfl, v⟩⟩
    · exact ⟨j, h, Or.inr ⟨v, le_rfl⟩⟩
  · rintro ⟨k, hk, ⟨u, v⟩ | ⟨u, v⟩⟩
    · rcases le_total i j with h | h
      · have E := end_le ha u hk
        exact Or.inl ⟨by omega, h, by omega⟩
      · have E := end_le hb (h.trans u) hk
        exact Or.inr ⟨by omega, h, by omega⟩
    · rcases le_total i j with h | h
      · have E := end_le ha (h.trans v) hk
        exact Or.inl ⟨by omega, h, by omega⟩
      · have E := end_le hb v hk
        exact Or.inr ⟨by omega, h, by omega⟩

def diagram (ha : Falling r a) (hb : Falling r b) : YoungDiagram where
  cells := bands r a b
  isLowerSet := by
    rintro ⟨i, j⟩ ⟨s, t⟩ ⟨hu, hv⟩ h
    obtain ⟨k, hk, H⟩ := (rect_iff ha hb _ _).mp h
    apply (rect_iff ha hb _ _).mpr
    refine ⟨k, hk, ?_⟩
    rcases H with ⟨u, v⟩ | ⟨u, v⟩
    · exact Or.inl ⟨le_trans hu u, le_trans hv v⟩
    · exact Or.inr ⟨le_trans hu u, le_trans hv v⟩


#print axioms diagram
#print axioms rect_iff
end TauCeti.FrobeniusReconstruction
