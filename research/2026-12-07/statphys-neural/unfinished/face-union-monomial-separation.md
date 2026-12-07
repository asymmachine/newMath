The forbidden sets must be computed **after discarding faces with a negative active radius**. For example, take \(a=0\), \(r=(1,1,-1)\), and the family \(\{\{1\},\{2\},\{1,2,3\}\}\). The original family forbids no subset. The point \((1,1,0)\) satisfies the surviving coordinate bounds but lies in neither surviving disc. After discarding \(\{1,2,3\}\), the forbidden set \(\{1,2\}\) gives the required separating monomial.

The main theorem below is `FaceCircle.Upper.mem_union_closedFace_iff`. Its reverse direction constructs the support of `z - a` and proves its product is nonzero; it does not assume a face containing the support. `mem_closedFace_iff_balls` identifies the face on the left with the closed-ball predicate used by `FaceCircle.pi_bound`.

```lean
import Mathlib

open Set

namespace FaceCircle.Upper

variable {ι : Type*}

/-- The active coordinates lie in their closed discs; all others are anchored. -/
def closedFace (a : ι → ℂ) (r : ι → ℝ) (F : Finset ι) : Set (ι → ℂ) :=
  {z | (∀ i ∈ F, ‖z i - a i‖ ≤ r i) ∧
       (∀ i, i ∉ F → z i = a i)}

/-- The closed-ball predicate in `FaceCircle.pi_bound`, with radius zero
off the face. This identification does not require nonnegative radii. -/
theorem mem_closedFace_iff_balls [DecidableEq ι]
    (a z : ι → ℂ) (r : ι → ℝ) (F : Finset ι) :
    z ∈ closedFace a r F ↔
      ∀ i, z i ∈ Metric.closedBall (a i) (if i ∈ F then r i else 0) := by
  change z ∈ closedFace a r F ↔
    ∀ i, dist (z i) (a i) ≤ (if i ∈ F then r i else 0)
  simp only [dist_eq_norm]
  constructor
  · rintro ⟨hin, hout⟩ i
    by_cases hi : i ∈ F
    · simpa only [if_pos hi] using hin i hi
    · simp [hi, hout i hi]
  · intro hb
    constructor
    · intro i hi
      simpa only [if_pos hi] using hb i
    · intro i hi
      have h : ‖z i - a i‖ ≤ 0 := by
        simpa only [if_neg hi] using hb i
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

/-- Keep a face precisely when every radius active on it is nonnegative. -/
def surviving (A : Set (Finset ι)) (r : ι → ℝ) : Set (Finset ι) :=
  {F | F ∈ A ∧ ∀ i ∈ F, 0 ≤ r i}

/-- The bound for the shifted coordinate `z i - a i`. -/
noncomputable def cap (A : Set (Finset ι)) (r : ι → ℝ) (i : ι) : ℝ := by
  classical
  exact if (∃ F ∈ surviving A r, i ∈ F) then r i else 0

theorem cap_of_mem {A : Set (Finset ι)} {r : ι → ℝ}
    {F : Finset ι} {i : ι} (hF : F ∈ surviving A r) (hi : i ∈ F) :
    cap A r i = r i := by
  classical
  have h : ∃ G ∈ surviving A r, i ∈ G := ⟨F, hF, hi⟩
  simp only [cap, if_pos h]

theorem cap_nonneg (A : Set (Finset ι)) (r : ι → ℝ) (i : ι) :
    0 ≤ cap A r i := by
  classical
  by_cases h : ∃ F ∈ surviving A r, i ∈ F
  · obtain ⟨F, hF, hi⟩ := h
    rw [cap_of_mem hF hi]
    exact hF.2 i hi
  · simp [cap, h]

/-- Evaluation of the squarefree monomial in the shifted coordinates. -/
noncomputable def squarefree (a : ι → ℂ) (s : Finset ι) (z : ι → ℂ) : ℂ :=
  s.prod (fun i => z i - a i)

/-- Includes the empty product: it is nonzero, with no factor hypotheses. -/
theorem squarefree_ne_zero_iff (a z : ι → ℂ) (s : Finset ι) :
    squarefree a s z ≠ 0 ↔ ∀ i ∈ s, z i ≠ a i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [squarefree]
  | @insert i s his ih =>
      have he : squarefree a (insert i s) z =
          (z i - a i) * squarefree a s z := by
        simp only [squarefree, Finset.prod_insert his]
      rw [he]
      constructor
      · intro hp j hj
        rcases Finset.mem_insert.mp hj with hji | hjs
        · subst j
          intro h
          exact hp (by rw [h, sub_self, zero_mul])
        · have ht : squarefree a s z ≠ 0 := by
            intro h
            exact hp (by rw [h, mul_zero])
          exact (ih.mp ht) j hjs
      · intro hn
        exact mul_ne_zero
          (sub_ne_zero.mpr (hn i (by simp)))
          (ih.mpr (fun j hj => hn j (by simp [hj])))

/-- Membership in the union for the ORIGINAL family is characterized by
coordinate bounds and forbidden-monomial tests for the SURVIVING family. -/
theorem mem_union_closedFace_iff [Fintype ι]
    (A : Set (Finset ι)) (a z : ι → ℂ) (r : ι → ℝ) :
    z ∈ (⋃ F ∈ A, closedFace a r F) ↔
      (∀ i, ‖z i - a i‖ ≤ cap A r i) ∧
      (∀ S : Finset ι, (¬ ∃ F ∈ surviving A r, S ⊆ F) →
        squarefree a S z = 0) := by
  classical
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨F, hFA, hzF⟩
    rcases hzF with ⟨hin, hout⟩
    have hG : F ∈ surviving A r :=
      ⟨hFA, fun i hi => (norm_nonneg (z i - a i)).trans (hin i hi)⟩
    constructor
    · intro i
      by_cases hi : i ∈ F
      · simpa only [cap_of_mem hG hi] using hin i hi
      · rw [hout i hi, sub_self, norm_zero]
        exact cap_nonneg A r i
    · intro S hforbid
      apply Classical.byContradiction
      intro hp
      -- Nonvanishing would force every factor index into this very face.
      refine hforbid ⟨F, hG, ?_⟩
      intro i hi
      by_contra hmiss
      exact ((squarefree_ne_zero_iff a z S).mp hp i hi) (hout i hmiss)
  · rintro ⟨hb, hm⟩
    let S : Finset ι := Finset.univ.filter (fun i => z i ≠ a i)
    have hS (i : ι) : i ∈ S ↔ z i ≠ a i := by
      simp [S]
    have hp : squarefree a S z ≠ 0 :=
      (squarefree_ne_zero_iff a z S).mpr (fun i hi => (hS i).mp hi)
    -- If no surviving face contained S, its test would contradict hp.
    have hcover : ∃ F ∈ surviving A r, S ⊆ F :=
      Classical.byContradiction (fun h => hp (hm S h))
    obtain ⟨F, hF, hsub⟩ := hcover
    refine ⟨F, hF.1, ?_⟩
    constructor
    · intro i hi
      simpa only [cap_of_mem hF hi] using hb i
    · intro i hi
      by_contra hne
      exact hi (hsub ((hS i).mpr hne))

/-! Boundary cases. -/

/-- A negative radius kills a face only if active on that face. -/
theorem not_mem_closedFace_of_neg {a z : ι → ℂ} {r : ι → ℝ}
    {F : Finset ι} {i : ι} (hi : i ∈ F) (hr : r i < 0) :
    z ∉ closedFace a r F := by
  intro hz
  exact (not_le_of_gt hr) ((norm_nonneg (z i - a i)).trans (hz.1 i hi))

/-- A zero radius freezes its coordinate, whether active or inactive. -/
theorem eq_anchor_of_zero {a z : ι → ℂ} {r : ι → ℝ} {F : Finset ι}
    (hz : z ∈ closedFace a r F) {i : ι} (hr : r i = 0) :
    z i = a i := by
  classical
  by_cases hi : i ∈ F
  · have h : ‖z i - a i‖ ≤ 0 := by
      simpa only [hr] using hz.1 i hi
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  · exact hz.2 i hi

theorem surviving_empty_family (r : ι → ℝ) :
    surviving (∅ : Set (Finset ι)) r = ∅ := by
  apply Set.ext
  intro F
  simp [surviving]

/-- Covers both an empty original family and a family all of whose faces
were discarded. The failing test is exactly `S = ∅`, not a coordinate test. -/
theorem impossible_tests_of_no_survivor
    (A : Set (Finset ι)) (a z : ι → ℂ) (r : ι → ℝ)
    (hG : surviving A r = ∅) :
    ¬ (∀ S : Finset ι, (¬ ∃ F ∈ surviving A r, S ⊆ F) →
        squarefree a S z = 0) := by
  intro hm
  have hn : ¬ ∃ F ∈ surviving A r, (∅ : Finset ι) ⊆ F := by
    rintro ⟨F, hF, _⟩
    simpa [hG] using hF
  simpa [squarefree] using hm (∅ : Finset ι) hn

/-- With no coordinates, the empty tuple belongs precisely when the empty
face is present. The empty family and the family `{∅}` are distinct. -/
theorem mem_union_closedFace_empty_index [IsEmpty ι]
    (A : Set (Finset ι)) (a z : ι → ℂ) (r : ι → ℝ) :
    z ∈ (⋃ F ∈ A, closedFace a r F) ↔ (∅ : Finset ι) ∈ A := by
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨F, hFA, _⟩
    have he : F = (∅ : Finset ι) := Finset.ext (fun i => isEmptyElim i)
    simpa only [he] using hFA
  · intro h
    refine ⟨(∅ : Finset ι), h, ?_⟩
    constructor <;> intro i <;> exact isEmptyElim i

end FaceCircle.Upper

#print axioms FaceCircle.Upper.mem_union_closedFace_iff
```

For the hull argument, each face torus is contained in its own `closedFace`, so the forward implication supplies valid tests on the union of tori. The shifted coordinates use bound `cap A r i`; the forbidden products use bound zero. All are entire polynomials, so the all-bounds test in `TauCeti.mem_mholomorphicHull_iff` transfers these bounds to a hull point. The reverse implication then puts the point in a **single surviving face**, which a product-of-discs bound alone cannot do.

The file targets Lean 4.33.1. It formalizes the finite combinatorial equivalence, not a Tau Ceti polynomial-hull declaration; no compilation log is claimed.