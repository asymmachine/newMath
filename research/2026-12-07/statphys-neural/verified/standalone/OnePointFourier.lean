import Mathlib.Tactic

open scoped BigOperators NNReal ENNReal

namespace OnePointFourier

noncomputable section

-- On a unit-mass singleton the evaluated norm is independent of r.
abbrev PointLp (X : Type*) (_r : ℝ≥0∞) := Unit → X

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]

def fourierSum (f : Unit → X) : Unit → X :=
  fun _ => ∑ j : Unit, (1 : ℂ) • f j

theorem fourierSum_eq (f : Unit → X) : fourierSum X f = f := by
  funext i
  cases i
  simp [fourierSum]

def pointOp : (Unit → X) →L[ℂ] (Unit → X) :=
  ContinuousLinearMap.id ℂ (Unit → X)

theorem pointOp_sum (f : Unit → X) : pointOp X f = fourierSum X f := by
  change f = fourierSum X f
  exact (fourierSum_eq X f).symm

theorem norm_pointOp_le : ‖pointOp X‖ ≤ 1 := by
  refine (pointOp X).opNorm_le_bound zero_le_one ?_
  intro f
  change ‖f‖ ≤ 1 * ‖f‖
  simp

theorem norm_pointOp_nontrivial [Nontrivial X] : ‖pointOp X‖ = 1 := by
  refine le_antisymm (norm_pointOp_le X) ?_
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  let f : Unit → X := fun _ => x
  have hf : f ≠ 0 := by
    intro e
    exact hx (congrFun e ())
  have hp : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have h := (pointOp X).le_opNorm f
  change ‖f‖ ≤ ‖pointOp X‖ * ‖f‖ at h
  by_contra! hlt
  have hbad := mul_lt_mul_of_pos_right hlt hp
  rw [one_mul] at hbad
  exact (not_lt_of_ge h) hbad

theorem norm_pointOp_subsingleton [Subsingleton X] : ‖pointOp X‖ = 0 := by
  have hz : pointOp X = 0 := by
    apply ContinuousLinearMap.ext
    intro f
    exact Subsingleton.elim _ _
  rw [hz, norm_zero]

def Bound (p q : ℝ≥0∞) (A : ℝ≥0) : Prop :=
  ∃ T : PointLp X p →L[ℂ] PointLp X q,
    ‖T‖ ≤ (A : ℝ) ∧ ∀ f : PointLp X p, T f = fourierSum X f

theorem bound_iff_norm (p q : ℝ≥0∞) (A : ℝ≥0) :
    Bound X p q A ↔ ‖pointOp X‖ ≤ (A : ℝ) := by
  constructor
  · rintro ⟨T, hA, hsum⟩
    have he : T = pointOp X := by
      apply ContinuousLinearMap.ext
      intro f
      exact (hsum f).trans (pointOp_sum X f).symm
    simpa only [he] using hA
  · intro h
    exact ⟨pointOp X, h, pointOp_sum X⟩

theorem bound_iff (p q : ℝ≥0∞) (A : ℝ≥0) :
    Bound X p q A ↔ Subsingleton X ∨ 1 ≤ A := by
  rw [bound_iff_norm]
  constructor
  · intro h
    rcases subsingleton_or_nontrivial X with hs | hn
    · exact Or.inl hs
    · letI : Nontrivial X := hn
      rw [norm_pointOp_nontrivial X] at h
      exact Or.inr (by exact_mod_cast h)
  · rintro (hs | ha)
    · letI : Subsingleton X := hs
      rw [norm_pointOp_subsingleton X]
      exact A.property
    · exact (norm_pointOp_le X).trans (by exact_mod_cast ha)

theorem bound_zero_iff (p q : ℝ≥0∞) :
    Bound X p q 0 ↔ Subsingleton X := by
  simpa using (bound_iff X p q 0)

end

end OnePointFourier

#print axioms OnePointFourier.bound_iff
#print axioms OnePointFourier.bound_zero_iff
