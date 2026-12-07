import Mathlib.Tactic

open scoped BigOperators

namespace FinitePointInterpolation

noncomputable section

variable {K A ι : Type*} [Field K] [CommRing A] [Algebra K A]

def normalize (p q : A →ₐ[K] K) (a : A) : A :=
  algebraMap K A ((p a - q a)⁻¹) * (a - algebraMap K A (q a))

theorem normalize_left (p q : A →ₐ[K] K) (a : A) (h : p a ≠ q a) :
    p (normalize p q a) = 1 := by
  simp [normalize, AlgHom.commutes, sub_ne_zero.mpr h]

theorem normalize_right (p q : A →ₐ[K] K) (a : A) :
    q (normalize p q a) = 0 := by
  simp [normalize, AlgHom.commutes]

variable (ev : ι → A →ₐ[K] K)

def Separates : Prop :=
  ∀ i j : ι, i ≠ j → ∃ a : A, ev i a ≠ ev j a

def joint : A →ₐ[K] (ι → K) where
  toFun a i := ev i a
  map_zero' := funext fun i => (ev i).map_zero
  map_one' := funext fun i => (ev i).map_one
  map_add' a b := funext fun i => (ev i).map_add a b
  map_mul' a b := funext fun i => (ev i).map_mul a b
  commutes' c := funext fun i => (ev i).commutes c

theorem ker_joint :
    RingHom.ker (joint ev) = ⨅ i, RingHom.ker (ev i) := by
  ext a
  rw [RingHom.mem_ker, Ideal.mem_iInf]
  constructor
  · intro h i
    exact RingHom.mem_ker.mpr (congrFun h i)
  · intro h
    exact funext fun i => RingHom.mem_ker.mp (h i)

section Products

variable [d : DecidableEq ι] (sep : Separates ev)

def factor (i j : ι) : A :=
  if h : i = j then 1
  else normalize (ev i) (ev j) (Classical.choose (sep i j h))

theorem factor_left (i j : ι) : ev i (factor ev sep i j) = 1 := by
  by_cases h : i = j
  · simp [factor, h]
  · rw [factor, dif_neg h]
    exact normalize_left _ _ _ (Classical.choose_spec (sep i j h))

theorem factor_right {i j : ι} (h : i ≠ j) :
    ev j (factor ev sep i j) = 0 := by
  simp only [factor, dif_neg h, normalize_right]

variable [t : Fintype ι]
include d t sep

def lagrange (i : ι) : A :=
  ∏ j : ι, factor ev sep i j

theorem lagrange_apply (i k : ι) :
    ev k (lagrange ev sep i) = if i = k then 1 else 0 := by
  rw [lagrange, map_prod]
  by_cases h : i = k
  · subst k
    simp [factor_left]
  · rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (factor_right ev sep h)

theorem lagrange_idem_mod (i : ι) :
    lagrange ev sep i * lagrange ev sep i - lagrange ev sep i ∈
      (⨅ k, RingHom.ker (ev k)) := by
  apply Ideal.mem_iInf.mpr
  intro k
  change ev k (lagrange ev sep i * lagrange ev sep i - lagrange ev sep i) = 0
  by_cases h : i = k <;> simp [lagrange_apply, h]

def interpolate (v : ι → K) : A :=
  ∑ i : ι, algebraMap K A (v i) * lagrange ev sep i

theorem interpolate_apply (v : ι → K) (k : ι) :
    ev k (interpolate ev sep v) = v k := by
  rw [interpolate, map_sum]
  calc
    _ = ev k (algebraMap K A (v k) * lagrange ev sep k) := by
      apply Finset.sum_eq_single k
      · intro i _ hik
        simp [lagrange_apply, hik]
      · simp
    _ = v k := by simp [lagrange_apply, AlgHom.commutes]

theorem interpolate_rightInverse :
    Function.RightInverse (interpolate ev sep) (joint ev) := by
  intro v
  exact funext (interpolate_apply ev sep v)

theorem joint_surjective : Function.Surjective (joint ev) :=
  (interpolate_rightInverse ev sep).surjective

def quotientEquiv :
    (A ⧸ (⨅ i, RingHom.ker (ev i))) ≃ₐ[K] (ι → K) := by
  rw [← ker_joint ev]
  exact Ideal.quotientKerAlgEquivOfRightInverse
    (interpolate_rightInverse ev sep)

theorem quotient_finrank :
    Module.finrank K (A ⧸ (⨅ i, RingHom.ker (ev i))) = Fintype.card ι := by
  calc
    _ = Module.finrank K (ι → K) :=
      (quotientEquiv ev sep).toLinearEquiv.finrank_eq
    _ = Fintype.card ι := by simp [Module.finrank_pi]

end Products

def point {X : Type*} (B : Subalgebra K (X → K)) (x : X) : B →ₐ[K] K where
  toFun f := (f : X → K) x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem finite_points {X : Type*} [Fintype ι]
    (B : Subalgebra K (X → K)) (x : ι → X) (hx : Function.Injective x)
    (hs : ∀ i j : ι, x i ≠ x j →
      ∃ f : B, (f : X → K) (x i) ≠ (f : X → K) (x j)) :
    Function.Surjective (fun (f : B) (i : ι) => (f : X → K) (x i)) ∧
      Module.finrank K (B ⧸ (⨅ i, RingHom.ker (point B (x i)))) =
        Fintype.card ι := by
  classical
  let e : ι → B →ₐ[K] K := fun i => point B (x i)
  have he : Separates e := by
    intro i j hij
    exact hs i j (fun h => hij (hx h))
  exact ⟨joint_surjective e he, quotient_finrank e he⟩

end

end FinitePointInterpolation

#print axioms FinitePointInterpolation.joint_surjective
#print axioms FinitePointInterpolation.quotient_finrank
#print axioms FinitePointInterpolation.finite_points
