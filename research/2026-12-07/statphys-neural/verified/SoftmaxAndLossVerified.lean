import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section

open scoped BigOperators
open ContinuousLinearMap

namespace TauCeti

attribute [local instance] Classical.propDecidable

variable {ι : Type*} [Fintype ι]

def softmaxPartition (z : ι → ℝ) : ℝ :=
  ∑ j, Real.exp (z j)

def softmax (z : ι → ℝ) (i : ι) : ℝ :=
  Real.exp (z i) / softmaxPartition z

theorem softmaxPartition_pos [Nonempty ι] (z : ι → ℝ) :
    0 < softmaxPartition z := by
  unfold softmaxPartition
  exact Finset.sum_pos (fun j _ ↦ Real.exp_pos (z j)) Finset.univ_nonempty

theorem softmax_pos (z : ι → ℝ) (i : ι) : 0 < softmax z i := by
  letI : Nonempty ι := ⟨i⟩
  exact div_pos (Real.exp_pos _) (softmaxPartition_pos z)

theorem sum_softmax [Nonempty ι] (z : ι → ℝ) :
    ∑ i, softmax z i = 1 := by
  unfold softmax
  rw [← Finset.sum_div]
  exact div_self (softmaxPartition_pos z).ne'

theorem softmaxPartition_shift (z : ι → ℝ) (c : ℝ) :
    softmaxPartition (fun j ↦ z j + c) =
      softmaxPartition z * Real.exp c := by
  simp only [softmaxPartition, Real.exp_add, Finset.sum_mul]

theorem softmax_shift (z : ι → ℝ) (c : ℝ) :
    softmax (fun j ↦ z j + c) = softmax z := by
  funext i
  letI : Nonempty ι := ⟨i⟩
  change Real.exp (z i + c) / softmaxPartition (fun j ↦ z j + c) =
    Real.exp (z i) / softmaxPartition z
  rw [Real.exp_add, softmaxPartition_shift]
  field_simp [(softmaxPartition_pos z).ne', (Real.exp_pos c).ne'] <;> ring

theorem softmax_zero_apply (i : ι) :
    softmax (0 : ι → ℝ) i = 1 / (Fintype.card ι : ℝ) := by
  simp [softmax, softmaxPartition]

/- Matrix algebra. These identities hold for any vector p, not just softmax. -/

def softmaxJacobian (p : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal p - Matrix.vecMulVec p p

theorem softmaxJacobian_entry (p : ι → ℝ) (i j : ι) :
    softmaxJacobian p i j = p i * ((if i = j then 1 else 0) - p j) := by
  by_cases e : i = j
  · subst j
    simp [softmaxJacobian, Matrix.diagonal, Matrix.vecMulVec] <;> ring
  · simp [softmaxJacobian, Matrix.diagonal, Matrix.vecMulVec, e, Ne.symm e] <;> ring

theorem softmaxJacobian_action (p v : ι → ℝ) (i : ι) :
    LinearMap.toContinuousLinearMap (Matrix.toLin' (softmaxJacobian p)) v i =
      p i * v i - p i * (∑ j, p j * v j) := by
  have ht (j : ι) :
      softmaxJacobian p i j * v j =
        (if j = i then p i * v i else 0) - p i * (p j * v j) := by
    by_cases e : j = i
    · subst j
      simp [softmaxJacobian_entry] <;> ring
    · simp [softmaxJacobian_entry, e, Ne.symm e] <;> ring
  calc
    _ = ∑ j, softmaxJacobian p i j * v j := by
      change ((Matrix.toLin' (softmaxJacobian p)) v) i = _
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    _ = _ := by
      simp only [ht, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp

/- Calculus on the ordinary finite Pi space `ι → ℝ`. -/

private def smProj (i : ι) : (ι → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

private theorem smProj_apply (i : ι) (v : ι → ℝ) :
    smProj i v = v i := rfl

private theorem smDexp (z : ι → ℝ) (i : ι) :
    HasFDerivAt (fun y : ι → ℝ ↦ Real.exp (y i))
      (Real.exp (z i) • smProj i) z :=
  (smProj i).hasFDerivAt.exp

private def smDZ (z : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ j, Real.exp (z j) • smProj j

private theorem smDZ_spec (z : ι → ℝ) :
    HasFDerivAt (softmaxPartition (ι := ι)) (smDZ z) z := by
  unfold softmaxPartition smDZ
  exact HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ smDexp z j)

private theorem smDrow (z : ι → ℝ) (i : ι) :
    HasFDerivAt (fun y : ι → ℝ ↦ softmax y i)
      ((smProj i).comp
        (LinearMap.toContinuousLinearMap
          (Matrix.toLin' (softmaxJacobian (softmax z))))) z := by
  letI : Nonempty ι := ⟨i⟩
  have hZ : softmaxPartition z ≠ 0 := (softmaxPartition_pos z).ne'
  -- Differentiate the numerator times the inverse partition.
  have h := (smDexp z i).mul
    ((hasDerivAt_inv hZ).comp_hasFDerivAt z (smDZ_spec z))
  change HasFDerivAt
    (fun y : ι → ℝ ↦ Real.exp (y i) / softmaxPartition y) _ z
  simp only [div_eq_mul_inv]
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply, smProj_apply, softmaxJacobian_action,
    add_apply, smul_apply, smul_eq_mul, smDZ, sum_apply, Function.comp_apply]
  -- In the weighted sum, pull the common denominator out before clearing it.
  simp only [softmax, div_mul_eq_mul_div, ← Finset.sum_div]
  field_simp [hZ] <;> ring

theorem hasFDerivAt_softmax (z : ι → ℝ) :
    HasFDerivAt (softmax (ι := ι))
      (LinearMap.toContinuousLinearMap
        (Matrix.toLin' (softmaxJacobian (softmax z)))) z := by
  first
  | exact hasFDerivAt_pi'.2 (smDrow z)
  | exact hasFDerivAt_pi.2 (smDrow z)

theorem fderiv_softmax_apply (z v : ι → ℝ) (i : ι) :
    fderiv ℝ (softmax (ι := ι)) z v i =
      softmax z i * (v i - ∑ j, softmax z j * v j) := by
  rw [(hasFDerivAt_softmax z).fderiv, softmaxJacobian_action, mul_sub]

/-- Evaluate the actual Fréchet derivative in the j-th unit direction. -/
theorem fderiv_softmax_entry (z : ι → ℝ) (i j : ι) :
    fderiv ℝ (softmax (ι := ι)) z
        (fun k ↦ if k = j then 1 else 0) i =
      softmax z i * ((if i = j then 1 else 0) - softmax z j) := by
  simp [fderiv_softmax_apply, mul_ite]

/- Empty and singleton index spaces. -/

theorem softmaxPartition_of_isEmpty [IsEmpty ι] (z : ι → ℝ) :
    softmaxPartition z = 0 := by
  simp [softmaxPartition]

theorem softmax_of_isEmpty [IsEmpty ι] (z : ι → ℝ) :
    softmax z = 0 := by
  funext i
  exact isEmptyElim i

theorem sum_softmax_of_isEmpty [IsEmpty ι] (z : ι → ℝ) :
    ∑ i, softmax z i = 0 := by
  simp

theorem softmax_eq_one_of_subsingleton [Subsingleton ι] (z : ι → ℝ) (i : ι) :
    softmax z i = 1 := by
  letI : Nonempty ι := ⟨i⟩
  have hu : (Finset.univ : Finset ι) = {i} := by
    ext j
    simp [Subsingleton.elim j i]
  simpa only [hu, Finset.sum_singleton] using sum_softmax z

theorem softmaxJacobian_zero_of_subsingleton [Subsingleton ι] (z : ι → ℝ) :
    softmaxJacobian (softmax z) = 0 := by
  apply Matrix.ext
  intro i j
  change softmaxJacobian (softmax z) i j = 0
  simp [softmaxJacobian_entry, softmax_eq_one_of_subsingleton, Subsingleton.elim i j]

/-- Covers both the empty and the one-coordinate space. -/
theorem hasFDerivAt_softmax_of_subsingleton [Subsingleton ι] (z : ι → ℝ) :
    HasFDerivAt (softmax (ι := ι)) (0 : (ι → ℝ) →L[ℝ] (ι → ℝ)) z := by
  have he : softmax (ι := ι) = fun _ : ι → ℝ ↦ (1 : ι → ℝ) := by
    funext y i
    exact softmax_eq_one_of_subsingleton y i
  rw [he]
  exact hasFDerivAt_const _ _

/- Roadmap check at zero logits. -/

example (i : Fin 4) : softmax (0 : Fin 4 → ℝ) i = 1 / 4 := by
  norm_num [softmax_zero_apply]

example (i j : Fin 4) :
    softmaxJacobian (softmax (0 : Fin 4 → ℝ)) i j =
      if i = j then (3 / 16 : ℝ) else -(1 / 16 : ℝ) := by
  rw [softmaxJacobian_entry]
  by_cases h : i = j <;> norm_num [h, softmax_zero_apply]

end TauCeti

end

#print axioms TauCeti.hasFDerivAt_softmax
#print axioms TauCeti.hasFDerivAt_softmax_of_subsingleton


open scoped BigOperators

namespace TauCeti.FiniteSoftmax

noncomputable section

variable {ι : Type*} [Fintype ι]

def sqLen (z : ι → ℝ) : ℝ := ∑ i, z i ^ 2

theorem sqLen_nonneg (z : ι → ℝ) : 0 ≤ sqLen z :=
  Finset.sum_nonneg fun i _ => sq_nonneg (z i)

def mean (p z : ι → ℝ) : ℝ := ∑ i, p i * z i

def act (p z : ι → ℝ) (i : ι) : ℝ :=
  p i * (z i - mean p z)

def bil (p w z : ι → ℝ) : ℝ := ∑ i, w i * act p z i

def quad (p z : ι → ℝ) : ℝ := bil p z z

def jac [DecidableEq ι] (p : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => (if i = j then p i else 0) - p i * p j

theorem jac_mulVec [DecidableEq ι] (p z : ι → ℝ) :
    (jac p).mulVec z = act p z := by
  funext i
  change (∑ j, ((if i = j then p i else 0) - p i * p j) * z j) =
    p i * (z i - ∑ j, p j * z j)
  simp [sub_mul, ite_mul, Finset.sum_sub_distrib, mul_sub,
    Finset.mul_sum, mul_assoc]

theorem centered_sum (p z : ι → ℝ) (hs : (∑ i, p i) = 1) (c : ℝ) :
    (∑ i, p i * (z i - c)^2) = quad p z + (mean p z - c)^2 := by
  calc
    _ = ∑ i, (z i * act p z i + (p i * z i) * (mean p z - 2*c)
          + p i * c^2) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold act
      ring
    _ = quad p z + mean p z * (mean p z - 2*c) + (∑ i, p i) * c^2 := by
      simp only [quad, bil, mean, Finset.sum_add_distrib, Finset.sum_mul]
    _ = _ := by rw [hs]; ring

theorem quad_nonneg (p z : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : (∑ i, p i) = 1) : 0 ≤ quad p z := by
  have h : 0 ≤ ∑ i, p i * (z i - mean p z)^2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  rw [centered_sum p z hs] at h
  simpa using h

theorem quad_le_interval (p z : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : (∑ i, p i) = 1) (l u : ℝ)
    (hl : ∀ i, l ≤ z i) (hu : ∀ i, z i ≤ u) :
    quad p z ≤ ((u - l)/2)^2 := by
  let c := (l + u)/2
  have hpt (i : ι) : (z i - c)^2 ≤ ((u-l)/2)^2 := by
    dsimp [c]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hl i)) (sub_nonneg.mpr (hu i))]
  calc
    quad p z ≤ ∑ i, p i * (z i - c)^2 := by
      rw [centered_sum p z hs]
      linarith only [sq_nonneg (mean p z - c)]
    _ ≤ ∑ i, p i * ((u-l)/2)^2 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt i) (hp i)
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]

theorem gap_sq (z : ι → ℝ) (a b : ι) :
    (z b - z a)^2 ≤ 2 * sqLen z := by
  classical
  by_cases hab : a = b
  · subst b
    simpa using (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sqLen_nonneg z))
  have h : (∑ i ∈ ({a,b} : Finset ι), z i ^ 2) ≤ sqLen z :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => sq_nonneg (z i))
  have h' : z a ^ 2 + z b ^ 2 ≤ sqLen z := by simpa [hab] using h
  nlinarith only [h', sq_nonneg (z a + z b)]

theorem no_mass_one_empty [IsEmpty ι] (p : ι → ℝ) : (∑ i, p i) ≠ 1 := by
  simp

theorem quad_bounds (p z : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : (∑ i, p i) = 1) :
    0 ≤ quad p z ∧ quad p z ≤ (1/2 : ℝ) * sqLen z := by
  classical
  refine ⟨quad_nonneg p z hp hs, ?_⟩
  rcases isEmpty_or_nonempty ι with h | h
  · letI : IsEmpty ι := h
    exact (no_mass_one_empty p hs).elim
  · letI : Nonempty ι := h
    obtain ⟨a, _, ha⟩ :=
      Finset.exists_min_image (Finset.univ : Finset ι) z Finset.univ_nonempty
    obtain ⟨b, _, hb⟩ :=
      Finset.exists_max_image (Finset.univ : Finset ι) z Finset.univ_nonempty
    have H := quad_le_interval p z hp hs (z a) (z b)
      (fun i => ha i (Finset.mem_univ i)) (fun i => hb i (Finset.mem_univ i))
    nlinarith only [H, gap_sq z a b]

theorem matrix_bounds [DecidableEq ι] (p z : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : (∑ i, p i) = 1) :
    0 ≤ dotProduct z ((jac p).mulVec z) ∧
      dotProduct z ((jac p).mulVec z) ≤ (1/2 : ℝ) * ∑ i, z i^2 := by
  rw [jac_mulVec]
  exact quad_bounds p z hp hs

/- A bilinear bound for use with scalar projections of curves. -/

theorem bil_center (p w z : ι → ℝ) (hs : (∑ i, p i) = 1) :
    bil p w z = ∑ i, p i * (w i - mean p w) * (z i - mean p z) := by
  have hz : (∑ i, act p z i) = 0 := by
    simp only [act, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hs, one_mul, mean, sub_self]
  calc
    bil p w z = bil p w z - mean p w * (∑ i, act p z i) := by rw [hz]; ring
    _ = _ := by
      rw [bil, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      unfold act
      ring

private theorem separated (a b : ι → ℝ) :
    (∑ i, ∑ j, a i * b j) = (∑ i, a i) * (∑ j, b j) := by
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]

private theorem weightedCS (p a b : ι → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (∑ i, p i * a i * b i)^2 ≤
      (∑ i, p i * a i^2) * (∑ i, p i * b i^2) := by
  let c := fun i => p i * a i * b i
  let u := fun i => p i * a i^2
  let v := fun i => p i * b i^2
  have h (i j : ι) : c i*c j + c i*c j ≤ u i*v j + v i*u j := by
    dsimp [c, u, v]
    nlinarith only [mul_nonneg (mul_nonneg (hp i) (hp j))
      (sq_nonneg (a i * b j - b i * a j))]
  have H : (∑ i, ∑ j, (c i*c j + c i*c j)) ≤
      ∑ i, ∑ j, (u i*v j + v i*u j) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
  simp only [Finset.sum_add_distrib, separated] at H
  change (∑ i, c i)^2 ≤ (∑ i, u i) * (∑ i, v i)
  nlinarith only [H]

theorem bil_sq_le (p w z : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : (∑ i, p i) = 1) :
    (bil p w z)^2 ≤ ((1/2 : ℝ) * sqLen w) * ((1/2 : ℝ) * sqLen z) := by
  let a := fun i => w i - mean p w
  let b := fun i => z i - mean p z
  have ha : (∑ i, p i * a i^2) = quad p w := by
    simpa [a] using centered_sum p w hs (mean p w)
  have hb : (∑ i, p i * b i^2) = quad p z := by
    simpa [b] using centered_sum p z hs (mean p z)
  calc
    (bil p w z)^2 = (∑ i, p i * a i * b i)^2 := by rw [bil_center p w z hs]
    _ ≤ (∑ i, p i * a i^2) * (∑ i, p i * b i^2) := weightedCS p a b hp
    _ = quad p w * quad p z := by rw [ha, hb]
    _ ≤ _ := mul_le_mul (quad_bounds p w hp hs).2 (quad_bounds p z hp hs).2
      (quad_nonneg p z hp hs) (mul_nonneg (by norm_num) (sqLen_nonneg w))

/- The actual normalized exponential and its derivative. -/

def denom (x : ι → ℝ) : ℝ := ∑ i, Real.exp (x i)

def soft (x : ι → ℝ) (i : ι) : ℝ := Real.exp (x i) / denom x

theorem binary_equal_logits :
    let p := soft (fun _ : Fin 2 => 0)
    let z := fun i : Fin 2 => if i = 0 then (1 : ℝ) else -1
    quad p z = 1 ∧ sqLen z = 2 := by
  norm_num [quad, bil, act, mean, sqLen, soft, denom, Fin.sum_univ_two]

variable [Nonempty ι]

theorem denom_pos (x : ι → ℝ) : 0 < denom x :=
  Finset.sum_pos (fun i _ => Real.exp_pos (x i)) Finset.univ_nonempty

theorem soft_nonneg (x : ι → ℝ) (i : ι) : 0 ≤ soft x i :=
  div_nonneg (Real.exp_pos _).le (denom_pos x).le

theorem soft_sum (x : ι → ℝ) : (∑ i, soft x i) = 1 := by
  simp only [soft, ← Finset.sum_div]
  exact div_self (denom_pos x).ne'


end

end TauCeti.FiniteSoftmax

#print axioms TauCeti.FiniteSoftmax.matrix_bounds
#print axioms TauCeti.FiniteSoftmax.bil_sq_le
#print axioms TauCeti.FiniteSoftmax.binary_equal_logits
namespace TauCeti
open scoped BigOperators
theorem actual_softmax_fderiv_quad_bounds {ι : Type*} [Fintype ι]
    (x v : ι → ℝ) :
    0 ≤ dotProduct v (fderiv ℝ (softmax (ι := ι)) x v) ∧
    dotProduct v (fderiv ℝ (softmax (ι := ι)) x v) ≤ (1/2 : ℝ) * ∑ i, v i^2 := by
  classical
  rw [(hasFDerivAt_softmax x).fderiv]
  change 0 ≤ dotProduct v ((softmaxJacobian (softmax x)).mulVec v) ∧
    dotProduct v ((softmaxJacobian (softmax x)).mulVec v) ≤ (1/2 : ℝ) * ∑ i, v i^2
  cases isEmpty_or_nonempty ι with
  | inl h =>
    letI := h
    simp [dotProduct]
  | inr h =>
    letI := h
    have hJ : FiniteSoftmax.jac (softmax x) = softmaxJacobian (softmax x) := by
      ext i j
      simp [FiniteSoftmax.jac, softmaxJacobian, Matrix.diagonal, Matrix.vecMulVec]
    simpa only [hJ] using
      (FiniteSoftmax.matrix_bounds (softmax x) v (fun i => (softmax_pos x i).le)
        (sum_softmax x))
end TauCeti
#print axioms TauCeti.actual_softmax_fderiv_quad_bounds

namespace TauCeti.FiniteSoftmax
noncomputable section
variable {ι : Type*} [Fintype ι] [Nonempty ι]
private theorem sumD {α : Type*} (s : Finset α) (f : α → ℝ → ℝ)
    (d : α → ℝ) (t : ℝ) (hf : ∀ i, HasDerivAt (f i) (d i) t) :
    HasDerivAt (fun r => ∑ i ∈ s, f i r) (∑ i ∈ s, d i) t := by
  classical
  exact HasDerivAt.fun_sum (fun i _ => hf i)

theorem soft_line (x z : ι → ℝ) (t : ℝ) (i : ι) :
    HasDerivAt (fun r : ℝ => soft (fun j => x j + r * z j) i)
      (act (soft (fun j => x j + t * z j)) z i) t := by
  let X := fun (r : ℝ) (j : ι) => x j + r * z j
  have hx (j : ι) : HasDerivAt (fun r : ℝ => x j + r * z j) (z j) t := by
    exact (hasDerivAt_mul_const (x := t) (z j)).const_add (x j)
  have he (j : ι) : HasDerivAt (fun r => Real.exp (X r j))
      (Real.exp (X t j) * z j) t :=
    (Real.hasDerivAt_exp _).comp t (hx j)
  have hZ : HasDerivAt (fun r => denom (X r)) (∑ j, Real.exp (X t j) * z j) t :=
    sumD Finset.univ _ _ t he
  have hm : mean (soft (X t)) z = (∑ j, Real.exp (X t j) * z j) / denom (X t) := by
    unfold mean soft
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    simp only [div_eq_mul_inv]
    ring
  have hn := (denom_pos (X t)).ne'
  change HasDerivAt (fun r => soft (X r) i) (act (soft (X t)) z i) t
  refine ((he i).div hZ hn).congr_deriv ?_
  rw [act, hm, soft]
  field_simp [hn] <;> ring

/- Test the segment against its fixed output displacement w. -/

theorem soft_dist_sq (x y : ι → ℝ) :
    sqLen (soft y - soft x) ≤ (1/4 : ℝ) * sqLen (y-x) := by
  let z := y - x
  let w := soft y - soft x
  let X := fun (t : ℝ) (i : ι) => x i + t * z i
  let F := fun t : ℝ => ∑ i, w i * soft (X t) i
  have hf (t : ℝ) : HasDerivAt F (bil (soft (X t)) w z) t := by
    refine sumD Finset.univ (fun i r => w i * soft (X r) i)
      (fun i => w i * act (soft (X t)) z i) t ?_
    intro i
    exact (soft_line x z t i).const_mul (w i)
  have hD : Differentiable ℝ F := fun t => (hf t).differentiableAt
  obtain ⟨t, _, ht⟩ := exists_deriv_eq_slope F (by norm_num : (0 : ℝ) < 1)
    hD.continuous.continuousOn hD.differentiableOn
  have h0 : X 0 = x := by funext i; simp [X]
  have h1 : X 1 = y := by
    funext i
    change x i + 1 * (y i - x i) = y i
    ring
  have hd : F 1 - F 0 = sqLen w := by
    change (∑ i, w i * soft (X 1) i) - (∑ i, w i * soft (X 0) i) = sqLen w
    rw [h1, h0, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change (soft y i - soft x i) * soft y i - (soft y i - soft x i) * soft x i
      = (soft y i - soft x i)^2
    ring
  have heq : bil (soft (X t)) w z = sqLen w := by
    rw [← (hf t).deriv]
    simpa [hd] using ht
  have H := bil_sq_le (soft (X t)) w z (soft_nonneg _) (soft_sum _)
  rw [heq] at H
  change sqLen w ≤ (1/4 : ℝ) * sqLen z
  by_cases hw : sqLen w = 0
  · rw [hw]
    exact mul_nonneg (by norm_num) (sqLen_nonneg z)
  · have hw' : 0 < sqLen w := lt_of_le_of_ne (sqLen_nonneg w) (Ne.symm hw)
    by_contra! hgt
    nlinarith only [H, mul_pos hw' (sub_pos.mpr hgt)]

theorem soft_euclidean (x y : ι → ℝ) :
    Real.sqrt (sqLen (soft y - soft x)) ≤ (1/2 : ℝ) * Real.sqrt (sqLen (y-x)) := by
  calc
    _ ≤ Real.sqrt (((1/2 : ℝ)^2) * sqLen (y-x)) := by
      apply Real.sqrt_le_sqrt
      linarith only [soft_dist_sq x y]
    _ = _ := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1/2)]

end
end TauCeti.FiniteSoftmax

namespace TauCeti
open scoped BigOperators
theorem actual_softmax_euclidean_lipschitz {ι : Type*} [Fintype ι]
    (x y : ι → ℝ) :
    Real.sqrt (∑ i, (softmax y i - softmax x i)^2) ≤
      (1/2 : ℝ) * Real.sqrt (∑ i, (y i - x i)^2) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h =>
    letI := h
    simp
  | inr h =>
    letI := h
    change Real.sqrt (FiniteSoftmax.sqLen (FiniteSoftmax.soft y - FiniteSoftmax.soft x)) ≤
      (1/2 : ℝ) * Real.sqrt (FiniteSoftmax.sqLen (y-x))
    exact FiniteSoftmax.soft_euclidean x y
end TauCeti
#print axioms TauCeti.actual_softmax_euclidean_lipschitz

open scoped BigOperators

namespace TauCeti.NeuralMath

noncomputable section

def constants (I : Type*) : Submodule ℝ (I → ℝ) :=
  Submodule.span ℝ ({(fun _ : I => (1 : ℝ))} : Set (I → ℝ))

def zeroSum (I : Type*) [Fintype I] : Submodule ℝ (I → ℝ) where
  carrier := {v | (∑ i, v i) = 0}
  zero_mem' := by
    change (∑ _i : I, (0 : ℝ)) = 0
    simp
  add_mem' := by
    intro v w hv hw
    change (∑ i, v i) = 0 at hv
    change (∑ i, w i) = 0 at hw
    change (∑ i, (v i + w i)) = 0
    rw [Finset.sum_add_distrib, hv, hw, zero_add]
  smul_mem' := by
    intro a v hv
    change (∑ i, v i) = 0 at hv
    change (∑ i, a * v i) = 0
    rw [← Finset.mul_sum, hv, mul_zero]

variable {I : Type*}

theorem mem_constants (v : I → ℝ) :
    v ∈ constants I ↔ ∃ a : ℝ, v = fun _ => a := by
  unfold constants
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ha.symm.trans ?_⟩
    funext i
    exact mul_one a
  · rintro ⟨a, rfl⟩
    refine ⟨a, ?_⟩
    funext i
    exact mul_one a

/-- Evaluation on the constant subspace. The index is needed for the
    equivalence, not for the definition of `constants`. -/
def constEquiv (b : I) : constants I ≃ₗ[ℝ] ℝ where
  toFun v := (v : I → ℝ) b
  invFun a :=
    ⟨fun _ => a, (mem_constants (fun _ : I => a)).2 ⟨a, rfl⟩⟩
  left_inv v := by
    apply Subtype.ext
    change (fun _ : I => (v : I → ℝ) b) = (v : I → ℝ)
    obtain ⟨a, ha⟩ := (mem_constants (v : I → ℝ)).1 v.property
    rw [ha]
  right_inv a := rfl
  map_add' v w := rfl
  map_smul' a v := rfl

variable [Fintype I]

def mean (p v : I → ℝ) : ℝ := ∑ i, p i * v i

def variance (p v : I → ℝ) : ℝ :=
  (∑ i, p i * (v i) ^ 2) - (mean p v) ^ 2

theorem mean_const (p : I → ℝ) (hs : (∑ i, p i) = 1) (a : ℝ) :
    mean p (fun _ => a) = a := by
  unfold mean
  rw [← Finset.sum_mul, hs, one_mul]

-- Scalar input: the proof of
-- DataAugmentationResearch.constant_of_mean_second_moment.
private theorem moment_rigidity (p v : I → ℝ) (m : ℝ)
    (hp : ∀ i, 0 < p i) (hs : (∑ i, p i) = 1)
    (hm : (∑ i, p i * v i) = m)
    (h2 : (∑ i, p i * (v i) ^ 2) = m ^ 2) :
    ∀ i, v i = m := by
  classical
  have hterm (i : I) : p i * (v i - m) ^ 2 =
      p i * (v i) ^ 2 - (2 * m) * (p i * v i) + m ^ 2 * p i := by
    ring
  have hzero : (∑ i, p i * (v i - m) ^ 2) = 0 := by
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, h2, hm, hs]
    ring
  intro i
  have hle : p i * (v i - m) ^ 2 ≤ ∑ j, p j * (v j - m) ^ 2 :=
    Finset.single_le_sum (f := fun j => p j * (v j - m) ^ 2)
      (fun j _ => mul_nonneg (hp j).le (sq_nonneg _))
      (Finset.mem_univ i)
  rw [hzero] at hle
  have he : p i * (v i - m) ^ 2 = 0 :=
    le_antisymm hle (mul_nonneg (hp i).le (sq_nonneg _))
  have he' : (v i - m) ^ 2 = 0 :=
    (mul_eq_zero.mp he).resolve_left (ne_of_gt (hp i))
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp he')

theorem weightedVariance_zero_iff_constant (p v : I → ℝ)
    (hp : ∀ i, 0 < p i) (hs : (∑ i, p i) = 1) :
    variance p v = 0 ↔ ∃ a : ℝ, v = fun _ => a := by
  constructor
  · intro h
    have h2 : (∑ i, p i * (v i) ^ 2) = (mean p v) ^ 2 :=
      sub_eq_zero.mp h
    exact ⟨mean p v, funext (moment_rigidity p v (mean p v) hp hs rfl h2)⟩
  · rintro ⟨a, rfl⟩
    change (∑ i, p i * a ^ 2) - (mean p (fun _ => a)) ^ 2 = 0
    rw [mean_const p hs a, ← Finset.sum_mul, hs, one_mul, sub_self]

variable [DecidableEq I]

def covarianceJacobian (p : I → ℝ) : Matrix I I ℝ :=
  Matrix.diagonal p - Matrix.of (fun i j => p i * p j)

theorem jac_apply (p v : I → ℝ) (i : I) :
    (covarianceJacobian p).mulVecLin v i = p i * (v i - mean p v) := by
  change (∑ j, (Matrix.diagonal p i j - p i * p j) * v j) = _
  have hd : (∑ j, Matrix.diagonal p i j * v j) = p i * v i := by
    calc
      _ = Matrix.diagonal p i i * v i := by
        apply Finset.sum_eq_single i
        · intro j _ hj
          simp [Matrix.diagonal, hj, Ne.symm hj]
        · simp
      _ = _ := by simp [Matrix.diagonal]
  simp_rw [sub_mul, mul_assoc]
  rw [Finset.sum_sub_distrib, hd, ← Finset.mul_sum, mul_sub]
  rfl

theorem quad_eq_variance (p v : I → ℝ) :
    (∑ i, v i * (covarianceJacobian p).mulVecLin v i) = variance p v := by
  calc
    _ = ∑ i, (p i * (v i) ^ 2 - (p i * v i) * mean p v) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [jac_apply]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul] <;>
        simp only [variance, mean, pow_two]

theorem jac_kernel (p : I → ℝ) (hp : ∀ i, 0 < p i)
    (hs : (∑ i, p i) = 1) :
    LinearMap.ker (covarianceJacobian p).mulVecLin = constants I := by
  apply le_antisymm
  · intro v hv
    have hk : (covarianceJacobian p).mulVecLin v = 0 := hv
    apply (mem_constants v).2
    apply (weightedVariance_zero_iff_constant p v hp hs).1
    have hq := (quad_eq_variance p v).symm
    rw [hk] at hq
    simpa using hq
  · intro v hv
    obtain ⟨a, ha⟩ := (mem_constants v).1 hv
    subst v
    change (covarianceJacobian p).mulVecLin (fun _ => a) = 0
    funext i
    simp only [jac_apply, mean_const p hs, sub_self, mul_zero, Pi.zero_apply]

theorem jac_range (p : I → ℝ) (hp : ∀ i, 0 < p i)
    (hs : (∑ i, p i) = 1) :
    LinearMap.range (covarianceJacobian p).mulVecLin = zeroSum I := by
  apply SetLike.ext
  intro y
  change (∃ x, (covarianceJacobian p).mulVecLin x = y) ↔ (∑ i, y i) = 0
  constructor
  · rintro ⟨x, rfl⟩
    simp_rw [jac_apply, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
    exact sub_self _
  · intro hy
    have hc (i : I) : p i * (y i / p i) = y i := by
      field_simp [ne_of_gt (hp i)] <;> ring
    have hm : mean p (fun i => y i / p i) = 0 := by
      simpa only [mean, hc] using hy
    refine ⟨fun i => y i / p i, ?_⟩
    funext i
    rw [jac_apply, hm, sub_zero, hc]

theorem jac_rank_of_kernel (p : I → ℝ) (b : I)
    (hk : LinearMap.ker (covarianceJacobian p).mulVecLin = constants I) :
    (covarianceJacobian p).rank = Fintype.card I - 1 := by
  have hc : Module.finrank ℝ (constants I) = 1 := by
    simpa using (constEquiv b).finrank_eq
  have h := LinearMap.finrank_range_add_finrank_ker (covarianceJacobian p).mulVecLin
  rw [hk, hc, Module.finrank_fintype_fun_eq_card] at h
  change Module.finrank ℝ (LinearMap.range (covarianceJacobian p).mulVecLin) =
    Fintype.card I - 1
  omega

abbrev Geometry (p : I → ℝ) : Prop :=
  LinearMap.ker (covarianceJacobian p).mulVecLin = constants I ∧
  LinearMap.range (covarianceJacobian p).mulVecLin = zeroSum I ∧
  (covarianceJacobian p).rank = Fintype.card I - 1

theorem empty_matrix [IsEmpty I] (p : I → ℝ) : covarianceJacobian p = 0 := by
  ext i j
  exact isEmptyElim i

/-- Unconditional, not an application to a fictitious empty probability law. -/
theorem empty_geometry [IsEmpty I] (p : I → ℝ) : Geometry p := by
  refine ⟨?_, ?_, ?_⟩
  · apply SetLike.ext
    intro v
    constructor
    · intro _
      apply (mem_constants v).2
      exact ⟨0, funext fun i => isEmptyElim i⟩
    · intro _
      change (covarianceJacobian p).mulVecLin v = 0
      funext i
      exact isEmptyElim i
  · apply SetLike.ext
    intro v
    change (∃ x, (covarianceJacobian p).mulVecLin x = v) ↔ (∑ i, v i) = 0
    constructor
    · intro _
      simp
    · intro _
      exact ⟨0, funext fun i => isEmptyElim i⟩
  · simp [empty_matrix p]

private theorem geometry_of_pos (p : I → ℝ) (hp : ∀ i, 0 < p i)
    (hn : Nonempty I → (∑ i, p i) = 1) : Geometry p := by
  classical
  by_cases h : Nonempty I
  · have hs := hn h
    obtain ⟨b⟩ := h
    have hk := jac_kernel p hp hs
    exact ⟨hk, jac_range p hp hs, jac_rank_of_kernel p b hk⟩
  · letI : IsEmpty I := ⟨fun i => h ⟨i⟩⟩
    exact empty_geometry p

theorem ker_range_rank_covarianceJacobian (p : I → ℝ) (hp : ∀ i, 0 < p i)
    (hs : (∑ i, p i) = 1) : Geometry p :=
  geometry_of_pos p hp (fun _ => hs)

def softmax (z : I → ℝ) : I → ℝ :=
  fun i => Real.exp (z i) / (∑ j, Real.exp (z j))

private theorem exp_mass_pos (z : I → ℝ) (b : I) :
    0 < ∑ j, Real.exp (z j) :=
  lt_of_lt_of_le (Real.exp_pos (z b))
    (Finset.single_le_sum (f := fun j => Real.exp (z j))
      (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ b))

theorem softmax_pos (z : I → ℝ) (i : I) : 0 < softmax z i :=
  div_pos (Real.exp_pos _) (exp_mass_pos z i)

theorem sum_softmax (z : I → ℝ) (b : I) : (∑ i, softmax z i) = 1 := by
  unfold softmax
  rw [← Finset.sum_div, div_self (ne_of_gt (exp_mass_pos z b))]

theorem ker_range_rank_softmaxJacobian (z : I → ℝ) : Geometry (softmax z) := by
  apply geometry_of_pos (softmax z) (softmax_pos z)
  rintro ⟨b⟩
  exact sum_softmax z b

theorem subsingleton_matrix [Subsingleton I] (p : I → ℝ)
    (hs : (∑ i, p i) = 1) : covarianceJacobian p = 0 := by
  have h1 (i : I) : p i = 1 := by
    have hu : (Finset.univ : Finset I) = {i} := by
      ext j
      simp [Subsingleton.elim j i]
    simpa only [hu, Finset.sum_singleton] using hs
  ext i j
  have hij : j = i := Subsingleton.elim _ _
  subst j
  change Matrix.diagonal p i i - p i * p i = 0
  simp [Matrix.diagonal, h1]

theorem singleton_boundary [Subsingleton I] (p : I → ℝ)
    (hs : (∑ i, p i) = 1) :
    LinearMap.ker (covarianceJacobian p).mulVecLin = ⊤ ∧
    LinearMap.range (covarianceJacobian p).mulVecLin = ⊥ ∧
    (covarianceJacobian p).rank = 0 := by
  have hz := subsingleton_matrix p hs
  have hl : (covarianceJacobian p).mulVecLin = 0 := by
    apply LinearMap.ext
    intro v
    funext i
    rw [hz]
    change (∑ j : I, (0 : ℝ) * v j) = 0
    simp
  rw [hl, hz] <;> simp

def p3 : Fin 3 → ℝ := ![1 / 6, 1 / 3, 1 / 2]

theorem p3_rank : (covarianceJacobian p3).rank = 2 := by
  have hp (i : Fin 3) : 0 < p3 i := by
    fin_cases i <;> norm_num [p3]
  have hs : (∑ i, p3 i) = 1 := by
    norm_num [p3, Fin.sum_univ_succ]
  simpa using (ker_range_rank_covarianceJacobian p3 hp hs).2.2

def bad : Fin 2 → ℝ := ![1, 0]

theorem bad_normalized : (∑ i, bad i) = 1 := by
  norm_num [bad, Fin.sum_univ_succ]

theorem bad_matrix : covarianceJacobian bad = 0 := by
  ext i j
  change Matrix.diagonal bad i j - bad i * bad j = 0
  fin_cases i <;> fin_cases j <;> norm_num [bad, Matrix.diagonal]

theorem bad_rank_fails :
    (covarianceJacobian bad).rank ≠ Fintype.card (Fin 2) - 1 := by
  rw [bad_matrix]
  norm_num

end

end TauCeti.NeuralMath

noncomputable section
open scoped BigOperators

namespace FiniteLogitCE

variable {I : Type*} [Fintype I]

def Z (z : I → ℝ) : ℝ := ∑ i, Real.exp (z i)

def softmax (z : I → ℝ) (i : I) : ℝ := Real.exp (z i) / Z z

def probLoss (q p : I → ℝ) : ℝ := -(∑ i, q i * Real.log (p i))

def entropy (q : I → ℝ) : ℝ := probLoss q q

def crossEntropy (q z : I → ℝ) : ℝ := probLoss q (softmax z)

def KL (q p : I → ℝ) : ℝ := ∑ i, q i * Real.log (q i / p i)

def term (q p : I → ℝ) (i : I) : ℝ :=
  p i * InformationTheory.klFun (q i / p i)

-- Split before using log_div, so the argument never uses a log law at zero.
theorem probLoss_split (q p : I → ℝ) (hp : ∀ i, 0 < p i) :
    probLoss q p = entropy q + KL q p := by
  have h (i : I) :
      q i * Real.log (q i / p i) =
        q i * Real.log (q i) - q i * Real.log (p i) := by
    by_cases hi : q i = 0
    · simp [hi]
    · rw [Real.log_div hi (hp i).ne', mul_sub]
  simp only [probLoss, entropy, KL, h, Finset.sum_sub_distrib] <;> ring

theorem term_expand (q p : I → ℝ) (hp : ∀ i, 0 < p i) (i : I) :
    term q p i = q i * Real.log (q i / p i) + p i - q i := by
  have hc : p i * (q i / p i) = q i := by
    field_simp [(hp i).ne'] <;> ring
  calc
    term q p i =
        (p i * (q i / p i)) * Real.log (q i / p i) + p i -
          p i * (q i / p i) := by
            unfold term InformationTheory.klFun
            ring
    _ = _ := by rw [hc]

theorem KL_sum (q p : I → ℝ) (hp : ∀ i, 0 < p i)
    (hq1 : (∑ i, q i) = 1) (hp1 : (∑ i, p i) = 1) :
    KL q p = ∑ i, term q p i := by
  simp only [KL, term_expand q p hp, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, hq1, hp1] <;> ring

theorem term_nonneg (q p : I → ℝ) (hq : ∀ i, 0 ≤ q i)
    (hp : ∀ i, 0 < p i) (i : I) : 0 ≤ term q p i := by
  unfold term
  apply mul_nonneg (hp i).le
  apply InformationTheory.klFun_nonneg <;> exact div_nonneg (hq i) (hp i).le

theorem term_zero (q p : I → ℝ) (hq : ∀ i, 0 ≤ q i)
    (hp : ∀ i, 0 < p i) (i : I) :
    term q p i = 0 ↔ q i = p i := by
  have hK : InformationTheory.klFun (q i / p i) = 0 ↔ q i / p i = 1 := by
    apply InformationTheory.klFun_eq_zero_iff <;>
      exact div_nonneg (hq i) (hp i).le
  calc
    term q p i = 0 ↔ InformationTheory.klFun (q i / p i) = 0 := by
      simp [term, mul_eq_zero, (hp i).ne']
    _ ↔ q i / p i = 1 := hK
    _ ↔ q i = p i := by rw [div_eq_iff (hp i).ne', one_mul]

theorem KL_nonneg (q p : I → ℝ) (hq : ∀ i, 0 ≤ q i) (hp : ∀ i, 0 < p i)
    (hq1 : (∑ i, q i) = 1) (hp1 : (∑ i, p i) = 1) :
    0 ≤ KL q p := by
  rw [KL_sum q p hp hq1 hp1]
  exact Finset.sum_nonneg (fun i _ => term_nonneg q p hq hp i)

theorem KL_zero (q p : I → ℝ) (hq : ∀ i, 0 ≤ q i) (hp : ∀ i, 0 < p i)
    (hq1 : (∑ i, q i) = 1) (hp1 : (∑ i, p i) = 1) :
    KL q p = 0 ↔ q = p := by
  classical
  rw [KL_sum q p hp hq1 hp1]
  constructor
  · intro hs
    funext i
    have hi : term q p i ≤ ∑ j, term q p j :=
      Finset.single_le_sum (fun j _ => term_nonneg q p hq hp j)
        (Finset.mem_univ i)
    rw [hs] at hi
    exact (term_zero q p hq hp i).1
      (le_antisymm hi (term_nonneg q p hq hp i))
  · intro h
    apply Finset.sum_eq_zero
    intro i _
    exact (term_zero q p hq hp i).2 (congrFun h i)

-- Real-valued indicator and its sum, avoiding Nat-to-real count casts.
def mask (q : I → ℝ) (i : I) : ℝ := if q i = 0 then 1 else 0
def holes (q : I → ℝ) : ℝ := ∑ i, mask q i
def fill (q : I → ℝ) (t : ℝ) (i : I) : ℝ := q i + mask q i * t
def smooth (q : I → ℝ) (t : ℝ) (i : I) : ℝ := Real.log (fill q t i)

theorem holes_nonneg (q : I → ℝ) : 0 ≤ holes q := by
  unfold holes
  apply Finset.sum_nonneg
  intro i _
  by_cases hi : q i = 0 <;> simp [mask, hi]

theorem fill_pos (q : I → ℝ) (t : ℝ) (hq : ∀ i, 0 ≤ q i)
    (ht : 0 < t) (i : I) : 0 < fill q t i := by
  by_cases hi : q i = 0
  · simpa [fill, mask, hi] using ht
  · simpa [fill, mask, hi] using lt_of_le_of_ne (hq i) (Ne.symm hi)

variable [hn : Nonempty I]
include hn

theorem Z_pos (z : I → ℝ) : 0 < Z z := by
  classical
  unfold Z
  exact Finset.sum_pos (fun i _ => Real.exp_pos (z i)) Finset.univ_nonempty

theorem softmax_pos (z : I → ℝ) (i : I) : 0 < softmax z i :=
  div_pos (Real.exp_pos _) (Z_pos z)

theorem sum_softmax (z : I → ℝ) : (∑ i, softmax z i) = 1 := by
  unfold softmax
  rw [← Finset.sum_div]
  exact div_self (Z_pos z).ne'

theorem entropy_le (q z : I → ℝ) (hq : ∀ i, 0 ≤ q i)
    (h1 : (∑ i, q i) = 1) : entropy q ≤ crossEntropy q z := by
  unfold crossEntropy
  rw [probLoss_split q (softmax z) (softmax_pos z)]
  exact le_add_of_nonneg_right
    (KL_nonneg q (softmax z) hq (softmax_pos z) h1 (sum_softmax z))

theorem crossEntropy_eq_entropy_iff (q z : I → ℝ) (hq : ∀ i, 0 ≤ q i)
    (h1 : (∑ i, q i) = 1) :
    crossEntropy q z = entropy q ↔ softmax z = q := by
  unfold crossEntropy
  rw [probLoss_split q (softmax z) (softmax_pos z)]
  have h := KL_zero q (softmax z) hq (softmax_pos z) h1 (sum_softmax z)
  constructor
  · intro he
    exact (h.mp (by linarith only [he])).symm
  · intro he
    rw [h.mpr he.symm, add_zero]

theorem softmax_log_fiber (q z : I → ℝ) (hp : ∀ i, 0 < q i)
    (h1 : (∑ i, q i) = 1) :
    softmax z = q ↔ ∃ c : ℝ, ∀ i, z i = Real.log (q i) + c := by
  constructor
  · intro h
    refine ⟨Real.log (Z z), ?_⟩
    intro i
    have hi : softmax z i = q i := congrFun h i
    rw [← hi, softmax, Real.log_div (Real.exp_pos _).ne' (Z_pos z).ne',
      Real.log_exp] <;> ring
  · rintro ⟨c, hc⟩
    have he (i : I) : Real.exp (z i) = q i * Real.exp c := by
      rw [hc i, Real.exp_add, Real.exp_log (hp i)]
    have hZ : Z z = Real.exp c := by
      simp only [Z, he, ← Finset.sum_mul, h1, one_mul]
    funext i
    change Real.exp (z i) / Z z = q i
    apply (div_eq_iff (Z_pos z).ne').2
    rw [hZ, he i]

theorem ce_logits (q z : I → ℝ) (h1 : (∑ i, q i) = 1) :
    crossEntropy q z = Real.log (Z z) - ∑ i, q i * z i := by
  have h (i : I) : q i * Real.log (softmax z i) =
      q i * z i - q i * Real.log (Z z) := by
    rw [softmax, Real.log_div (Real.exp_pos _).ne' (Z_pos z).ne',
      Real.log_exp, mul_sub]
  simp only [crossEntropy, probLoss, h, Finset.sum_sub_distrib,
    ← Finset.sum_mul, h1, one_mul] <;> ring

theorem smooth_loss (q : I → ℝ) (t : ℝ) (hq : ∀ i, 0 ≤ q i)
    (h1 : (∑ i, q i) = 1) (ht : 0 < t) :
    crossEntropy q (smooth q t) = entropy q + Real.log (1 + holes q * t) := by
  have he (i : I) : Real.exp (smooth q t i) = fill q t i :=
    Real.exp_log (fill_pos q t hq ht i)
  have hz : Z (smooth q t) = 1 + holes q * t := by
    simp only [Z, he, fill, Finset.sum_add_distrib, ← Finset.sum_mul, holes, h1]
  have hw (i : I) : q i * smooth q t i = q i * Real.log (q i) := by
    by_cases hi : q i = 0 <;> simp [smooth, fill, mask, hi]
  rw [ce_logits q (smooth q t) h1, hz]
  simp only [hw, entropy, probLoss] <;> ring

theorem below_of_entropy_lt (q : I → ℝ) (hq : ∀ i, 0 ≤ q i)
    (h1 : (∑ i, q i) = 1) {b : ℝ} (hb : entropy q < b) :
    ∃ z : I → ℝ, crossEntropy q z < b := by
  have hk := holes_nonneg q
  have hd : 0 < holes q + 1 := by linarith
  let t := (b - entropy q) / (holes q + 1)
  have ht : 0 < t := div_pos (sub_pos.mpr hb) hd
  have hm : t * (holes q + 1) = b - entropy q := by
    dsimp only [t]
    field_simp [hd.ne'] <;> ring
  have hs : 0 < 1 + holes q * t := by
    linarith only [mul_nonneg hk ht.le]
  have hl := Real.log_le_sub_one_of_pos hs
  refine ⟨smooth q t, ?_⟩
  rw [smooth_loss q t hq h1 ht]
  nlinarith only [ht, hm, hl]

theorem isGLB_values (q : I → ℝ) (hq : ∀ i, 0 ≤ q i)
    (h1 : (∑ i, q i) = 1) :
    IsGLB (Set.range (crossEntropy q)) (entropy q) := by
  constructor
  · rintro b ⟨z, rfl⟩
    exact entropy_le q z hq h1
  · intro b hb
    by_contra! h
    obtain ⟨z, hz⟩ := below_of_entropy_lt q hq h1 h
    have hl : b ≤ crossEntropy q z := by
      apply hb
      exact ⟨z, rfl⟩
    exact (not_lt_of_ge hl) hz

theorem isMinOn_crossEntropy_iff (q z : I → ℝ) (hq : ∀ i, 0 ≤ q i)
    (h1 : (∑ i, q i) = 1) :
    IsMinOn (crossEntropy q) Set.univ z ↔ softmax z = q := by
  change (∀ w ∈ (Set.univ : Set (I → ℝ)), crossEntropy q z ≤ crossEntropy q w) ↔ _
  constructor
  · intro hm
    have hl : crossEntropy q z ∈ lowerBounds (Set.range (crossEntropy q)) := by
      rintro b ⟨w, rfl⟩
      exact hm w (Set.mem_univ w)
    have hu : crossEntropy q z ≤ entropy q := by
      apply (isGLB_values q hq h1).2
      exact hl
    exact (crossEntropy_eq_entropy_iff q z hq h1).1
      (le_antisymm hu (entropy_le q z hq h1))
  · intro he w _
    calc
      crossEntropy q z = entropy q := (crossEntropy_eq_entropy_iff q z hq h1).2 he
      _ ≤ crossEntropy q w := entropy_le q w hq h1

theorem exists_min_iff (q : I → ℝ) (hq : ∀ i, 0 ≤ q i)
    (h1 : (∑ i, q i) = 1) :
    (∃ z : I → ℝ, IsMinOn (crossEntropy q) Set.univ z) ↔ ∀ i, 0 < q i := by
  constructor
  · rintro ⟨z, hz⟩ i
    have he := (isMinOn_crossEntropy_iff q z hq h1).1 hz
    rw [← he]
    exact softmax_pos z i
  · intro hp
    let z : I → ℝ := fun i => Real.log (q i)
    refine ⟨z, (isMinOn_crossEntropy_iff q z hq h1).2 ?_⟩
    apply (softmax_log_fiber q z hp h1).2
    exact ⟨0, fun i => by simp [z]⟩

theorem isMinOn_iff_log_add (q z : I → ℝ) (hp : ∀ i, 0 < q i)
    (h1 : (∑ i, q i) = 1) :
    IsMinOn (crossEntropy q) Set.univ z ↔
      ∃ c : ℝ, ∀ i, z i = Real.log (q i) + c :=
  (isMinOn_crossEntropy_iff q z (fun i => (hp i).le) h1).trans
    (softmax_log_fiber q z hp h1)

end FiniteLogitCE
end

namespace TauCeti
open scoped BigOperators

theorem actual_softmax_kernel_range_rank {ι : Type*} [Fintype ι]
    (x : ι → ℝ) :
    LinearMap.ker (softmaxJacobian (softmax x)).mulVecLin = NeuralMath.constants ι ∧
    LinearMap.range (softmaxJacobian (softmax x)).mulVecLin = NeuralMath.zeroSum ι ∧
    (softmaxJacobian (softmax x)).rank = Fintype.card ι - 1 := by
  classical
  have hJ : NeuralMath.covarianceJacobian (NeuralMath.softmax x) =
      softmaxJacobian (softmax x) := by
    ext i j
    rfl
  have h := NeuralMath.ker_range_rank_softmaxJacobian x
  unfold NeuralMath.Geometry at h
  rw [hJ] at h
  exact h

theorem actual_crossEntropy_minimizer_exists_iff {ι : Type*} [Fintype ι]
    (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (hs : (∑ i, q i) = 1) :
    (∃ z : ι → ℝ, IsMinOn (fun x : ι → ℝ => -(∑ i, q i * Real.log (softmax x i)))
      Set.univ z) ↔ ∀ i, 0 < q i := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h =>
    letI := h
    have hf : (0 : ℝ) = 1 := by simpa using hs
    norm_num at hf
  | inr h =>
    letI := h
    change (∃ z : ι → ℝ, IsMinOn (FiniteLogitCE.crossEntropy q) Set.univ z) ↔ _
    exact FiniteLogitCE.exists_min_iff q hq hs
end TauCeti
#print axioms TauCeti.actual_softmax_kernel_range_rank
#print axioms TauCeti.actual_crossEntropy_minimizer_exists_iff
