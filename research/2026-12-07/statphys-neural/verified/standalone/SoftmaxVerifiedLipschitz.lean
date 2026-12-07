import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Normed.Module.FiniteDimension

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
