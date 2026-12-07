The matrix in §1.1 is the derivative of the **vector-valued** softmax on `ι → ℝ`. In the supplied `SoftMaximum.lean`, `TauCeti.hasFDerivAt_softMaximum` instead differentiates a **scalar-valued** log-sum-exp on `EuclideanSpace ℝ ι`. Its weights `TauCeti.softWeight` at `β = 1` agree coordinatewise with softmax. `TauCeti.iteratedFDeriv_two_softMaximum_apply_single` gives a consistency check on the matrix entries, but neither that Hessian theorem nor a covariance bound is needed for the proof below.

Write \(a_i=\exp(z_i)\) and \(Z=\sum_j a_j\). For a direction \(v\), the exponential chain rule and finite-sum rule give
\[
Da_i(z)[v]=a_i v_i,\qquad DZ(z)[v]=\sum_j a_j v_j.
\]
To prove the derivative of row \(i\), **the row index itself witnesses nonemptiness**, so \(Z>0\). Differentiating \(a_i Z^{-1}\) gives
\[
Dp_i(z)[v]
=\frac{a_i v_i}{Z}-\frac{a_i}{Z^2}\sum_j a_j v_j
=p_i v_i-p_i\sum_j p_jv_j.
\]
This is row \(i\) of \((\operatorname{diag}p-pp^\top)v\). The finite-product derivative criterion assembles the rows, including when there are no rows. Thus the full derivative theorem needs `[Fintype ι]` but **not** `[Nonempty ι]`. The latter hypothesis really is needed for the normalization theorem: on the empty type the sum is zero.

**Lean source.** This is a standalone Mathlib-only file targeting Lean 4.33.1. I have no compilation log for it and do not claim a verified build.

```lean
import Mathlib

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
    HasFDerivAt (softmax (ι := ι)) 0 z := by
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
```

The separation is at `smDrow`: `softmaxJacobian_action` supplies only an algebraic description of a proposed linear map. The `HasFDerivAt` witness comes from differentiating the exponentials, their sum, and its reciprocal. Only after obtaining that witness does the proof identify it with the proposed matrix.