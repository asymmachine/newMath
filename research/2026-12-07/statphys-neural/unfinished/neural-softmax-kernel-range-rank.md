The range equality has a constructive reverse inclusion: on the zero-sum subspace, a right inverse of \(J\) is \(y\mapsto (y_i/p_i)_i\). Thus one need not compute the dimension of a hyperplane to identify the range.

Let \(m=\sum_i p_i x_i\), with \(p_i>0\) and \(\sum_i p_i=1\). The two identities used below are
\[
(Jx)_i=p_i(x_i-m),\qquad
\sum_i x_i(Jx)_i=\sum_i p_i x_i^2-m^2.
\]
If \(Jx=0\), the second identity gives zero variance. By `DataAugmentationResearch.constant_of_mean_second_moment` in the supplied `VarianceRigidity.lean`, \(x_i=m\) for every \(i\). Conversely, if \(x_i=c\) for every \(i\), then \(m=c\), and the first identity gives \(Jx=0\). This proves the kernel is \(\mathbb R\mathbf 1\). Summing the first identity gives \(\sum_i(Jx)_i=0\). If \(\sum_i y_i=0\), put \(x_i=y_i/p_i\); its \(p\)-mean is zero, so \(Jx=y\). Finally, for any index \(b\), evaluation at \(b\) is a linear equivalence \(\mathbb R\mathbf 1\simeq\mathbb R\). Rank–nullity therefore gives \(\operatorname{rank}J+1=|\iota|\) on a nonempty index type.

The source references in §1.2 of `SoftmaxCrossEntropyAndAttention-1.2.md` are Gao–Pavel, Proposition 2, for the constant null direction, and Kim–Papamakarios–Mnih, (7) and Appendix C (13), for the covariance/variance calculation. The implementation proves the identities rather than taking those references as hypotheses. Its rank–nullity step uses `LinearMap.finrank_range_add_finrank_ker`.

**Standalone Lean file** (target: Lean 4.33.1 with Mathlib; not compilation-verified here). `Geometry` abbreviates the three equalities, with the last one stated for `Matrix.rank`. The scalar lemma from the supplied file is included privately so no project-local import is needed.

```lean
import Mathlib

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
```

The boundaries distinguish two different reasons for rank zero. On the **empty** type there is no normalized law: the sum of the empty function is \(0\), not \(1\). Nevertheless the softmax function has no coordinates, its matrix is the empty matrix, and the kernel, span of \(\mathbf 1\), range, and zero-sum subspace are all the unique zero-dimensional space. On a **singleton**, normalization forces \(p=(1)\); the kernel is the whole **one-dimensional** space, whereas the range is the zero space.

For an independent arithmetic check on `p3_rank`, the leading \(2\times2\) minor from the displayed rows in §1.2 has determinant \((5/36)(2/9)-(1/18)^2=1/36\); the row sums vanish, so the rank is exactly \(2\). In contrast, for `bad`, \(\operatorname{diag}(1,0)=pp^\top\). Thus \((0,1)\) is a nonconstant kernel vector, \((1,-1)\) is a zero-sum vector outside the range, and the rank is \(0\) rather than \(1\). This is failure of all three conclusions without strict positivity, not just failure of the division argument.