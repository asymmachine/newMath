Below is a complete proof module intended for Lean 4.33.1 with Mathlib and the supplied `SoftmaxJacobian.lean`. **It has not been compiled here; no compilation logs are available.**

The proof follows the supplied roadmap §2.4, using `Real.add_one_le_exp`. The bridge `gaussianMoment_eq_div` uses the supplied `TauCeti.softmax` definition directly. The scalar inequality is slightly stronger than requested: nonnegativity of the energies is unnecessary once one energy is anchored at zero.

```lean
import Mathlib
import SoftmaxJacobian

noncomputable section

open scoped BigOperators

namespace TauCeti

attribute [local instance] Classical.propDecidable

variable {ι : Type*} [Fintype ι]

/-- The scalar Gaussian-weight moment, using the supplied softmax. -/
def gaussianMoment (z : ι → ℝ) : ℝ :=
  ∑ j, softmax (fun k ↦ -z k) j * z j

/-- Explicit bridge to the quotient of the two exponential sums. -/
theorem gaussianMoment_eq_div (z : ι → ℝ) :
    gaussianMoment z =
      (∑ j, z j * Real.exp (-z j)) /
        softmaxPartition (fun j ↦ -z j) := by
  unfold gaussianMoment softmax
  simp only [div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem gaussian_centered_sum (z : ι → ℝ) (c : ℝ) :
    (∑ j, (z j - c) * Real.exp (-z j)) =
      (∑ j, z j * Real.exp (-z j)) -
        c * softmaxPartition (fun j ↦ -z j) := by
  unfold softmaxPartition
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem gaussianMoment_le_iff_centered [Nonempty ι]
    (z : ι → ℝ) (c : ℝ) :
    gaussianMoment z ≤ c ↔
      (∑ j, (z j - c) * Real.exp (-z j)) ≤ 0 := by
  rw [gaussianMoment_eq_div,
    div_le_iff₀ (softmaxPartition_pos (fun j ↦ -z j)),
    gaussian_centered_sum]
  constructor <;> intro h <;> linarith

theorem gaussianMoment_eq_iff_centered [Nonempty ι]
    (z : ι → ℝ) (c : ℝ) :
    gaussianMoment z = c ↔
      (∑ j, (z j - c) * Real.exp (-z j)) = 0 := by
  rw [gaussianMoment_eq_div,
    div_eq_iff (softmaxPartition_pos (fun j ↦ -z j)).ne',
    gaussian_centered_sum]
  constructor <;> intro h <;> linarith

/--
The pointwise estimate from roadmap §2.4.
No sign restriction on either `t` or `c` is needed.
-/
theorem gaussian_centered_term_le (c t : ℝ) :
    (t - c) * Real.exp (-t) ≤ Real.exp (-(c + 1)) := by
  have h := Real.add_one_le_exp (t - c - 1)
  have h' : t - c ≤ Real.exp (t - c - 1) := by
    linarith
  calc
    (t - c) * Real.exp (-t)
        ≤ Real.exp (t - c - 1) * Real.exp (-t) :=
      mul_le_mul_of_nonneg_right h' (Real.exp_pos (-t)).le
    _ = Real.exp (-(c + 1)) := by
      rw [← Real.exp_add]
      congr 1 <;> ring

private theorem gaussian_exp_cancel (c : ℝ) :
    Real.exp (c + 1) * Real.exp (-(c + 1)) = 1 := by
  rw [← Real.exp_add]
  simp

/-- A convenient way to isolate the distinguished summand. -/
private theorem gaussian_sum_correction (i : ι) (a b : ℝ) :
    (∑ j, (a - (if j = i then b else 0))) =
      (Fintype.card ι : ℝ) * a - b := by
  simp [Finset.sum_sub_distrib, nsmul_eq_mul]

private theorem gaussian_one_le_card (i : ι) :
    1 ≤ Fintype.card ι := by
  letI : Nonempty ι := ⟨i⟩
  exact Nat.succ_le_of_lt
    (show 0 < Fintype.card ι from Fintype.card_pos)

/-- The budget hypothesis itself forces `c ≥ 0`. -/
theorem gaussian_parameter_nonneg (i : ι) (c : ℝ)
    (hcard :
      (Fintype.card ι : ℝ) - 1 ≤ c * Real.exp (c + 1)) :
    0 ≤ c := by
  have hn : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast gaussian_one_le_card i
  by_contra hc
  have hc' : c < 0 := lt_of_not_ge hc
  have hm : c * Real.exp (c + 1) < 0 :=
    mul_neg_of_neg_of_pos hc' (Real.exp_pos (c + 1))
  linarith

/--
Sharp anchored scalar inequality.

In particular, this applies to arbitrary nonnegative energies with `z i = 0`.
In fact, the proof works for arbitrary real energies satisfying that anchor.
-/
theorem gaussianMoment_le
    (i : ι) (z : ι → ℝ) (hzi : z i = 0) (c : ℝ)
    (hcard :
      (Fintype.card ι : ℝ) - 1 ≤ c * Real.exp (c + 1)) :
    gaussianMoment z ≤ c := by
  letI : Nonempty ι := ⟨i⟩
  let q : ℝ := Real.exp (-(c + 1))

  have hmass :
      ((Fintype.card ι : ℝ) - 1) * q ≤ c := by
    have hm :=
      mul_le_mul_of_nonneg_right hcard
        (Real.exp_pos (-(c + 1))).le
    simpa only [q, mul_assoc, gaussian_exp_cancel, mul_one] using hm

  have hpoint (j : ι) :
      (z j - c) * Real.exp (-z j) ≤
        q - (if j = i then c + q else 0) := by
    by_cases hji : j = i
    · subst j
      simpa [hzi] using
        (show -c ≤ q - (c + q) by linarith)
    · simpa [hji, q] using gaussian_centered_term_le c (z j)

  have hsum :
      (∑ j, (z j - c) * Real.exp (-z j)) ≤
        (Fintype.card ι : ℝ) * q - (c + q) := by
    calc
      _ ≤ ∑ j, (q - (if j = i then c + q else 0)) :=
        Finset.sum_le_sum (fun j _ ↦ hpoint j)
      _ = _ := gaussian_sum_correction i q (c + q)

  apply (gaussianMoment_le_iff_centered z c).2
  nlinarith only [hsum, hmass]

/-- The proposed extremizing energies: zero at the anchor, `1 + c` elsewhere. -/
def anchoredEnergy (i : ι) (c : ℝ) (j : ι) : ℝ :=
  if j = i then 0 else 1 + c

theorem anchoredEnergy_nonneg
    (i : ι) (c : ℝ) (hc : 0 ≤ c) (j : ι) :
    0 ≤ anchoredEnergy i c j := by
  unfold anchoredEnergy
  split_ifs <;> linarith

/-- Actual scalar attainment, not merely a limiting construction. -/
theorem gaussianMoment_anchoredEnergy
    (i : ι) (c : ℝ)
    (hcard :
      (Fintype.card ι : ℝ) - 1 = c * Real.exp (c + 1)) :
    gaussianMoment (anchoredEnergy i c) = c := by
  letI : Nonempty ι := ⟨i⟩
  let q : ℝ := Real.exp (-(c + 1))

  have hmass :
      ((Fintype.card ι : ℝ) - 1) * q = c := by
    have hm :=
      congrArg (fun x : ℝ ↦ x * Real.exp (-(c + 1))) hcard
    simpa only [q, mul_assoc, gaussian_exp_cancel, mul_one] using hm

  have hpoint (j : ι) :
      (anchoredEnergy i c j - c) *
          Real.exp (-anchoredEnergy i c j) =
        q - (if j = i then c + q else 0) := by
    by_cases hji : j = i
    · subst j
      simp [anchoredEnergy] <;> ring
    · simp [anchoredEnergy, hji, q, add_comm]

  have hsum :
      (∑ j, (anchoredEnergy i c j - c) *
          Real.exp (-anchoredEnergy i c j)) =
        (Fintype.card ι : ℝ) * q - (c + q) := by
    calc
      _ = ∑ j, (q - (if j = i then c + q else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        exact hpoint j
      _ = _ := gaussian_sum_correction i q (c + q)

  apply (gaussianMoment_eq_iff_centered (anchoredEnergy i c) c).2
  nlinarith only [hsum, hmass]

/-- The sharp scalar statement over nonnegative anchored energies. -/
theorem isGreatest_gaussianMoment
    (i : ι) (c : ℝ)
    (hcard :
      (Fintype.card ι : ℝ) - 1 = c * Real.exp (c + 1)) :
    IsGreatest
      {r : ℝ | ∃ z : ι → ℝ,
        z i = 0 ∧ (∀ j, 0 ≤ z j) ∧ gaussianMoment z = r}
      c := by
  have hc := gaussian_parameter_nonneg i c hcard.le
  refine ⟨?_, ?_⟩
  · exact ⟨anchoredEnergy i c, by simp [anchoredEnergy],
      anchoredEnergy_nonneg i c hc,
      gaussianMoment_anchoredEnergy i c hcard⟩
  · rintro r ⟨z, hzi, _hz, hr⟩
    rw [← hr]
    exact gaussianMoment_le i z hzi c hcard.le

/-! ### Singleton and zero-parameter boundaries -/

theorem gaussianMoment_eq_zero_of_subsingleton [Subsingleton ι]
    (i : ι) (z : ι → ℝ) (hzi : z i = 0) :
    gaussianMoment z = 0 := by
  unfold gaussianMoment
  apply Finset.sum_eq_zero
  intro j _
  have hzj : z j = 0 := by
    rw [Subsingleton.elim j i]
    exact hzi
  simp only [hzj, mul_zero]

/-- With an anchor, the `c = 0` budget holds exactly when `N = 1`. -/
theorem gaussian_budget_zero_iff (i : ι) :
    ((Fintype.card ι : ℝ) - 1 ≤
      (0 : ℝ) * Real.exp ((0 : ℝ) + 1)) ↔
      Fintype.card ι = 1 := by
  constructor
  · intro h
    have hR : (Fintype.card ι : ℝ) ≤ 1 := by
      nlinarith only [h]
    have hN : Fintype.card ι ≤ 1 := by
      exact_mod_cast hR
    exact Nat.le_antisymm hN (gaussian_one_le_card i)
  · intro h
    simp [h]

/-- In the sharp equality condition, `N = 1` forces `c = 0`. -/
theorem gaussian_parameter_zero_of_card_one
    (c : ℝ) (hN : Fintype.card ι = 1)
    (hcard :
      (Fintype.card ι : ℝ) - 1 = c * Real.exp (c + 1)) :
    c = 0 := by
  have hm : c * Real.exp (c + 1) = 0 := by
    simpa [hN] using hcard.symm
  exact (mul_eq_zero.mp hm).resolve_right (Real.exp_pos _).ne'

/-! ### Why an anchor is necessary -/

theorem gaussianMoment_const [Nonempty ι] (t : ℝ) :
    gaussianMoment (fun _ : ι ↦ t) = t := by
  change (∑ j, softmax (fun _ : ι ↦ -t) j * t) = t
  rw [← Finset.sum_mul, sum_softmax, one_mul]

/--
Without the anchor, even the nonnegative singleton energy `1`
violates the `c = 0`, `N = 1` conclusion.
-/
example :
    ((Fintype.card (Fin 1) : ℝ) - 1 ≤
      (0 : ℝ) * Real.exp ((0 : ℝ) + 1)) ∧
    ¬ gaussianMoment (fun _ : Fin 1 ↦ (1 : ℝ)) ≤ 0 := by
  constructor
  · norm_num
  · rw [gaussianMoment_const]
    norm_num

/-! ### Squared-distance instantiation -/

/-- The squared-distance expression in roadmap §2.4. -/
def sqGaussianMoment {E : Type*} [NormedAddCommGroup E]
    (y : ι → E) (i : ι) : ℝ :=
  gaussianMoment (fun j ↦ ‖y j - y i‖ ^ 2)

/--
The upper bound needs only a normed additive group;
in particular it applies to every Euclidean ambient dimension.
-/
theorem sum_softmax_mul_sq_le
    {E : Type*} [NormedAddCommGroup E]
    (y : ι → E) (i : ι) (c : ℝ)
    (hcard :
      (Fintype.card ι : ℝ) - 1 ≤ c * Real.exp (c + 1)) :
    sqGaussianMoment y i ≤ c := by
  exact gaussianMoment_le i
    (fun j ↦ ‖y j - y i‖ ^ 2) (by simp) c hcard

/--
Realize the extremizing energies in any nontrivial real normed space.
The construction puts the anchor at zero and every other point at
one common vector of norm `sqrt (1 + c)`.
-/
theorem exists_points_with_anchoredEnergy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E]
    (i : ι) (c : ℝ) (hc : 0 ≤ c) :
    ∃ y : ι → E,
      ∀ j, ‖y j - y i‖ ^ 2 = anchoredEnergy i c j := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvn : ‖v‖ ≠ 0 := by
    intro h
    exact hv (norm_eq_zero.mp h)

  let r : ℝ := Real.sqrt (1 + c)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 1 + c := by
    dsimp [r]
    exact Real.sq_sqrt (by linarith)

  let w : E := (r / ‖v‖) • v
  have hw : ‖w‖ = r := by
    dsimp [w]
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hr (norm_nonneg v))]
    field_simp [hvn] <;> ring

  refine ⟨fun j ↦ if j = i then 0 else w, ?_⟩
  intro j
  by_cases hji : j = i
  · subst j
    simp [anchoredEnergy]
  · simp [anchoredEnergy, hji, hw, hr2]

/--
Positive-dimensional Euclidean sharpness:
the value `c` belongs to the range and bounds the entire range.
-/
theorem isGreatest_sum_softmax_mul_sq
    {m : ℕ} (hm : 0 < m) (i : ι) (c : ℝ)
    (hcard :
      (Fintype.card ι : ℝ) - 1 = c * Real.exp (c + 1)) :
    IsGreatest
      (Set.range
        (fun y : ι → EuclideanSpace ℝ (Fin m) ↦
          sqGaussianMoment y i))
      c := by
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hc := gaussian_parameter_nonneg i c hcard.le
  obtain ⟨y, hy⟩ :=
    exists_points_with_anchoredEnergy
      (E := EuclideanSpace ℝ (Fin m)) i c hc

  refine ⟨?_, ?_⟩
  · refine ⟨y, ?_⟩
    change gaussianMoment (fun j ↦ ‖y j - y i‖ ^ 2) = c
    have hz :
        (fun j ↦ ‖y j - y i‖ ^ 2) = anchoredEnergy i c :=
      funext hy
    rw [hz]
    exact gaussianMoment_anchoredEnergy i c hcard
  · rintro r ⟨y', rfl⟩
    exact sum_softmax_mul_sq_le y' i c hcard.le

/-! ### Zero-dimensional ambient space -/

theorem sum_softmax_mul_sq_dim_zero
    (y : ι → EuclideanSpace ℝ (Fin 0)) (i : ι) :
    sqGaussianMoment y i = 0 := by
  unfold sqGaussianMoment gaussianMoment
  apply Finset.sum_eq_zero
  intro j _
  have he : y j = y i := Subsingleton.elim _ _
  simp [he]

theorem isGreatest_sum_softmax_mul_sq_dim_zero (i : ι) :
    IsGreatest
      (Set.range
        (fun y : ι → EuclideanSpace ℝ (Fin 0) ↦
          sqGaussianMoment y i))
      0 := by
  refine ⟨⟨fun _ ↦ 0, ?_⟩, ?_⟩
  · exact sum_softmax_mul_sq_dim_zero _ i
  · rintro r ⟨y, rfl⟩
    exact le_of_eq (sum_softmax_mul_sq_dim_zero y i)

/-- For `N ≥ 2`, the equality-condition parameter is strictly positive. -/
theorem gaussian_parameter_pos_of_two_le_card
    (c : ℝ) (hN : 2 ≤ Fintype.card ι)
    (hcard :
      (Fintype.card ι : ℝ) - 1 = c * Real.exp (c + 1)) :
    0 < c := by
  have hNR : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast hN
  by_contra hc
  have hm : c * Real.exp (c + 1) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (le_of_not_gt hc) (Real.exp_pos _).le
  linarith

theorem sum_softmax_mul_sq_dim_zero_lt
    (y : ι → EuclideanSpace ℝ (Fin 0)) (i : ι) (c : ℝ)
    (hN : 2 ≤ Fintype.card ι)
    (hcard :
      (Fintype.card ι : ℝ) - 1 = c * Real.exp (c + 1)) :
    sqGaussianMoment y i < c := by
  rw [sum_softmax_mul_sq_dim_zero]
  exact gaussian_parameter_pos_of_two_le_card c hN hcard

end TauCeti

end
```

Two boundary clarifications:

- For **\(N=1\)**, the anchored moment is zero. The inequality hypothesis allows every \(c\ge0\); it is the **sharp equality condition** that forces \(c=0\).
- For **ambient dimension zero**, the actual greatest value is always zero. When \(N\ge2\), the equality-condition parameter \(c\) is positive, so it is not attained there.

No entropy bound, Lambert-function constant, or novelty assertion is used.