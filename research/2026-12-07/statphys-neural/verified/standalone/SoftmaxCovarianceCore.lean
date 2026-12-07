import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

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
