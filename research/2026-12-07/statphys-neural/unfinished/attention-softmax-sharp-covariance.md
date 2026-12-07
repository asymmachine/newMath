Let \(I\) be finite, \(p_i\ge 0\), and \(\sum_i p_i=1\). The useful matrix action, which does not require forming a dense matrix, is
\[
 (J_p z)_i=p_i(z_i-m),\qquad m=\sum_j p_jz_j.
\]
Its matrix entries are \(\delta_{ij}p_i-p_ip_j\). Write \(Q_p(z)=z^\top J_p z\). The key identity, valid for **every** \(c\in\mathbb R\), is
\[
 \sum_i p_i(z_i-c)^2=Q_p(z)+(m-c)^2. \tag{1}
\]
Indeed, both sides expand to \(\sum_i p_i z_i^2-2cm+c^2\). Taking \(c=m\) proves positivity. For the upper bound take \(a=\min_i z_i,\ b=\max_i z_i,\ c=(a+b)/2\); the unit-mass hypothesis guarantees that \(I\) is nonempty. Then
\[
 Q_p(z)\le (b-a)^2/4\le \tfrac12\sum_i z_i^2.
\]
For the last step, if \(a=b\) the numerator is zero; otherwise the two extrema have **distinct** indices, so \((b-a)^2\le 2(a^2+b^2)\le 2\sum_i z_i^2\). In particular there is no division by a probability.

For the actual softmax \(S_i(x)=e^{x_i}/Z(x)\), \(Z(x)=\sum_j e^{x_j}\), differentiation along \(x+tz\) gives \(Z'=\sum_j e^{x_j+tz_j}z_j\). The quotient rule therefore gives
\[
 DS(x)[z]_i=S_i(x)\left(z_i-\sum_j S_j(x)z_j\right),\qquad
 \partial_j S_i(x)=\delta_{ij}S_i(x)-S_i(x)S_j(x).
\]
Since \(J\) is symmetric, the quadratic bounds place its eigenvalues in \([0,1/2]\). Integrating the derivative along a segment gives \(\|S(y)-S(x)\|_2\le \frac12\|y-x\|_2\). The code below uses a scalar mean-value proof instead, so it needs neither a spectral theorem nor a vector-valued mean-value equality.

**Standalone Lean source** targeting Lean 4.33.1 with matching Mathlib. No compilation log was supplied; I do not claim a checked build. `matrix_bounds` is the matrix theorem, `fderiv_soft_row` identifies the actual Fréchet derivative of each output coordinate on every input vector, and `soft_euclidean` uses the Euclidean length explicitly. In particular it does **not** interpret the default Lean norm on `ι → ℝ` as the Euclidean norm.

```lean
import Mathlib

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

private theorem sumD {α : Type*} (s : Finset α) (f : α → ℝ → ℝ)
    (d : α → ℝ) (t : ℝ) (hf : ∀ i, HasDerivAt (f i) (d i) t) :
    HasDerivAt (fun r => ∑ i ∈ s, f i r) (∑ i ∈ s, d i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (0 : ℝ)
  | @insert i s hi ih =>
    simpa [Finset.sum_insert hi] using (hf i).add ih

theorem soft_line (x z : ι → ℝ) (t : ℝ) (i : ι) :
    HasDerivAt (fun r : ℝ => soft (fun j => x j + r * z j) i)
      (act (soft (fun j => x j + t * z j)) z i) t := by
  let X := fun (r : ℝ) (j : ι) => x j + r * z j
  have hx (j : ι) : HasDerivAt (fun r : ℝ => x j + r * z j) (z j) t := by
    simpa using (hasDerivAt_const t (x j)).add
      ((hasDerivAt_id t).mul (hasDerivAt_const t (z j)))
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
  convert (he i).div hZ hn using 1
  rw [act, hm, soft]
  field_simp [hn] <;> ring

theorem fderiv_soft_row (x z : ι → ℝ) (i : ι) :
    (fderiv ℝ (fun u : ι → ℝ => soft u i) x) z = act (soft x) z i := by
  let f := fun u : ι → ℝ => soft u i
  let L := fun t : ℝ => x + t • z
  have hl : HasDerivAt L z 0 := by
    simpa [L] using (hasDerivAt_const (0 : ℝ) x).add
      ((hasDerivAt_id (0 : ℝ)).smul_const z)
  have hf : DifferentiableAt ℝ f (L 0) := by
    change DifferentiableAt ℝ (fun u : ι → ℝ => Real.exp (u i) / denom u) (L 0)
    refine DifferentiableAt.div ?_ ?_ (denom_pos (L 0)).ne'
    · fun_prop
    · unfold denom
      fun_prop
  have h₁ : HasDerivAt (fun t => f (L t)) ((fderiv ℝ f (L 0)) z) 0 :=
    hf.hasFDerivAt.comp_hasDerivAt 0 hl
  have h₂ : HasDerivAt (fun t => f (L t)) (act (soft (L 0)) z i) 0 :=
    soft_line x z 0 i
  simpa [L, f] using h₁.deriv.symm.trans h₂.deriv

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
    simpa only [zero_mul, zero_add] using
      (hasDerivAt_const t (w i)).mul (soft_line x z t i)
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
```

**Sharpness and boundaries.** For binary equal logits, \(p=(1/2,1/2)\) and \(z=(1,-1)\) give \(J_p z=z/2\), \(Q_p(z)=1\), and \(\|z\|_2^2=2\). This proves sharpness for the nonlinear map as well: any global Lipschitz constant must bound the limit of \(\|S(tz)-S(0)\|_2/(|t|\|z\|_2)\), which is \(1/2\). More precisely, for nonzero \(z\), equality in the quadratic upper bound forces opposite nonzero extrema and zero entries at all other indices, by equality in the squared-gap estimate. Equality in (1) and the midpoint bound then forces all mass onto those extrema, with equal weights. Thus in dimension \(>2\) strictly positive softmax probabilities do not attain the extremal quadratic ratio at finite logits, though sending all logits except two equal ones to \(-\infty\) approaches it. On a singleton \(J=0\); on the empty type the unit-mass hypothesis is false, not a license to differentiate a quotient with positive denominator.

**Source scope.** In the supplied PR 54047 diff the relevant existing results are `Finset.log_sum_exp_sub_log_sum_exp_mem_Icc`, `TauCeti.lipschitzWith_sigmoid`, and `TauCeti.abs_sum_exp_div_sub_sum_exp_div_le`. The last controls a *scalar event probability* by one quarter of the width of the log-weight changes; it is not assumed here as a Jacobian or Euclidean operator bound. The result above concerns the map **from logits to probabilities**. It does not bound the preceding dot-product logit map or the full attention layer; the supplied [Kim–Papamakarios–Mnih abstract](https://proceedings.mlr.press/v139/kim21i.html) specifically distinguishes the unbounded-domain failure for standard dot-product attention.