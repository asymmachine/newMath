The finite estimate does **not** require completeness or a uniform contraction margin. In fact, the sufficient criterion below only needs nonnegative gains; the upper bound \(K_n\le1\) can be omitted.

**Verification status:** I cannot execute Lean in this interface, so I am not claiming a compiler-checked Lean 4.33.1 build. The finite/counterexample source and the analytic-criterion source are separated below. Both have complete proof bodies, without placeholders.

### `Mathmatica/RGUniversalityNonuniformFinite.lean`

```lean
import Mathmatica.RGUniversality
import Mathlib

open Filter Finset
open scoped Topology BigOperators

namespace Mathmatica.RGUniversality.Nonuniform

/-! ## Nonautonomous trajectories and exact finite tracking -/

/-- Apply `R 0`, then `R 1`, and so on. -/
def orbit {S : Type*} (R : ℕ → S → S) (a : S) : ℕ → S
  | 0 => a
  | n + 1 => R n (orbit R a n)

@[simp]
theorem orbit_zero {S : Type*} (R : ℕ → S → S) (a : S) :
    orbit R a 0 = a :=
  rfl

@[simp]
theorem orbit_succ {S : Type*} (R : ℕ → S → S) (a : S) (n : ℕ) :
    orbit R a (n + 1) = R n (orbit R a n) :=
  rfl

/-- Exact finite-horizon coefficient for a nonuniform multiplicative recurrence.
No upper bound on the nonnegative gains is required. -/
theorem scalar_product_bound {K e : ℕ → ℝ}
    (hK : ∀ n, 0 ≤ K n)
    (hstep : ∀ n, e (n + 1) ≤ K n * e n) (n : ℕ) :
    e n ≤ (∏ k ∈ range n, K k) * e 0 := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      calc
        e (n + 1) ≤ K n * e n := hstep n
        _ ≤ K n * ((∏ k ∈ range n, K k) * e 0) :=
          mul_le_mul_of_nonneg_left ih (hK n)
        _ = (∏ k ∈ range (n + 1), K k) * e 0 := by
          rw [prod_range_succ]
          ring

/-- Tracking a supplied common fixed point under time-dependent Lipschitz maps.
This applies, in particular, when every `K n ≤ 1`. -/
theorem tracking {S : Type*} [PseudoMetricSpace S]
    (R : ℕ → S → S) (K : ℕ → ℝ≥0)
    (hLip : ∀ n, LipschitzWith (K n) (R n))
    (g : S) (hfix : ∀ n, R n g = g)
    (x : ℕ → S) (hstep : ∀ n, x (n + 1) = R n (x n))
    (n : ℕ) :
    dist (x n) g ≤
      (∏ k ∈ range n, (K k : ℝ)) * dist (x 0) g := by
  refine scalar_product_bound
    (K := fun k => (K k : ℝ))
    (e := fun k => dist (x k) g)
    (fun k => (K k).coe_nonneg) ?_ n
  intro k
  calc
    dist (x (k + 1)) g =
        dist (R k (x k)) (R k g) := by
          rw [hstep k, hfix k]
    _ ≤ (K k : ℝ) * dist (x k) g :=
      (hLip k).dist_le_mul _ _

theorem orbit_tracking {S : Type*} [PseudoMetricSpace S]
    (R : ℕ → S → S) (K : ℕ → ℝ≥0)
    (hLip : ∀ n, LipschitzWith (K n) (R n))
    (g : S) (hfix : ∀ n, R n g = g)
    (a : S) (n : ℕ) :
    dist (orbit R a n) g ≤
      (∏ k ∈ range n, (K k : ℝ)) * dist a g := by
  simpa only [orbit_zero] using
    tracking R K hLip g hfix (orbit R a) (fun _ => rfl) n

/-- Scalar multiplication attains the product coefficient exactly.
Thus the finite tracking coefficient cannot generally be improved. -/
theorem scalar_orbit_eq_product (K : ℕ → ℝ) (a : ℝ) (n : ℕ) :
    orbit (fun k z => K k * z) a n =
      (∏ k ∈ range n, K k) * a := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [orbit_succ, ih, prod_range_succ]
      ring

/-! ## Explicit marginal boundary counterexample -/

/-- Strictly contracting at each individual time, but with no accumulated
contraction sufficient to erase the initial condition. -/
noncomputable def boundaryGain (n : ℕ) : ℝ :=
  1 - 1 / ((n : ℝ) + 2) ^ 2

theorem boundaryGain_pos (n : ℕ) :
    0 < boundaryGain n := by
  have hd : (n : ℝ) + 2 ≠ 0 := by positivity
  have hnum : 0 < ((n : ℝ) + 2) ^ 2 - 1 := by
    nlinarith [Nat.cast_nonneg n, sq_nonneg (n : ℝ)]
  calc
    0 < (((n : ℝ) + 2) ^ 2 - 1) /
        ((n : ℝ) + 2) ^ 2 :=
      div_pos hnum (by positivity)
    _ = boundaryGain n := by
      unfold boundaryGain
      field_simp [hd] <;> ring

theorem boundaryGain_lt_one (n : ℕ) :
    boundaryGain n < 1 := by
  have hp : 0 < 1 / ((n : ℝ) + 2) ^ 2 := by positivity
  unfold boundaryGain
  linarith

noncomputable def boundaryNNGain (n : ℕ) : ℝ≥0 :=
  ⟨boundaryGain n, (boundaryGain_pos n).le⟩

noncomputable def boundaryMap (n : ℕ) (z : ℝ) : ℝ :=
  boundaryGain n * z

@[simp]
theorem boundaryMap_zero (n : ℕ) :
    boundaryMap n 0 = 0 := by
  simp [boundaryMap]

/-- The displayed gain is the exact distance multiplier. -/
theorem boundaryMap_dist (n : ℕ) (x y : ℝ) :
    dist (boundaryMap n x) (boundaryMap n y) =
      boundaryGain n * dist x y := by
  simp only [boundaryMap, Real.dist_eq]
  rw [← mul_sub, abs_mul, abs_of_pos (boundaryGain_pos n)]

/-- Every individual map is a genuine Mathlib contraction. -/
theorem boundaryMap_contracting (n : ℕ) :
    ContractingWith (boundaryNNGain n) (boundaryMap n) := by
  refine ⟨?_, ?_⟩
  · exact NNReal.coe_lt_one.mp (boundaryGain_lt_one n)
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (boundaryMap n x) (boundaryMap n y) ≤
      boundaryGain n * dist x y
    exact (boundaryMap_dist n x y).le

/-- The exact telescoping product, with indices `0, ..., n - 1`. -/
theorem boundary_product (n : ℕ) :
    (∏ k ∈ range n, boundaryGain k) =
      ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1)) := by
  induction n with
  | zero =>
      norm_num
  | succ n ih =>
      rw [prod_range_succ, ih]
      simp only [boundaryGain, Nat.cast_succ]
      have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
      have h3 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp [h1, h2, h3] <;> ring

noncomputable def boundaryOrbit : ℕ → ℝ :=
  orbit boundaryMap 1

@[simp]
theorem boundaryOrbit_zero :
    boundaryOrbit 0 = 1 :=
  rfl

theorem boundaryOrbit_step (n : ℕ) :
    boundaryOrbit (n + 1) = boundaryMap n (boundaryOrbit n) :=
  rfl

theorem boundaryOrbit_eq_product (n : ℕ) :
    boundaryOrbit n = ∏ k ∈ range n, boundaryGain k := by
  simpa only [boundaryOrbit, boundaryMap, mul_one] using
    scalar_orbit_eq_product boundaryGain (1 : ℝ) n

theorem boundaryOrbit_closed (n : ℕ) :
    boundaryOrbit n =
      ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1)) :=
  (boundaryOrbit_eq_product n).trans (boundary_product n)

theorem boundaryOrbit_eq_half_add (n : ℕ) :
    boundaryOrbit n =
      ((n : ℝ) + 1)⁻¹ * (1 / 2 : ℝ) + (1 / 2 : ℝ) := by
  rw [boundaryOrbit_closed]
  have hd : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hd] <;> ring

/-- A pointwise obstruction, not merely a failure of a proof method. -/
theorem half_lt_boundaryOrbit (n : ℕ) :
    (1 / 2 : ℝ) < boundaryOrbit n := by
  rw [boundaryOrbit_eq_half_add]
  have hp :
      0 < ((n : ℝ) + 1)⁻¹ * (1 / 2 : ℝ) := by
    positivity
  linarith

/-- The trajectory, and hence the product, converges to `1/2`, not zero. -/
theorem boundaryOrbit_tendsto_half :
    Tendsto boundaryOrbit atTop (𝓝 (1 / 2 : ℝ)) := by
  have hden :
      Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt b
    refine eventually_atTop.2 ⟨N, ?_⟩
    intro n hn
    have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hinv :
      Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹)
        atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hden
  have hlim :
      Tendsto
        (fun n : ℕ =>
          ((n : ℝ) + 1)⁻¹ * (1 / 2 : ℝ) + (1 / 2 : ℝ))
        atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa only [zero_mul, zero_add] using
      (hinv.mul_const (1 / 2 : ℝ)).add
        (tendsto_const_nhds :
          Tendsto (fun _ : ℕ => (1 / 2 : ℝ))
            atTop (𝓝 (1 / 2 : ℝ)))
  have heq :
      boundaryOrbit =
        (fun n : ℕ =>
          ((n : ℝ) + 1)⁻¹ * (1 / 2 : ℝ) + (1 / 2 : ℝ)) := by
    funext n
    exact boundaryOrbit_eq_half_add n
  rw [heq]
  exact hlim

theorem boundary_product_tendsto_half :
    Tendsto (fun n => ∏ k ∈ range n, boundaryGain k)
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have heq :
      (fun n => ∏ k ∈ range n, boundaryGain k) =
        boundaryOrbit := by
    funext n
    exact (boundaryOrbit_eq_product n).symm
  rw [heq]
  exact boundaryOrbit_tendsto_half

theorem boundaryOrbit_not_tendsto_zero :
    ¬ Tendsto boundaryOrbit atTop (𝓝 (0 : ℝ)) := by
  intro hzero
  have hEq : (1 / 2 : ℝ) = 0 :=
    tendsto_nhds_unique boundaryOrbit_tendsto_half hzero
  norm_num at hEq

end Mathmatica.RGUniversality.Nonuniform
```

### `Mathmatica/RGUniversalityNonuniformCriterion.lean`

This is the **separate, not compiler-verified analytic criterion source**. Its exponential steps use the supplied APIs `Real.add_one_le_exp` and `Real.tendsto_exp_neg_atTop_nhds_zero`.

```lean
import Mathmatica.RGUniversalityNonuniformFinite

open Filter Finset
open scoped Topology BigOperators

namespace Mathmatica.RGUniversality.Nonuniform

/-! ## Accumulated contraction without a uniform margin -/

theorem one_sub_le_exp_neg (u : ℝ) :
    1 - u ≤ Real.exp (-u) := by
  have h := Real.add_one_le_exp (-u)
  linarith

/-- Finite exponential envelope for a product of nonnegative gains.
Even the assumption `K n ≤ 1` is unnecessary here. -/
theorem product_le_exp_neg_sum
    (K : ℕ → ℝ) (hK : ∀ n, 0 ≤ K n) (n : ℕ) :
    (∏ k ∈ range n, K k) ≤
      Real.exp (-(∑ k ∈ range n, (1 - K k))) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      have hf : K n ≤ Real.exp (-(1 - K n)) := by
        have h := one_sub_le_exp_neg (1 - K n)
        linarith
      rw [prod_range_succ, sum_range_succ]
      calc
        (∏ k ∈ range n, K k) * K n ≤
            Real.exp (-(∑ k ∈ range n, (1 - K k))) * K n :=
          mul_le_mul_of_nonneg_right ih (hK n)
        _ ≤ Real.exp (-(∑ k ∈ range n, (1 - K k))) *
              Real.exp (-(1 - K n)) :=
          mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le
        _ = Real.exp
              (-((∑ k ∈ range n, (1 - K k)) + (1 - K n))) := by
          rw [← Real.exp_add]
          congr 1 <;> ring

/-- Divergence of accumulated contraction defects forces the product to zero. -/
theorem product_tendsto_zero_of_sum_defect
    (K : ℕ → ℝ) (hK : ∀ n, 0 ≤ K n)
    (hsum :
      Tendsto (fun n => ∑ k ∈ range n, (1 - K k))
        atTop atTop) :
    Tendsto (fun n => ∏ k ∈ range n, K k)
      atTop (𝓝 (0 : ℝ)) := by
  have hexp :
      Tendsto
        (fun n => Real.exp (-(∑ k ∈ range n, (1 - K k))))
        atTop (𝓝 (0 : ℝ)) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hsum
  exact squeeze_zero
    (fun n => prod_nonneg (fun k _ => hK k))
    (fun n => product_le_exp_neg_sum K hK n)
    hexp

/-- Nonuniform RG universality from accumulated contraction.

For gains in `[0,1]`, the hypothesis says that the cumulative deficits
`∑ k < n, (1 - K k)` diverge. No single positive uniform deficit is needed.
The result is actually stronger: no upper bound on the gains is required. -/
theorem tracking_tendsto_of_sum_defect
    {S : Type*} [PseudoMetricSpace S]
    (R : ℕ → S → S) (K : ℕ → ℝ≥0)
    (hLip : ∀ n, LipschitzWith (K n) (R n))
    (g : S) (hfix : ∀ n, R n g = g)
    (x : ℕ → S) (hstep : ∀ n, x (n + 1) = R n (x n))
    (hsum :
      Tendsto
        (fun n => ∑ k ∈ range n, (1 - (K k : ℝ)))
        atTop atTop) :
    Tendsto x atTop (𝓝 g) := by
  have hp :
      Tendsto (fun n => ∏ k ∈ range n, (K k : ℝ))
        atTop (𝓝 (0 : ℝ)) :=
    product_tendsto_zero_of_sum_defect
      (fun k => (K k : ℝ))
      (fun k => (K k).coe_nonneg)
      hsum
  have hm :
      Tendsto
        (fun n =>
          (∏ k ∈ range n, (K k : ℝ)) * dist (x 0) g)
        atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul] using hp.mul_const (dist (x 0) g)
  apply tendsto_iff_dist_tendsto_zero.2
  exact squeeze_zero
    (fun _ => dist_nonneg)
    (fun n => tracking R K hLip g hfix x hstep n)
    hm

theorem orbit_universality
    {S : Type*} [PseudoMetricSpace S]
    (R : ℕ → S → S) (K : ℕ → ℝ≥0)
    (hLip : ∀ n, LipschitzWith (K n) (R n))
    (g : S) (hfix : ∀ n, R n g = g)
    (hsum :
      Tendsto
        (fun n => ∑ k ∈ range n, (1 - (K k : ℝ)))
        atTop atTop)
    (a : S) :
    Tendsto (orbit R a) atTop (𝓝 g) :=
  tracking_tendsto_of_sum_defect R K hLip g hfix
    (orbit R a) (fun _ => rfl) hsum

/-- Continuous observables inherit the common nonuniform RG limit. -/
theorem observable_universality
    {S : Type*} [PseudoMetricSpace S]
    {Y : Type*} [TopologicalSpace Y]
    (R : ℕ → S → S) (K : ℕ → ℝ≥0)
    (hLip : ∀ n, LipschitzWith (K n) (R n))
    (g : S) (hfix : ∀ n, R n g = g)
    (hsum :
      Tendsto
        (fun n => ∑ k ∈ range n, (1 - (K k : ℝ)))
        atTop atTop)
    (Obs : S → Y) (hObs : ContinuousAt Obs g) (a : S) :
    Tendsto (fun n => Obs (orbit R a n))
      atTop (𝓝 (Obs g)) :=
  hObs.tendsto.comp
    (orbit_universality R K hLip g hfix hsum a)

end Mathmatica.RGUniversality.Nonuniform
```

The counterexample is explicit at every level: `boundaryMap_contracting` gives an individual `ContractingWith` proof, `boundaryMap_zero` supplies the common fixed point, and the orbit from `1` is exactly
\[
x_n=\prod_{k<n}K_k=\frac{n+2}{2(n+1)}>\frac12,
\qquad x_n\longrightarrow\frac12.
\]
Thus individual strict contractivity alone does not imply nonautonomous universality.