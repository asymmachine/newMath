Only the mismatch at the **perturbed equilibrium** \(y\) is needed. Mathlib’s `ContractingWith.dist_le_of_fixedPoint` bounds the distance from \(y\) to the nominal equilibrium by the nominal residual at \(y\); since \(Gy=y\), that residual is exactly `dist (F y) (G y)`. This needs neither a contraction hypothesis on \(G\) nor completeness when both equilibria are given.

The file applies this observation to a distributed update with signed matrix weights, node-specific nonexpansive activations, and the finite-product sup metric. `matrix_shift` allows both weights and biases to change. `relu_bias_certificate` specializes to ReLU and **constructs** both equilibria using Mathlib’s Banach API.

```lean
import Mathlib

open scoped BigOperators NNReal
open Function

namespace DistributedEquilibrium

theorem shift_of_local_mismatch
    {X : Type*} [MetricSpace X] {ρ : ℝ≥0} {F G : X → X}
    {x y : X} {δ : ℝ} (hF : ContractingWith ρ F)
    (hx : IsFixedPt F x) (hy : IsFixedPt G y)
    (hδ : dist (F y) (G y) ≤ δ) :
    dist x y ≤ δ / (1 - (ρ : ℝ)) := by
  have hr : dist y (F y) ≤ δ := by
    rw [dist_comm y (F y)]
    simpa only [hy.eq] using hδ
  calc
    dist x y = dist y x := dist_comm _ _
    _ ≤ dist y (F y) / (1 - (ρ : ℝ)) := hF.dist_le_of_fixedPoint y hx
    _ ≤ δ / (1 - (ρ : ℝ)) :=
      (div_le_div_iff_of_pos_right hF.one_sub_K_pos).2 hr

section Network

variable {ι : Type*} [Fintype ι]

/-- One synchronous update. Row `i` specifies the inputs to node `i`. -/
noncomputable def step (A : Matrix ι ι ℝ) (b : ι → ℝ)
    (σ : ι → ℝ → ℝ) (u : ι → ℝ) (i : ι) : ℝ :=
  σ i ((∑ j, A i j * u j) + b i)

/-- Compare two lists of incoming scalar signals passed through the same neuron. -/
private theorem neuron_error (s : ℝ → ℝ) (hs : LipschitzWith 1 s)
    (p q : ι → ℝ) (b c : ℝ) :
    dist (s ((∑ j, p j) + b)) (s ((∑ j, q j) + c)) ≤
      (∑ j, |p j - q j|) + |b - c| := by
  have hdiff :
      ((∑ j, p j) + b) - ((∑ j, q j) + c) =
        (∑ j, (p j - q j)) + (b - c) := by
    rw [Finset.sum_sub_distrib]
    ring
  have hsum : |∑ j, (p j - q j)| ≤ ∑ j, |p j - q j| := by
    simpa only [Real.norm_eq_abs] using
      (norm_sum_le (Finset.univ : Finset ι) (fun j => p j - q j))
  calc
    dist (s ((∑ j, p j) + b)) (s ((∑ j, q j) + c))
        ≤ dist ((∑ j, p j) + b) ((∑ j, q j) + c) := by
          simpa only [NNReal.coe_one, one_mul] using
            hs.dist_le_mul ((∑ j, p j) + b) ((∑ j, q j) + c)
    _ = |(∑ j, (p j - q j)) + (b - c)| := by rw [Real.dist_eq, hdiff]
    _ ≤ |∑ j, (p j - q j)| + |b - c| := by
      simpa only [Real.norm_eq_abs] using
        (norm_add_le (∑ j, (p j - q j)) (b - c))
    _ ≤ _ := add_le_add hsum le_rfl

/-- A cap on every absolute row sum certifies contraction in the sup metric. -/
theorem contracting_step (A : Matrix ι ι ℝ) (b : ι → ℝ)
    (σ : ι → ℝ → ℝ) {ρ : ℝ≥0} (hρ : ρ < 1)
    (hA : ∀ i, (∑ j, |A i j|) ≤ (ρ : ℝ))
    (hσ : ∀ i, LipschitzWith 1 (σ i)) :
    ContractingWith ρ (step A b σ) := by
  refine ⟨hρ, LipschitzWith.of_dist_le_mul ?_⟩
  intro u v
  refine (dist_pi_le_iff (mul_nonneg ρ.2 (dist_nonneg : 0 ≤ dist u v))).2 ?_
  intro i
  have huv (j : ι) : |u j - v j| ≤ dist u v := by
    simpa only [Real.dist_eq] using (dist_le_pi_dist u v j)
  calc
    dist (step A b σ u i) (step A b σ v i)
        ≤ ∑ j, |A i j| * |u j - v j| := by
          simpa only [step, ← mul_sub, abs_mul, sub_self, abs_zero, add_zero] using
            (neuron_error (σ i) (hσ i) (fun j => A i j * u j)
              (fun j => A i j * v j) (b i) (b i))
    _ ≤ ∑ j, |A i j| * dist u v :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (huv j) (abs_nonneg _)
    _ = (∑ j, |A i j|) * dist u v := by rw [Finset.sum_mul]
    _ ≤ (ρ : ℝ) * dist u v := mul_le_mul_of_nonneg_right (hA i) dist_nonneg

/-- Only the nominal matrix needs a row-sum cap. The perturbation budget
is checked at `y`, not uniformly over an unbounded state space. -/
theorem matrix_shift (A B : Matrix ι ι ℝ) (b c : ι → ℝ)
    (σ : ι → ℝ → ℝ) {ρ δ : ℝ≥0} (hρ : ρ < 1)
    (hA : ∀ i, (∑ j, |A i j|) ≤ (ρ : ℝ))
    (hσ : ∀ i, LipschitzWith 1 (σ i))
    {x y : ι → ℝ} (hx : IsFixedPt (step A b σ) x)
    (hy : IsFixedPt (step B c σ) y)
    (hbudget : ∀ i,
      (∑ j, |A i j - B i j| * |y j|) + |b i - c i| ≤ (δ : ℝ)) :
    dist x y ≤ (δ : ℝ) / (1 - (ρ : ℝ)) := by
  apply shift_of_local_mismatch (contracting_step A b σ hρ hA hσ) hx hy
  refine (dist_pi_le_iff δ.2).2 ?_
  intro i
  calc
    dist (step A b σ y i) (step B c σ y i)
        ≤ (∑ j, |A i j - B i j| * |y j|) + |b i - c i| := by
          simpa only [step, ← sub_mul, abs_mul] using
            (neuron_error (σ i) (hσ i) (fun j => A i j * y j)
              (fun j => B i j * y j) (b i) (c i))
    _ ≤ (δ : ℝ) := hbudget i

/-- For a ReLU network with unchanged weights, the equilibrium displacement
is bounded purely in terms of the bias displacement and the nominal margin. -/
theorem relu_bias_certificate (A : Matrix ι ι ℝ) (b c : ι → ℝ)
    {ρ : ℝ≥0} (hρ : ρ < 1) (hA : ∀ i, (∑ j, |A i j|) ≤ (ρ : ℝ)) :
    ∃ x y : ι → ℝ,
      IsFixedPt (step A b (fun _ t => max t 0)) x ∧
      IsFixedPt (step A c (fun _ t => max t 0)) y ∧
      dist x y ≤ dist b c / (1 - (ρ : ℝ)) := by
  let σ : ι → ℝ → ℝ := fun _ t => max t 0
  have hσ (i : ι) : LipschitzWith 1 (σ i) :=
    (LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)).max_const 0
  have hb := contracting_step A b σ hρ hA hσ
  have hc := contracting_step A c σ hρ hA hσ
  refine ⟨hb.fixedPoint (step A b σ), hc.fixedPoint (step A c σ),
    hb.fixedPoint_isFixedPt, hc.fixedPoint_isFixedPt, ?_⟩
  apply matrix_shift (δ := ⟨dist b c, dist_nonneg⟩) A A b c σ hρ hA hσ
    hb.fixedPoint_isFixedPt hc.fixedPoint_isFixedPt
  intro i
  simpa [Real.dist_eq] using (dist_le_pi_dist b c i)

end Network
end DistributedEquilibrium
```

**Assumptions.** In the metric theorem, `δ` is real: its nonnegativity follows from the mismatch hypothesis. In the rowwise theorem, `δ : ℝ≥0` ensures a nonnegative budget even if there are no rows. No `Nonempty ι` is required. The state space `ι → ℝ` contains the zero state and is complete, which supplies the instances for `fixedPoint` in the ReLU theorem.

**Why the norm matters.** Take identity activations and \(A=\begin{pmatrix}0&M\\0&0\end{pmatrix}\) with \(M>1\). Changing the bias from \((0,0)\) to \((0,1)\) moves the equilibrium from \((0,0)\) to \((M,1)\): a unit bias change gives sup-distance \(M\). Although \(A^2=0\), substituting its spectral radius \(0\) for \(\rho\) would incorrectly certify a displacement of at most \(1\). The certificate uses a contraction rate **in the metric measuring the displacement**, not just Schur stability.

I used the supplied API snapshot; no Lean compiler or external API runner was available in this session, so I cannot report a compiler run at the requested pin.