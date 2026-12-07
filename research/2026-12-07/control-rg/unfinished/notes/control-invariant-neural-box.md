Take the controller to be \(F_i(x)=\sigma_i((Wx)_i+c_i)\), with the bias **before** the activation. A sufficient certificate is
\[
L\|W\|_\infty\le \rho,\qquad L\|c\|_\infty\le b,\qquad \rho R+b\le R,
\]
where the matrix norm is the maximum absolute row sum. The factor \(L\) on the bias matters. The file also proves the sharper version using \(\|F(0)\|_\infty\le b\); this can certify a zero-radius ball even with a nonzero bias.

```lean
import Mathlib

open scoped BigOperators NNReal Matrix Matrix.Norms.Operator

noncomputable section

namespace NeuralControlBall

variable {m n : Type*} [Fintype m] [Fintype n]

/-- One real-valued neuron per output row, with a pre-activation bias. -/
def neuralF (W : Matrix m n ℝ) (c : m → ℝ) (σ : m → ℝ → ℝ)
    (x : n → ℝ) : m → ℝ :=
  fun i => σ i (((W *ᵥ x) + c) i)

section Rectangular

variable (W : Matrix m n ℝ) (c : m → ℝ) (σ : m → ℝ → ℝ)

/-- The bias cancels in the incremental estimate. No zero-fixing
assumption is needed for this part. -/
theorem neuralF_lipschitz {L : ℝ≥0} (hσ : ∀ i, LipschitzWith L (σ i)) :
    LipschitzWith (L * ‖W‖₊) (neuralF W c σ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hsub : W *ᵥ (x - y) = (W *ᵥ x) - (W *ᵥ y) :=
    (Matrix.mulVecLin W).map_sub x y
  have ha : ((W *ᵥ x) + c) - ((W *ᵥ y) + c) = W *ᵥ (x - y) := by
    rw [hsub]
    abel
  have hd : dist ((W *ᵥ x) + c) ((W *ᵥ y) + c) ≤ ‖W‖ * dist x y := by
    simpa only [dist_eq_norm, ha] using
      (Matrix.linfty_opNorm_mulVec W (x - y))
  refine (dist_pi_le_iff ?_).2 ?_
  · exact mul_nonneg (L * ‖W‖₊).2 dist_nonneg
  · intro i
    calc
      dist (neuralF W c σ x i) (neuralF W c σ y i)
          ≤ (L : ℝ) * dist (((W *ᵥ x) + c) i) (((W *ᵥ y) + c) i) :=
        (hσ i).dist_le_mul _ _
      _ ≤ (L : ℝ) * (‖W‖ * dist x y) :=
        mul_le_mul_of_nonneg_left
          ((dist_le_pi_dist ((W *ᵥ x) + c) ((W *ᵥ y) + c) i).trans hd) L.2
      _ = _ := by simp only [NNReal.coe_mul, coe_nnnorm, mul_assoc]

/-- Convert a bound on the raw signed bias vector into a bound on
the output at zero. -/
theorem neuralF_zero_bound {L : ℝ≥0} (hσ : ∀ i, LipschitzWith L (σ i))
    (hfix : ∀ i, σ i 0 = 0) :
    ‖neuralF W c σ 0‖ ≤ (L : ℝ) * ‖c‖ := by
  have hz : W *ᵥ (0 : n → ℝ) = 0 := (Matrix.mulVecLin W).map_zero
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg L.2 (norm_nonneg c))).2 ?_
  intro i
  have hi : ‖σ i (c i)‖ ≤ (L : ℝ) * ‖c i‖ := by
    simpa only [dist_eq_norm, hfix i, sub_zero] using
      (hσ i).dist_le_mul (c i) 0
  simpa only [neuralF, hz, zero_add] using
    (hi.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm c i) L.2))

/-- Sharper rectangular estimate: use the actual output at zero.
The radius is real; membership itself supplies `0 ≤ R`. -/
theorem neuralF_ball_bound {L : ℝ≥0} {ρ b R : ℝ}
    (hσ : ∀ i, LipschitzWith L (σ i))
    (hrow : (L : ℝ) * ‖W‖ ≤ ρ) (hb : ‖neuralF W c σ 0‖ ≤ b)
    {x : n → ℝ} (hx : x ∈ Metric.closedBall (0 : n → ℝ) R) :
    ‖neuralF W c σ x‖ ≤ ρ * R + b := by
  have hR : 0 ≤ R := (dist_nonneg : 0 ≤ dist x (0 : n → ℝ)).trans hx
  have hnear : dist (neuralF W c σ x) (neuralF W c σ 0) ≤
      (L : ℝ) * ‖W‖ * R := by
    have ht := (neuralF_lipschitz W c σ hσ).mapsTo_closedBall (0 : n → ℝ) R hx
    simpa only [Metric.mem_closedBall, NNReal.coe_mul, coe_nnnorm] using ht
  calc
    ‖neuralF W c σ x‖ = dist (neuralF W c σ x) 0 := by
      rw [dist_eq_norm, sub_zero]
    _ ≤ dist (neuralF W c σ x) (neuralF W c σ 0) +
          dist (neuralF W c σ 0) 0 := dist_triangle _ _ _
    _ ≤ ρ * R + b :=
      add_le_add (hnear.trans (mul_le_mul_of_nonneg_right hrow hR))
        (by simpa only [dist_eq_norm, sub_zero] using hb)

end Rectangular

/-- The invariant-ball certificate for a square controller. -/
theorem neuralF_mapsTo (W : Matrix n n ℝ) (c : n → ℝ) (σ : n → ℝ → ℝ)
    {L : ℝ≥0} {ρ b R : ℝ}
    (hσ : ∀ i, LipschitzWith L (σ i)) (hfix : ∀ i, σ i 0 = 0)
    (hrow : (L : ℝ) * ‖W‖ ≤ ρ) (hb : (L : ℝ) * ‖c‖ ≤ b)
    (hbudget : ρ * R + b ≤ R) :
    Set.MapsTo (neuralF W c σ) (Metric.closedBall 0 R) (Metric.closedBall 0 R) := by
  intro x hx
  have hy := neuralF_ball_bound W c σ hσ hrow
    ((neuralF_zero_bound W c σ hσ hfix).trans hb) hx
  simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using (hy.trans hbudget)

/-- Version accepting individual row checks, without computing a maximum
or assuming there is a row attaining it. -/
theorem neuralF_mapsTo_of_rows (W : Matrix n n ℝ) (c : n → ℝ) (σ : n → ℝ → ℝ)
    {L a : ℝ≥0} {ρ b R : ℝ}
    (hσ : ∀ i, LipschitzWith L (σ i)) (hfix : ∀ i, σ i 0 = 0)
    (hrows : ∀ i, (∑ j, ‖W i j‖₊) ≤ a)
    (hgain : (L : ℝ) * (a : ℝ) ≤ ρ) (hb : (L : ℝ) * ‖c‖ ≤ b)
    (hbudget : ρ * R + b ≤ R) :
    Set.MapsTo (neuralF W c σ) (Metric.closedBall 0 R) (Metric.closedBall 0 R) := by
  have hNN : ‖W‖₊ ≤ a := by
    rw [Matrix.linfty_opNNNorm_def]
    exact Finset.sup_le fun i _ => hrows i
  have hw : ‖W‖ ≤ (a : ℝ) := hNN
  exact neuralF_mapsTo W c σ hσ hfix
    ((mul_le_mul_of_nonneg_left hw L.2).trans hgain) hb hbudget

/-- Simultaneous weight and bias perturbations. Only their magnitudes
enter the sufficient budget. -/
theorem neuralF_mapsTo_perturbed (W E : Matrix n n ℝ) (c e : n → ℝ)
    (σ : n → ℝ → ℝ) {L : ℝ≥0} {R : ℝ}
    (hσ : ∀ i, LipschitzWith L (σ i)) (hfix : ∀ i, σ i 0 = 0)
    (hbudget : (L : ℝ) * (‖W‖ + ‖E‖) * R +
        (L : ℝ) * (‖c‖ + ‖e‖) ≤ R) :
    Set.MapsTo (neuralF (W + E) (c + e) σ)
      (Metric.closedBall 0 R) (Metric.closedBall 0 R) := by
  exact neuralF_mapsTo (W + E) (c + e) σ hσ hfix
    (mul_le_mul_of_nonneg_left (norm_add_le W E) L.2)
    (mul_le_mul_of_nonneg_left (norm_add_le c e) L.2) hbudget

/-- Discrete plant with a rectangular neural feedback controller and a
time-varying additive disturbance. This certifies every time step. -/
theorem disturbed_closedLoop_safe
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (W : Matrix m n ℝ)
    (c : m → ℝ) (σ : m → ℝ → ℝ) (x w : ℕ → n → ℝ)
    {L : ℝ≥0} {ρ b δ R : ℝ}
    (hσ : ∀ i, LipschitzWith L (σ i)) (hfix : ∀ i, σ i 0 = 0)
    (hrow : (L : ℝ) * ‖W‖ ≤ ρ) (hb : (L : ℝ) * ‖c‖ ≤ b)
    (hw : ∀ k, ‖w k‖ ≤ δ)
    (hbudget : ‖A‖ * R + ‖B‖ * (ρ * R + b) + δ ≤ R)
    (step : ∀ k, x (k + 1) =
      (A *ᵥ x k) + (B *ᵥ (neuralF W c σ (x k))) + w k)
    (hx0 : x 0 ∈ Metric.closedBall (0 : n → ℝ) R) :
    ∀ k, x k ∈ Metric.closedBall (0 : n → ℝ) R := by
  intro k
  induction k with
  | zero => exact hx0
  | succ k ih =>
    have hx : ‖x k‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using ih
    have hu := neuralF_ball_bound W c σ hσ hrow
      ((neuralF_zero_bound W c σ hσ hfix).trans hb) ih
    have ha := (Matrix.linfty_opNorm_mulVec A (x k)).trans
      (mul_le_mul_of_nonneg_left hx (norm_nonneg A))
    have hBu := (Matrix.linfty_opNorm_mulVec B (neuralF W c σ (x k))).trans
      (mul_le_mul_of_nonneg_left hu (norm_nonneg B))
    have hsum : ‖(A *ᵥ x k) + (B *ᵥ (neuralF W c σ (x k)))‖ ≤
        ‖A‖ * R + ‖B‖ * (ρ * R + b) :=
      (norm_add_le _ _).trans (add_le_add ha hBu)
    have hn : ‖x (k + 1)‖ ≤ R := by
      rw [step k]
      exact (norm_add_le _ _).trans ((add_le_add hsum (hw k)).trans hbudget)
    simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hn

/-- ReLU kills a componentwise nonpositive bias at the origin, so the
sharper center estimate has no offset, regardless of the bias magnitude. -/
theorem relu_mapsTo_of_bias_nonpos (W : Matrix n n ℝ) (c : n → ℝ)
    (hc : ∀ i, c i ≤ 0) {R : ℝ} (hbudget : ‖W‖ * R ≤ R) :
    Set.MapsTo (neuralF W c (fun _ t => max t 0))
      (Metric.closedBall 0 R) (Metric.closedBall 0 R) := by
  have hz : W *ᵥ (0 : n → ℝ) = 0 := (Matrix.mulVecLin W).map_zero
  have hf0 : neuralF W c (fun _ t => max t 0) 0 = 0 := by
    funext i
    simpa only [neuralF, hz, zero_add, Pi.zero_apply] using (max_eq_right (hc i))
  have hlip : ∀ _i : n, LipschitzWith 1 (fun t : ℝ => max t 0) :=
    fun _ => (LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)).max_const 0
  intro x hx
  have hy := neuralF_ball_bound (ρ := ‖W‖) (b := 0) W c
    (fun _ t => max t 0) hlip (by simp) (by simp [hf0]) hx
  have hs : ‖W‖ * R + 0 ≤ R := by simpa only [add_zero] using hbudget
  simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using (hy.trans hs)

/-- Negative bias and zero radius together; no restriction on the weights. -/
example (W : Matrix n n ℝ) :
    Set.MapsTo (neuralF W (fun _ => -1) (fun _ t => max t 0))
      (Metric.closedBall 0 0) (Metric.closedBall 0 0) :=
  relu_mapsTo_of_bias_nonpos W (fun _ => -1) (fun _ => by norm_num) (by simp)

end NeuralControlBall

end
```

Only `Fintype` is required for the index types; neither must be nonempty. The gain and bias bounds imply \(\rho,b\ge 0\). No division by \(R\) or \(1-\rho\) is used, so \(R=0\) and equality in the budget are covered. For \(R<0\) the source ball is empty.

A **signed upper bound** on the raw bias would not suffice: with one neuron, identity activation, \(W=0\), \(c=-2\), and \(R=1\), the test \(c\le b=0\) passes, but \(F(0)=-2\) leaves the ball. The ReLU specialization works for a different reason: it proves \(F(0)=0\), not that the raw bias has small magnitude.

The trajectory result is forward invariance, not asymptotic stability or controllability. I used the supplied Mathlib API source; I did not run external API calls or a Lean compiler here. The remaining verification step is `lake env lean NeuralControlBall.lean` in the pinned checkout.