The certificate uses the sup norm on states and the **maximum absolute row sum** on matrices. The factor \(q=|1-\eta|+|\eta|Lw\) is an upper bound, not necessarily the optimal Lipschitz constant. No sign restriction on \(\eta\) is needed for that bound.

The perturbation theorem compares a certified equilibrium \(x\) for \((W,b)\) with **any** equilibrium \(y\) for \((V,c)\). It does not assume that the perturbed system is contracting.

```lean
import Mathlib

open scoped NNReal Matrix Matrix.Norms.Operator BigOperators

namespace DistributedNeuralControl

noncomputable def gain (η : ℝ) (L w : ℝ≥0) : ℝ≥0 :=
  ‖1 - η‖₊ + ‖η‖₊ * L * w

@[simp] theorem coe_gain (η : ℝ) (L w : ℝ≥0) :
    (gain η L w : ℝ) = |1 - η| + |η| * (L : ℝ) * (w : ℝ) := by
  simp only [gain, NNReal.coe_add, NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs]

variable {n : Type*} [Fintype n]

noncomputable def step (η : ℝ) (W : Matrix n n ℝ) (b : n → ℝ)
    (φ : (n → ℝ) → (n → ℝ)) (x : n → ℝ) : n → ℝ :=
  (1 - η) • x + η • φ (W *ᵥ x + b)

private theorem mix_dist (η : ℝ) (x y u v : n → ℝ) :
    dist ((1 - η) • x + η • u) ((1 - η) • y + η • v) ≤
      |1 - η| * dist x y + |η| * dist u v := by
  have he :
      (1 - η) • x + η • u - ((1 - η) • y + η • v) =
        (1 - η) • (x - y) + η • (u - v) := by
    simp only [smul_sub]
    abel
  simpa only [dist_eq_norm, he, norm_smul, Real.norm_eq_abs] using
    (norm_add_le ((1 - η) • (x - y)) (η • (u - v)))

variable {η : ℝ} {L w : ℝ≥0} {W : Matrix n n ℝ}
variable {b : n → ℝ} {φ : (n → ℝ) → (n → ℝ)}

theorem step_lipschitz (hφ : LipschitzWith L φ) (hW : ‖W‖ ≤ (w : ℝ)) :
    LipschitzWith (gain η L w) (step η W b φ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have he : W *ᵥ x + b - (W *ᵥ y + b) = W *ᵥ (x - y) := by
    calc
      _ = W *ᵥ x - W *ᵥ y := by abel
      _ = _ := (map_sub (Matrix.mulVecLin W) x y).symm
  have ha : dist (W *ᵥ x + b) (W *ᵥ y + b) ≤ (w : ℝ) * dist x y := by
    calc
      _ = ‖W *ᵥ (x - y)‖ := by rw [dist_eq_norm, he]
      _ ≤ ‖W‖ * ‖x - y‖ := Matrix.linfty_opNorm_mulVec W (x - y)
      _ ≤ (w : ℝ) * dist x y := by
        rw [dist_eq_norm]
        exact mul_le_mul_of_nonneg_right hW (norm_nonneg _)
  calc
    dist (step η W b φ x) (step η W b φ y) ≤
        |1 - η| * dist x y + |η| * dist (φ (W *ᵥ x + b)) (φ (W *ᵥ y + b)) :=
      mix_dist η x y _ _
    _ ≤ |1 - η| * dist x y + |η| * ((L : ℝ) * ((w : ℝ) * dist x y)) :=
      add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (hφ.dist_le_mul_of_le ha) (abs_nonneg η))
    _ = _ := by rw [coe_gain]; ring

theorem step_contracting (hφ : LipschitzWith L φ) (hW : ‖W‖ ≤ (w : ℝ))
    (hq : gain η L w < 1) :
    ContractingWith (gain η L w) (step η W b φ) :=
  ⟨hq, step_lipschitz hφ hW⟩

theorem existsUnique_equilibrium (hφ : LipschitzWith L φ) (hW : ‖W‖ ≤ (w : ℝ))
    (hq : gain η L w < 1) :
    ∃! x, Function.IsFixedPt (step η W b φ) x := by
  have hf := step_contracting (b := b) hφ hW hq
  exact ⟨hf.fixedPoint _, hf.fixedPoint_isFixedPt, fun _ hy => hf.fixedPoint_unique hy⟩

/-- Each node may use its own scalar activation. In the usual relaxation
range, the small-gain condition `L * w < 1` suffices. -/
theorem contracting_neurons (σ : n → ℝ → ℝ) (hσ : ∀ i, LipschitzWith L (σ i))
    (hW : ‖W‖ ≤ (w : ℝ)) (hη₀ : 0 < η) (hη₁ : η ≤ 1) (hLw : L * w < 1) :
    ContractingWith (gain η L w) (step η W b (fun x i => σ i (x i))) := by
  have hφ : LipschitzWith L (fun (x : n → ℝ) (i : n) => σ i (x i)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact (dist_pi_le_iff (mul_nonneg L.coe_nonneg dist_nonneg)).2
      (fun i => (hσ i).dist_le_mul_of_le (dist_le_pi_dist x y i))
  apply step_contracting hφ hW
  have hr : (L : ℝ) * (w : ℝ) < 1 := hLw
  change (gain η L w : ℝ) < 1
  rw [coe_gain, abs_of_nonneg (sub_nonneg.mpr hη₁), abs_of_pos hη₀]
  nlinarith only [mul_pos hη₀ (sub_pos.mpr hr)]

/-- One-step error at the same state. A weight error is scaled by the
state norm; a bias error is not. -/
theorem step_parameter_error (hφ : LipschitzWith L φ)
    (W V : Matrix n n ℝ) (b c z : n → ℝ) :
    dist (step η W b φ z) (step η V c φ z) ≤
      |η| * (L : ℝ) * (‖W - V‖ * ‖z‖ + ‖b - c‖) := by
  have hs : (W - V) *ᵥ z = W *ᵥ z - V *ᵥ z := by
    first
    | exact Matrix.sub_mulVec W V z
    | funext i
      change (∑ j, (W i j - V i j) * z j) =
        (∑ j, W i j * z j) - (∑ j, V i j * z j)
      simp only [sub_mul, Finset.sum_sub_distrib]
  have he : W *ᵥ z + b - (V *ᵥ z + c) = (W - V) *ᵥ z + (b - c) := by
    rw [hs]
    abel
  have ha : dist (W *ᵥ z + b) (V *ᵥ z + c) ≤
      ‖W - V‖ * ‖z‖ + ‖b - c‖ := by
    rw [dist_eq_norm, he]
    exact (norm_add_le _ _).trans
      (add_le_add (Matrix.linfty_opNorm_mulVec (W - V) z) le_rfl)
  calc
    dist (step η W b φ z) (step η V c φ z) ≤
        |η| * dist (φ (W *ᵥ z + b)) (φ (V *ᵥ z + c)) := by
      simpa only [step, dist_self, mul_zero, zero_add] using
        (mix_dist η z z (φ (W *ᵥ z + b)) (φ (V *ᵥ z + c)))
    _ ≤ |η| * ((L : ℝ) * (‖W - V‖ * ‖z‖ + ‖b - c‖)) :=
      mul_le_mul_of_nonneg_left (hφ.dist_le_mul_of_le ha) (abs_nonneg η)
    _ = _ := by ring

/-- Only the nominal map needs a contraction certificate. Evaluate its
fixed-point residual at the equilibrium of the perturbed map. -/
theorem equilibrium_parameter_error
    (hφ : LipschitzWith L φ) (hW : ‖W‖ ≤ (w : ℝ)) (hq : gain η L w < 1)
    {V : Matrix n n ℝ} {c x y : n → ℝ}
    (hx : Function.IsFixedPt (step η W b φ) x)
    (hy : Function.IsFixedPt (step η V c φ) y) :
    dist x y ≤
      |η| * (L : ℝ) * (‖W - V‖ * ‖y‖ + ‖b - c‖) / (1 - (gain η L w : ℝ)) := by
  have hf := step_contracting (b := b) hφ hW hq
  calc
    dist x y = dist y x := dist_comm _ _
    _ ≤ dist y (step η W b φ y) / (1 - (gain η L w : ℝ)) :=
      hf.dist_le_of_fixedPoint y hx
    _ = dist (step η W b φ y) (step η V c φ y) / (1 - (gain η L w : ℝ)) := by
      rw [hy.eq, dist_comm y]
    _ ≤ _ := (div_le_div_iff_of_pos_right hf.one_sub_K_pos).2
      (step_parameter_error (η := η) hφ W V b c y)

/-- At zero relaxation the gain is one and every state is fixed.
Nonemptiness of the index is needed here to distinguish two states. -/
theorem zero_relaxation_not_unique [Nonempty n] :
    ¬ ∃! x, Function.IsFixedPt (step 0 W b φ) x := by
  rintro ⟨p, _, hu⟩
  have hall (x : n → ℝ) : Function.IsFixedPt (step 0 W b φ) x := by
    simp [Function.IsFixedPt, step]
  have he := (hu (fun _ => 0) (hall _)).trans (hu (fun _ => 1) (hall _)).symm
  exact (zero_ne_one : (0 : ℝ) ≠ 1) (congrFun he (Classical.choice ‹Nonempty n›))

end DistributedNeuralControl
```

The key to the perturbation bound is to evaluate the nominal residual **at \(y\)**: since the perturbed step fixes \(y\), that residual is exactly the one-step parameter error there. Mathlib’s `ContractingWith.dist_le_of_fixedPoint` then supplies the factor \(1/(1-q)\). This avoids assuming a uniform bound on \((W-V)z\) over an unbounded state space. For a bias-only perturbation, \(V=W\), the state-dependent term vanishes.

`[Fintype n]` suffices for the certificate: even when `n` is empty, the state space `n → ℝ` contains the zero state and is complete. The `[Nonempty n]` hypothesis appears only in the counterexample. This is a sufficient contraction test, not a spectral characterization of Schur stability.

**Verification status:** I used the supplied Mathlib API sources; I could not run Lean or launch external API calls here. The standalone build check in the pinned checkout is `lake env lean DistributedNeuralControl.lean`.