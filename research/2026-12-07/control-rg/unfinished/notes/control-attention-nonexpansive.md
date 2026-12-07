The key bound is on the **maximum absolute row sum**, not the maximum entry. Nonnegativity makes each absolute row sum equal to the given row sum \(1\), so Mathlib’s `Matrix.linfty_opNorm_mulVec` applies directly. No nonemptiness assumption is needed for the inequality; it is needed to conclude that the matrix norm is *equal* to \(1\).

The file also proves a perturbation bound for a distributed layer \(x\mapsto \sigma(Ax+b)\). The weights, state, and bias may all change, and each agent may have its own scalar \(1\)-Lipschitz activation.

```lean
import Mathlib

namespace RowMixing

open scoped BigOperators NNReal Matrix Matrix.Norms.Operator

variable {n : Type*} [Fintype n] {A : Matrix n n ℝ}

/-- Each agent applies its scalar activation after mixing and adding its bias. -/
noncomputable def layer (σ : n → ℝ → ℝ) (W : Matrix n n ℝ)
    (b x : n → ℝ) : n → ℝ :=
  fun i => σ i ((W *ᵥ x) i + b i)

section RowData

variable (h0 : ∀ i j, 0 ≤ A i j) (hs : ∀ i, ∑ j, A i j = 1)
include h0 hs

private theorem rowMass (i : n) : (∑ j, ‖A i j‖₊) = 1 := by
  have he (j : n) : (‖A i j‖₊ : ℝ) = A i j := by
    rw [coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg (h0 i j)]
  apply Subtype.ext
  change ((∑ j, ‖A i j‖₊ : ℝ≥0) : ℝ) = 1
  simpa only [NNReal.coe_sum, he] using hs i

/-- Matrix norm here and below: the scoped ℓ∞ operator norm. -/
theorem opNorm_le_one : ‖A‖ ≤ 1 := by
  change ‖A‖₊ ≤ (1 : ℝ≥0)
  rw [Matrix.linfty_opNNNorm_def]
  exact Finset.sup_le fun i _ => (rowMass h0 hs i).le

theorem opNorm_eq_one [Nonempty n] : ‖A‖ = 1 := by
  have h : ‖A‖₊ = 1 := by
    simp only [Matrix.linfty_opNNNorm_def, rowMass h0 hs,
      Finset.sup_const Finset.univ_nonempty]
  exact congrArg (fun t : ℝ≥0 => (t : ℝ)) h

/-- The norms in this statement are the ordinary finite Pi-space sup norms. -/
theorem norm_mulVec_sub_le (x y : n → ℝ) :
    ‖A *ᵥ (x - y)‖ ≤ ‖x - y‖ := by
  calc
    ‖A *ᵥ (x - y)‖ ≤ ‖A‖ * ‖x - y‖ := Matrix.linfty_opNorm_mulVec A _
    _ ≤ 1 * ‖x - y‖ :=
      mul_le_mul_of_nonneg_right (opNorm_le_one h0 hs) (norm_nonneg _)
    _ = ‖x - y‖ := one_mul _

theorem lipschitzWith_mulVec :
    LipschitzWith 1 (fun x : n → ℝ => A *ᵥ x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [dist_eq_norm, NNReal.coe_one, one_mul, Matrix.mulVec_sub] using
    norm_mulVec_sub_le h0 hs x y

/-- Compare the perturbed affine update at `x` with the nominal update at `y`.
There are no sign or row-sum restrictions on the weight error `E`. -/
theorem affine_perturbation (E : Matrix n n ℝ) (x y b c : n → ℝ) :
    ‖(((A + E) *ᵥ x) + b) - ((A *ᵥ y) + c)‖ ≤
      ‖x - y‖ + ‖E‖ * ‖x‖ + ‖b - c‖ := by
  have hsplit :
      (((A + E) *ᵥ x) + b) - ((A *ᵥ y) + c) =
        ((A *ᵥ (x - y)) + (E *ᵥ x)) + (b - c) := by
    rw [Matrix.add_mulVec, Matrix.mulVec_sub]
    abel
  rw [hsplit]
  calc
    ‖((A *ᵥ (x - y)) + (E *ᵥ x)) + (b - c)‖ ≤
        ‖(A *ᵥ (x - y)) + (E *ᵥ x)‖ + ‖b - c‖ := norm_add_le _ _
    _ ≤ (‖A *ᵥ (x - y)‖ + ‖E *ᵥ x‖) + ‖b - c‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ‖x - y‖ + ‖E‖ * ‖x‖ + ‖b - c‖ :=
      add_le_add
        (add_le_add (norm_mulVec_sub_le h0 hs x y)
          (Matrix.linfty_opNorm_mulVec E x)) le_rfl

/-- Coordinatewise nonexpansive activations preserve the affine error bound. -/
theorem layer_perturbation (σ : n → ℝ → ℝ)
    (hσ : ∀ i, LipschitzWith 1 (σ i))
    (E : Matrix n n ℝ) (x y b c : n → ℝ) :
    ‖layer σ (A + E) b x - layer σ A c y‖ ≤
      ‖x - y‖ + ‖E‖ * ‖x‖ + ‖b - c‖ := by
  let p : n → ℝ := ((A + E) *ᵥ x) + b
  let q : n → ℝ := (A *ᵥ y) + c
  have h : ‖layer σ (A + E) b x - layer σ A c y‖ ≤ ‖p - q‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg (p - q))).2
    intro i
    change ‖σ i (p i) - σ i (q i)‖ ≤ ‖p - q‖
    calc
      ‖σ i (p i) - σ i (q i)‖ ≤ ‖p i - q i‖ := by
        simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
          (hσ i).dist_le_mul (p i) (q i)
      _ ≤ ‖p - q‖ := norm_le_pi_norm (p - q) i
  exact h.trans (affine_perturbation h0 hs E x y b c)

theorem lipschitzWith_layer (σ : n → ℝ → ℝ)
    (hσ : ∀ i, LipschitzWith 1 (σ i)) (b : n → ℝ) :
    LipschitzWith 1 (layer σ A b) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [add_zero, sub_self, norm_zero, zero_mul, dist_eq_norm,
    NNReal.coe_one, one_mul] using
    layer_perturbation h0 hs σ hσ (0 : Matrix n n ℝ) x y b b

end RowData

/-- Repeated linear mixing: reuse closure of Mathlib's stochastic submonoid.
`DecidableEq n` is used by the matrix monoid (in particular its identity). -/
theorem lipschitzWith_pow_mulVec [DecidableEq n]
    (hA : A ∈ Matrix.rowStochastic ℝ n) (k : ℕ) :
    LipschitzWith 1 (fun x : n → ℝ => (A ^ k) *ᵥ x) := by
  have hk := (Matrix.rowStochastic ℝ n).pow_mem hA k
  obtain ⟨h0, hs⟩ := Matrix.mem_rowStochastic_iff_sum.mp hk
  exact lipschitzWith_mulVec h0 hs

end RowMixing
```

Two examples distinguish the certificate from stronger, false claims:

- **The entrywise norm cannot replace the operator norm.** The \(2\times2\) matrix with every entry \(1/2\) has entrywise norm \(1/2\), but fixes \((1,1)\). Its induced sup operator norm is \(1\). That fixed vector also shows why nonexpansiveness of every power does not imply Schur stability.
- **Signed row sums are insufficient.** The rows of \(\begin{pmatrix}2&-1\\0&1\end{pmatrix}\) sum to \(1\), but it sends \((1,-1)\) to \((3,-1)\), increasing the sup norm from \(1\) to \(3\).

I used the supplied Mathlib sources but could not execute Lean or external API calls here. The compiler check in the pinned checkout is `lake env lean RowMixing.lean`.