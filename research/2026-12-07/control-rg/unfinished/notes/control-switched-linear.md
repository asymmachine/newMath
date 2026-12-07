`SwitchedInfinity.lean` uses `Matrix.linfty_opNorm_mulVec` for the one-step estimate. The main theorem, `homogeneous_bound`, follows from a finite-horizon bound with additive error. The file also derives a uniform disturbance allowance for `ρ < 1` and a tracking bound for two trajectories driven by different inputs through time-varying matrices `B k`.

```lean
import Mathlib

namespace SwitchedInfinity

open scoped BigOperators Matrix Matrix.Norms.Operator

variable {ι K : Type*} [Fintype ι] [NonUnitalSeminormedRing K]

/-- Finite-horizon bound for a switched linear system with additive disturbance.
The matrix norm is the maximum absolute row-sum norm; the state norm is the Pi sup norm. -/
theorem forced_bound
    (A : ℕ → Matrix ι ι K) (x e : ℕ → ι → K) {ρ ε : ℝ}
    (hA : ∀ k, ‖A k‖ ≤ ρ)
    (he : ∀ k, ‖e k‖ ≤ ε)
    (hx : ∀ k, x (k + 1) = (A k *ᵥ x k) + e k)
    (n : ℕ) :
    ‖x n‖ ≤ ρ ^ n * ‖x 0‖ + (∑ j ∈ Finset.range n, ρ ^ j) * ε := by
  have hρ : 0 ≤ ρ := (norm_nonneg (A 0)).trans (hA 0)
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      ‖x (n + 1)‖ = ‖(A n *ᵥ x n) + e n‖ := by rw [hx n]
      _ ≤ ‖A n *ᵥ x n‖ + ‖e n‖ := norm_add_le _ _
      _ ≤ ‖A n‖ * ‖x n‖ + ε :=
        add_le_add (Matrix.linfty_opNorm_mulVec (A n) (x n)) (he n)
      _ ≤ ρ * (ρ ^ n * ‖x 0‖ + (∑ j ∈ Finset.range n, ρ ^ j) * ε) + ε :=
        add_le_add (mul_le_mul (hA n) ih (norm_nonneg (x n)) hρ) le_rfl
      _ = ρ ^ (n + 1) * ‖x 0‖ +
          (∑ j ∈ Finset.range (n + 1), ρ ^ j) * ε := by
        rw [Finset.sum_range_succ']
        simp only [pow_succ, pow_zero, ← Finset.sum_mul]
        ring

/-- No disturbance: the same rate holds under arbitrary switching. -/
theorem homogeneous_bound
    (A : ℕ → Matrix ι ι K) (x : ℕ → ι → K) {ρ : ℝ}
    (hA : ∀ k, ‖A k‖ ≤ ρ)
    (hx : ∀ k, x (k + 1) = A k *ᵥ x k)
    (n : ℕ) :
    ‖x n‖ ≤ ρ ^ n * ‖x 0‖ := by
  simpa only [mul_zero, add_zero] using
    (forced_bound A x (fun _ => (0 : ι → K)) (ε := 0) hA
      (fun _ => by simp)
      (fun k => by simpa only [add_zero] using hx k) n)

/-- With strict contraction, the disturbance contribution is bounded independently
of the horizon, while the initial-state contribution retains its decay factor. -/
theorem forced_bound_of_lt_one
    (A : ℕ → Matrix ι ι K) (x e : ℕ → ι → K) {ρ ε : ℝ}
    (hA : ∀ k, ‖A k‖ ≤ ρ) (hlt : ρ < 1)
    (he : ∀ k, ‖e k‖ ≤ ε)
    (hx : ∀ k, x (k + 1) = (A k *ᵥ x k) + e k)
    (n : ℕ) :
    ‖x n‖ ≤ ρ ^ n * ‖x 0‖ + ε / (1 - ρ) := by
  have hρ : 0 ≤ ρ := (norm_nonneg (A 0)).trans (hA 0)
  have hε : 0 ≤ ε := (norm_nonneg (e 0)).trans (he 0)
  have hs : (∑ j ∈ Finset.range n, ρ ^ j) ≤ 1 / (1 - ρ) := by
    apply (le_div_iff₀ (sub_pos.mpr hlt)).2
    nlinarith only [geom_sum_mul ρ n, pow_nonneg hρ n]
  calc
    ‖x n‖ ≤ ρ ^ n * ‖x 0‖ + (∑ j ∈ Finset.range n, ρ ^ j) * ε :=
      forced_bound A x e hA he hx n
    _ ≤ ρ ^ n * ‖x 0‖ + (1 / (1 - ρ)) * ε :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hs hε)
    _ = _ := by ring

/-- Input perturbation for a real network. The two runs use the same switched
matrices but may have different initial states and different inputs. Only the
input discrepancy, not the size of either input, needs to be bounded. -/
theorem input_tracking_bound
    {μ : Type*} [Fintype μ]
    (A : ℕ → Matrix ι ι ℝ) (B : ℕ → Matrix ι μ ℝ)
    (x y : ℕ → ι → ℝ) (u v : ℕ → μ → ℝ) {ρ γ η : ℝ}
    (hA : ∀ k, ‖A k‖ ≤ ρ) (hB : ∀ k, ‖B k‖ ≤ γ)
    (huv : ∀ k, ‖u k - v k‖ ≤ η)
    (hx : ∀ k, x (k + 1) = (A k *ᵥ x k) + (B k *ᵥ u k))
    (hy : ∀ k, y (k + 1) = (A k *ᵥ y k) + (B k *ᵥ v k))
    (n : ℕ) :
    ‖x n - y n‖ ≤ ρ ^ n * ‖x 0 - y 0‖ +
      (∑ j ∈ Finset.range n, ρ ^ j) * (γ * η) := by
  refine forced_bound A (fun k => x k - y k)
    (fun k => B k *ᵥ (u k - v k)) (ε := γ * η) hA ?_ ?_ n
  · intro k
    have hγ : 0 ≤ γ := (norm_nonneg (B k)).trans (hB k)
    exact (Matrix.linfty_opNorm_mulVec (B k) (u k - v k)).trans
      (mul_le_mul (hB k) (huv k) (norm_nonneg (u k - v k)) hγ)
  · intro k
    change x (k + 1) - y (k + 1) =
      (A k *ᵥ (x k - y k)) + (B k *ᵥ (u k - v k))
    simp only [hx k, hy k, Matrix.mulVec_sub]
    abel

end SwitchedInfinity
```

**Assumptions.** Neither index type needs to be nonempty, and no `DecidableEq` assumption is needed. Each real upper bound on a norm is automatically nonnegative by its hypothesis at time zero. The finite-horizon results do not require `ρ < 1`, commutation of the matrices, or any restriction on the switching sequence. Strict inequality is needed to infer decay and the horizon-independent disturbance allowance.

**Why the choice of norm matters.** Take the constant two-node matrix with all four entries equal to \(1/2\). Its largest entry is \(1/2\), but its operator infinity norm is \(1\): it fixes \(q=(1,1)\). Thus the unforced state starting at \(q\) does not decay. Starting instead at zero with constant disturbance \(q\) gives \(x_n=nq\), attaining the finite-horizon error bound exactly at \(\rho=\varepsilon=1\). Small individual coupling weights therefore do not certify contraction; it is the **sum of absolute weights in each row** that matters.

**Verification status:** I used the supplied Mathlib source, but had no Lean runner or external API tool in this session. I cannot report an observed compilation. The check in the pinned project is `lake env lean SwitchedInfinity.lean`.