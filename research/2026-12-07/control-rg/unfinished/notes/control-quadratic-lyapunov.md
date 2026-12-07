The one-step bound needs only the PSD **gap**. For the power bound, `P.PosSemidef` lets us handle even negative `ρ`: in that case a nonnegative energy satisfying the step inequality must vanish along the trajectory. No nonempty-index assumption is needed.

The file also gives a perturbation bound for a time-varying update \(z_{k+1}=M_k z_k+e_k\). Its distributed specialization derives the required residual-energy bound from per-node squared-error bounds and a weighted column-sum check.

I used the supplied Mathlib source declarations. I don't have a Lean runner or external API tool in this session, so I cannot report an executed build on `0df444a`. The check command in the pinned project is `lake env lean DistributedStein.lean`.

```lean
import Mathlib

open Matrix
open scoped BigOperators Matrix

noncomputable section

namespace DistributedStein

variable {ι : Type*} [Fintype ι]
variable {P A D : Matrix ι ι ℝ} {ρ η s : ℝ}

def energy (P : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  dotProduct x (P *ᵥ x)

private theorem energy_nonneg (hP : P.PosSemidef) (x : ι → ℝ) :
    0 ≤ energy P x := by
  simpa only [energy, star_trivial] using hP.dotProduct_mulVec_nonneg x

/-- The PSD gap certifies one step. Neither a sign on `ρ` nor PSD of `P`
is needed for this implication. -/
theorem energy_step (hgap : (ρ • P - A.transpose * P * A).PosSemidef)
    (x : ι → ℝ) :
    energy P (A *ᵥ x) ≤ ρ * energy P x := by
  have h : 0 ≤ dotProduct x ((ρ • P - A.transpose * P * A) *ᵥ x) := by
    simpa only [star_trivial] using hgap.dotProduct_mulVec_nonneg x
  have hpull : dotProduct x ((A.transpose * P * A) *ᵥ x) =
      energy P (A *ᵥ x) := by
    unfold energy
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, hpull] at h
  exact sub_nonneg.mp h

/-- Iterate a common energy bound. This formulation applies to switched
and nonlinear trajectories as well as matrix powers. -/
theorem trajectory_le {r : ℝ} (hP : P.PosSemidef) (z : ℕ → ι → ℝ)
    (hstep : ∀ k, energy P (z (k + 1)) ≤ r * energy P (z k))
    (n : ℕ) :
    energy P (z n) ≤ r ^ n * energy P (z 0) := by
  by_cases hr : 0 ≤ r
  · induction n with
    | zero => simp
    | succ k ih =>
      calc
        energy P (z (k + 1)) ≤ r * energy P (z k) := hstep k
        _ ≤ r * (r ^ k * energy P (z 0)) :=
          mul_le_mul_of_nonneg_left ih hr
        _ = r ^ (k + 1) * energy P (z 0) := by rw [pow_succ', mul_assoc]
  · have hz (k : ℕ) : energy P (z k) = 0 := by
      by_contra hne
      have hp : 0 < energy P (z k) :=
        lt_of_le_of_ne (energy_nonneg hP _) (Ne.symm hne)
      have hn : r * energy P (z k) < 0 :=
        mul_neg_of_neg_of_pos (lt_of_not_ge hr) hp
      exact (not_lt_of_ge (energy_nonneg hP (z (k + 1))))
        ((hstep k).trans_lt hn)
    simp [hz]

theorem energy_pow_le [DecidableEq ι] (hP : P.PosSemidef)
    (hgap : (ρ • P - A.transpose * P * A).PosSemidef)
    (x : ι → ℝ) (n : ℕ) :
    energy P ((A ^ n) *ᵥ x) ≤ ρ ^ n * energy P x := by
  let z : ℕ → ι → ℝ := fun k => (A ^ k) *ᵥ x
  have hs (k : ℕ) : energy P (z (k + 1)) ≤ ρ * energy P (z k) := by
    change energy P ((A ^ (k + 1)) *ᵥ x) ≤ _
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact energy_step hgap (z k)
  simpa only [z, pow_zero, Matrix.one_mulVec] using trajectory_le hP z hs n

/-- Use a supplied Stein solution and a quantitative lower bound on its
dissipation `Q`. No series representation for the solution is required. -/
theorem energy_pow_of_stein [DecidableEq ι] {Q : Matrix ι ι ℝ}
    (hP : P.PosSemidef) (hStein : A.transpose * P * A - P = -Q)
    (hQ : (Q - (1 - ρ) • P).PosSemidef) (x : ι → ℝ) (n : ℕ) :
    energy P ((A ^ n) *ᵥ x) ≤ ρ ^ n * energy P x := by
  refine energy_pow_le hP ?_ x n
  have hid : ρ • P - A.transpose * P * A = Q - (1 - ρ) • P := by
    calc
      ρ • P - A.transpose * P * A =
          ρ • P - P - (A.transpose * P * A - P) := by abel
      _ = Q - (1 - ρ) • P := by
        rw [hStein, sub_smul, one_smul]
        abel
  rw [hid]
  exact hQ

/-- Weighted bound for adding a perturbation. The slack is exactly
`energy P (s • u - v) / s`. Works also for singular `P`. -/
theorem energy_add_le (hP : P.PosSemidef) (hs : 0 < s) (u v : ι → ℝ) :
    energy P (u + v) ≤
      (1 + s) * energy P u + (1 + 1 / s) * energy P v := by
  have hid :
      (1 + s) * energy P u + (1 + 1 / s) * energy P v - energy P (u + v) =
        energy P (s • u - v) / s := by
    simp only [energy, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
      add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    field_simp [ne_of_gt hs] <;> ring
  apply sub_nonneg.mp
  rw [hid]
  exact div_nonneg (energy_nonneg hP _) hs.le

/-- Common certificate for a time-varying nominal update plus a possibly
nonlinear residual. Only the realized residuals need to satisfy `he`. -/
theorem perturbed_trajectory (hP : P.PosSemidef) (hs : 0 < s)
    (M : ℕ → Matrix ι ι ℝ) (z e : ℕ → ι → ℝ)
    (hM : ∀ k, (ρ • P - (M k).transpose * P * M k).PosSemidef)
    (hnext : ∀ k, z (k + 1) = (M k) *ᵥ z k + e k)
    (he : ∀ k, energy P (e k) ≤ η * energy P (z k)) (n : ℕ) :
    energy P (z n) ≤
      ((1 + s) * ρ + (1 + 1 / s) * η) ^ n * energy P (z 0) := by
  refine trajectory_le hP z (fun k => ?_) n
  rw [hnext k]
  calc
    energy P ((M k) *ᵥ z k + e k) ≤
        (1 + s) * energy P ((M k) *ᵥ z k) + (1 + 1 / s) * energy P (e k) :=
      energy_add_le hP hs _ _
    _ ≤ (1 + s) * (ρ * energy P (z k)) +
          (1 + 1 / s) * (η * energy P (z k)) :=
      add_le_add
        (mul_le_mul_of_nonneg_left (energy_step (hM k) (z k)) (by positivity))
        (mul_le_mul_of_nonneg_left (he k) (by positivity))
    _ = _ := by ring

/-- Separate matrix certificates for the nominal map `A` and its error `D`
give a power bound for the actual map `A + D`. -/
theorem perturbed_pow_le [DecidableEq ι] (hP : P.PosSemidef) (hs : 0 < s)
    (hA : (ρ • P - A.transpose * P * A).PosSemidef)
    (hD : (η • P - D.transpose * P * D).PosSemidef)
    (x : ι → ℝ) (n : ℕ) :
    energy P (((A + D) ^ n) *ᵥ x) ≤
      ((1 + s) * ρ + (1 + 1 / s) * η) ^ n * energy P x := by
  let z : ℕ → ι → ℝ := fun k => ((A + D) ^ k) *ᵥ x
  have hz (k : ℕ) : z (k + 1) = A *ᵥ z k + D *ᵥ z k := by
    dsimp only [z]
    rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.add_mulVec]
  have H := perturbed_trajectory hP hs (fun _ => A) z (fun k => D *ᵥ z k)
    (fun _ => hA) hz (fun k => energy_step hD (z k)) n
  simpa only [z, pow_zero, Matrix.one_mulVec] using H

private theorem energy_diag [DecidableEq ι] (d x : ι → ℝ) :
    energy (Matrix.diagonal d) x = ∑ i, d i * (x i) ^ 2 := by
  change (∑ i, x i * dotProduct ((Matrix.diagonal d) i) x) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [diagonal_dotProduct]
  ring

/-- Distributed residual certificate. Row `i` of `W` describes which
state components contribute to the squared residual budget of node `i`.
The weighted *column* budget controls the total residual energy. -/
theorem distributed_bound [DecidableEq ι] (d : ι → ℝ) (W : Matrix ι ι ℝ)
    (hd : ∀ i, 0 ≤ d i) (hs : 0 < s)
    (hcol : ∀ j, (∑ i, d i * W i j) ≤ η * d j)
    (M : ℕ → Matrix ι ι ℝ) (z e : ℕ → ι → ℝ)
    (hM : ∀ k, (ρ • Matrix.diagonal d -
      (M k).transpose * Matrix.diagonal d * M k).PosSemidef)
    (hnext : ∀ k, z (k + 1) = (M k) *ᵥ z k + e k)
    (hlocal : ∀ k i, (e k i) ^ 2 ≤ ∑ j, W i j * (z k j) ^ 2)
    (n : ℕ) :
    energy (Matrix.diagonal d) (z n) ≤
      ((1 + s) * ρ + (1 + 1 / s) * η) ^ n *
        energy (Matrix.diagonal d) (z 0) := by
  refine perturbed_trajectory (Matrix.PosSemidef.diagonal (d := d) hd)
    hs M z e hM hnext (fun k => ?_) n
  simp only [energy_diag]
  calc
    (∑ i, d i * (e k i) ^ 2) ≤
        ∑ i, d i * (∑ j, W i j * (z k j) ^ 2) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hlocal k i) (hd i)
    _ = ∑ j, (∑ i, d i * W i j) * (z k j) ^ 2 := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    _ ≤ ∑ j, (η * d j) * (z k j) ^ 2 :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)
    _ = η * (∑ j, d j * (z k j) ^ 2) := by
      simp only [Finset.mul_sum, mul_assoc]

end DistributedStein
```

**Rate check.** With nominal energy gain `ρ = 1/4` and error energy gain `η = 1/16`, taking `s = 1/2` gives the perturbed rate `9/16`. This is sharp from those two gains alone: in one dimension with \(P=1\), \(A=1/2\), and \(D=1/4\), the actual map multiplies the state by \(3/4\) and its energy by \(9/16\).

**Limit of the certificate.** Energy decay need not imply state decay. Take \(P=\operatorname{diag}(1,0)\) and \(A=\operatorname{diag}(1/2,2)\). The gap at \(\rho=1/4\) is zero, yet the initial state \((0,1)\) grows to \((0,2^n)\) with identically zero energy. A full-state conclusion needs a lower bound controlling the state, such as \(c\|x\|^2\le E_P(x)\) with \(c>0\). Likewise, `distributed_bound` consumes the local residual estimates; it does not claim that any particular neural controller satisfies them, or that a Stein solution has been constructed.