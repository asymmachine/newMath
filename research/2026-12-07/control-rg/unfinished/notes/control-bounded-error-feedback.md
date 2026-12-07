The scalar certificate gives the finite-horizon bound
\[
e_n\le \rho^n a+(1-\rho^n)F,\qquad F=\frac{\varepsilon}{1-\rho},
\]
for \(0\le\rho<1\) and \(e_0\le a\). Thus \(F\) is a worst-case error floor, not a lower bound on the observed error. The matrix application derives the scalar recurrence from a column-sum certificate, coordinatewise nonexpansive updates, and a bounded additive perturbation. The matrices may change at every step.

```lean
import Mathlib

open Finset

namespace DiscreteControlCertificate

/-- Finite-horizon comparison. Take `a = e 0` and `hinit = le_rfl` for
the bound in terms of the actual initial error. Neither `e` nor `ε`
needs a sign hypothesis for this version. -/
theorem comparison_sum {e : ℕ → ℝ} {ρ ε a : ℝ}
    (hρ : 0 ≤ ρ) (hinit : e 0 ≤ a)
    (hstep : ∀ k, e (k + 1) ≤ ρ * e k + ε) (n : ℕ) :
    e n ≤ ρ ^ n * a + ε * (∑ k ∈ range n, ρ ^ k) := by
  induction n with
  | zero => simpa using hinit
  | succ n ih =>
    calc
      e (n + 1) ≤ ρ * e n + ε := hstep n
      _ ≤ ρ * (ρ ^ n * a + ε * (∑ k ∈ range n, ρ ^ k)) + ε :=
        add_le_add (mul_le_mul_of_nonneg_left ih hρ) le_rfl
      _ = ρ ^ (n + 1) * a + ε * (∑ k ∈ range (n + 1), ρ ^ k) := by
        rw [geom_sum_succ (x := ρ) (n := n), pow_succ ρ n]
        ring

/-- The closed-form envelope retains the exact finite-horizon coefficient
of the disturbance floor. -/
theorem comparison_sharp {e : ℕ → ℝ} {ρ ε a : ℝ}
    (hρ : 0 ≤ ρ) (hlt : ρ < 1) (hinit : e 0 ≤ a)
    (hstep : ∀ k, e (k + 1) ≤ ρ * e k + ε) (n : ℕ) :
    e n ≤ ρ ^ n * a + (1 - ρ ^ n) * (ε / (1 - ρ)) := by
  have hd : 1 - ρ ≠ 0 := (sub_pos.mpr hlt).ne'
  calc
    e n ≤ ρ ^ n * a + ε * (∑ k ∈ range n, ρ ^ k) :=
      comparison_sum hρ hinit hstep n
    _ = ρ ^ n * a + (1 - ρ ^ n) * (ε / (1 - ρ)) := by
      rw [← geom_sum_mul_neg ρ n]
      field_simp [hd] <;> ring

/-- A decaying initial-error term plus a time-independent disturbance term. -/
theorem comparison_floor {e : ℕ → ℝ} {ρ ε a : ℝ}
    (hρ : 0 ≤ ρ) (hlt : ρ < 1) (hε : 0 ≤ ε) (hinit : e 0 ≤ a)
    (hstep : ∀ k, e (k + 1) ≤ ρ * e k + ε) (n : ℕ) :
    e n ≤ ρ ^ n * a + ε / (1 - ρ) := by
  have hF : 0 ≤ ε / (1 - ρ) := div_nonneg hε (sub_pos.mpr hlt).le
  have htail : (1 - ρ ^ n) * (ε / (1 - ρ)) ≤ ε / (1 - ρ) := by
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right (sub_le_self (1 : ℝ) (pow_nonneg hρ n)) hF)
  exact (comparison_sharp hρ hlt hinit hstep n).trans (add_le_add le_rfl htail)

/-- With unit gain and unit disturbance, even zero initial error allows
an unbounded trajectory: take `e k = k`. -/
theorem unit_gain_counterexample :
    (∀ k : ℕ, ((k + 1 : ℕ) : ℝ) ≤ (1 : ℝ) * (k : ℝ) + 1) ∧
      ¬ ∃ C : ℝ, ∀ k : ℕ, (k : ℝ) ≤ C := by
  constructor
  · intro k
    simp
  · rintro ⟨C, hC⟩
    obtain ⟨k, hk⟩ := exists_nat_gt C
    exact (not_lt_of_ge (hC k)) hk

section Network

variable {ι : Type*} [Fintype ι]

/-- Total absolute coordinate error; zero on an empty agent type. -/
noncomputable def l1Error (x y : ι → ℝ) : ℝ :=
  ∑ i, ‖x i - y i‖

/-- One noisy update versus one nominal update. Each column bounds the
total influence of one input coordinate on all output coordinates. -/
theorem noisy_layer_step
    (A : Matrix ι ι ℝ) (σ : ι → ℝ → ℝ) (x y d : ι → ℝ) {ρ ε : ℝ}
    (hcol : ∀ j, (∑ i, ‖A i j‖) ≤ ρ)
    (hσ : ∀ i u v, ‖σ i u - σ i v‖ ≤ ‖u - v‖)
    (hd : (∑ i, ‖d i‖) ≤ ε) :
    l1Error (fun i => σ i (A.mulVec x i) + d i)
        (fun i => σ i (A.mulVec y i)) ≤ ρ * l1Error x y + ε := by
  classical
  let p : ι → ι → ℝ := fun i j => ‖A i j‖ * ‖x j - y j‖
  let u : ι → ℝ := fun i => σ i (A.mulVec x i)
  let v : ι → ℝ := fun i => σ i (A.mulVec y i)

  have hrow (i : ι) : ‖A.mulVec x i - A.mulVec y i‖ ≤ ∑ j, p i j := by
    calc
      ‖A.mulVec x i - A.mulVec y i‖ = ‖∑ j, A i j * (x j - y j)‖ := by
        change ‖(∑ j, A i j * x j) - (∑ j, A i j * y j)‖ = _
        simp only [mul_sub, Finset.sum_sub_distrib]
      _ ≤ ∑ j, ‖A i j * (x j - y j)‖ := norm_sum_le _ _
      _ = ∑ j, p i j := by simp only [p, norm_mul]

  have hnode (i : ι) : ‖u i + d i - v i‖ ≤ (∑ j, p i j) + ‖d i‖ := by
    calc
      ‖u i + d i - v i‖ = ‖(u i - v i) + d i‖ := by
        rw [show u i + d i - v i = (u i - v i) + d i by ring]
      _ ≤ ‖u i - v i‖ + ‖d i‖ := norm_add_le _ _
      _ ≤ _ := add_le_add
        ((hσ i (A.mulVec x i) (A.mulVec y i)).trans (hrow i)) le_rfl

  have hweights : (∑ i, ∑ j, p i j) ≤ ρ * l1Error x y := by
    calc
      (∑ i, ∑ j, p i j) = ∑ j, ∑ i, p i j := by rw [Finset.sum_comm]
      _ = ∑ j, (∑ i, ‖A i j‖) * ‖x j - y j‖ := by
        simp only [p, Finset.sum_mul]
      _ ≤ ∑ j, ρ * ‖x j - y j‖ :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (hcol j) (norm_nonneg _)
      _ = ρ * l1Error x y := by rw [l1Error, Finset.mul_sum]

  calc
    (∑ i, ‖u i + d i - v i‖) ≤ ∑ i, ((∑ j, p i j) + ‖d i‖) :=
      Finset.sum_le_sum fun i _ => hnode i
    _ = (∑ i, ∑ j, p i j) + (∑ i, ‖d i‖) := by rw [Finset.sum_add_distrib]
    _ ≤ ρ * l1Error x y + ε := add_le_add hweights hd

/-- Tracking bound for a time-varying network. `x` receives the additive
perturbation; `y` uses the same weights and node maps without it. -/
theorem noisy_network_sharp
    (A : ℕ → Matrix ι ι ℝ) (σ : ℕ → ι → ℝ → ℝ)
    (x y d : ℕ → ι → ℝ) {ρ ε : ℝ}
    (hρ : 0 ≤ ρ) (hlt : ρ < 1)
    (hcol : ∀ k j, (∑ i, ‖A k i j‖) ≤ ρ)
    (hσ : ∀ k i u v, ‖σ k i u - σ k i v‖ ≤ ‖u - v‖)
    (hd : ∀ k, (∑ i, ‖d k i‖) ≤ ε)
    (hx : ∀ k, x (k + 1) = fun i => σ k i ((A k).mulVec (x k) i) + d k i)
    (hy : ∀ k, y (k + 1) = fun i => σ k i ((A k).mulVec (y k) i))
    (n : ℕ) :
    l1Error (x n) (y n) ≤
      ρ ^ n * l1Error (x 0) (y 0) + (1 - ρ ^ n) * (ε / (1 - ρ)) := by
  refine comparison_sharp (e := fun k => l1Error (x k) (y k))
    hρ hlt le_rfl ?_ n
  intro k
  change l1Error (x (k + 1)) (y (k + 1)) ≤ ρ * l1Error (x k) (y k) + ε
  rw [hx k, hy k]
  exact noisy_layer_step (A k) (σ k) (x k) (y k) (d k)
    (hcol k) (hσ k) (hd k)

end Network
end DiscreteControlCertificate
```

The network result requires finiteness but not nonemptiness. Its perturbation hypothesis already implies \(0\le\varepsilon\), since it bounds a sum of norms. With equal initial states the certificate reduces to \((1-\rho^n)F\); it does not assert that the tracking error converges or that any physical implementation meets the perturbation budget.

**Verification status:** I used the supplied Mathlib source declarations, but had no Lean process or external parallel API runner here. To check the file in the pinned checkout, save it as `DiscreteControlCertificate.lean` and run `lake env lean DiscreteControlCertificate.lean`.