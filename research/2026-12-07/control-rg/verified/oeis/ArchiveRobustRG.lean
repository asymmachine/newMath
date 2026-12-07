import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
/-
Copyright (c) 2026 Woomou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Woomou
-/

/-!
# Renormalization Group Universality on the Stable Manifold

This file formalizes renormalization group (RG) universality on the stable manifold of a critical
fixed point via the Banach contraction mapping theorem (`ContractingWith` in Mathlib).

## Main definitions

* `Mathmatica.RGUniversality.ContractingRGFlow`: a renormalization group operator `R : S → S`
  acting as a contraction with constant `K < 1` on a nonempty complete metric space `S` modeling
  the stable manifold of critical systems.
* `Mathmatica.RGUniversality.ContractingRGFlow.universalFixedPoint`: the unique universal RG fixed
  point on `S`, obtained directly from `ContractingWith.fixedPoint`.

## Main results

* `Mathmatica.RGUniversality.ContractingRGFlow.universalFixedPoint_isFixedPt` and
  `Mathmatica.RGUniversality.ContractingRGFlow.eq_universalFixedPoint_of_isFixedPt`: existence and
  uniqueness of the universal fixed point.
* `Mathmatica.RGUniversality.rg_erases_microscopic_details`: for any two microscopic models
  `f₁, f₂ : S`, the distance between their RG iterates decays geometrically at rate `K ^ k` and
  converges to `0`.
* `Mathmatica.RGUniversality.rg_observable_universality`: for any macroscopic observable
  `Obs : S → ℝ` continuous at the universal fixed point `g` (such as a functional determining a
  Feigenbaum scaling constant), the RG flow starting from any microscopic model `f : S` converges
  to the same universal constant `Obs g`.

## References

* M. J. Feigenbaum, *Quantitative universality for a class of nonlinear transformations*,
  J. Stat. Phys. 19 (1978), 25–52.
* K. G. Wilson, *Renormalization group and critical phenomena*, Phys. Rev. B 4 (1971), 3174–3205.
-/

open Filter Function
open scoped Topology

namespace Mathmatica.RGUniversality

/-- A renormalization group flow restricted to a stable manifold `S` (modeled as a nonempty
complete metric space), given by a contracting RG operator `R : S → S` with contraction constant
`K < 1`. -/
structure ContractingRGFlow (S : Type*) [MetricSpace S] [CompleteSpace S] [Nonempty S] where
  /-- The renormalization group operator acting on the stable manifold. -/
  R : S → S
  /-- The contraction constant strictly less than `1`. -/
  K : NNReal
  /-- Proof that `R` is a contraction with constant `K`. -/
  hK : ContractingWith K R

namespace ContractingRGFlow

variable {S : Type*} [MetricSpace S] [CompleteSpace S] [Nonempty S]
variable (flow : ContractingRGFlow S)

/-- The unique universal fixed point of a contracting renormalization group flow on `S`. -/
noncomputable def universalFixedPoint : S :=
  flow.hK.fixedPoint flow.R

/-- The universal fixed point is invariant under the renormalization group operator `R`. -/
theorem universalFixedPoint_isFixedPt : IsFixedPt flow.R flow.universalFixedPoint :=
  flow.hK.fixedPoint_isFixedPt

/-- Any fixed point of the renormalization group operator `R` on `S` coincides with
`universalFixedPoint`. -/
theorem eq_universalFixedPoint_of_isFixedPt {g : S} (hg : IsFixedPt flow.R g) :
    g = flow.universalFixedPoint :=
  flow.hK.fixedPoint_unique hg

/-- Every RG trajectory on the stable manifold converges to the universal fixed point. -/
theorem tendsto_iterate_universalFixedPoint (f : S) :
    Tendsto (fun k => flow.R^[k] f) atTop (𝓝 flow.universalFixedPoint) :=
  flow.hK.tendsto_iterate_fixedPoint f

/-- A priori geometric error bound for convergence of RG iterates to the universal fixed point. -/
theorem apriori_dist_iterate_universalFixedPoint_le (f : S) (k : ℕ) :
    dist (flow.R^[k] f) flow.universalFixedPoint ≤
      dist f (flow.R f) * (flow.K : ℝ) ^ k / (1 - (flow.K : ℝ)) :=
  flow.hK.apriori_dist_iterate_fixedPoint_le f k

/-- Under `k` iterations of a contracting RG operator, the distance between any two microscopic
models contracts by at least `(K : ℝ) ^ k`. -/
theorem dist_iterate_le (f₁ f₂ : S) (k : ℕ) :
    dist (flow.R^[k] f₁) (flow.R^[k] f₂) ≤ (flow.K : ℝ) ^ k * dist f₁ f₂ := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', pow_succ', mul_assoc]
    calc
      dist (flow.R (flow.R^[k] f₁)) (flow.R (flow.R^[k] f₂))
          ≤ (flow.K : ℝ) * dist (flow.R^[k] f₁) (flow.R^[k] f₂) :=
        flow.hK.dist_le_mul (flow.R^[k] f₁) (flow.R^[k] f₂)
      _ ≤ (flow.K : ℝ) * ((flow.K : ℝ) ^ k * dist f₁ f₂) :=
        mul_le_mul_of_nonneg_left ih flow.K.coe_nonneg

end ContractingRGFlow

section Universality

variable {S : Type*} [MetricSpace S] [CompleteSpace S] [Nonempty S]

/-- **RG Erases Microscopic Details (Geometric Convergence Theorem).**
For any two microscopic initial models `f₁, f₂ : S` on the stable manifold, the distance between
their RG iterates decays geometrically at rate `K ^ k` and converges to `0`. -/
theorem rg_erases_microscopic_details (flow : ContractingRGFlow S) (f₁ f₂ : S) :
    (∀ k : ℕ, dist (flow.R^[k] f₁) (flow.R^[k] f₂) ≤ (flow.K : ℝ) ^ k * dist f₁ f₂) ∧
      Tendsto (fun k => dist (flow.R^[k] f₁) (flow.R^[k] f₂)) atTop (𝓝 0) := by
  refine ⟨fun k => flow.dist_iterate_le f₁ f₂ k, ?_⟩
  have hK_lt_one : (flow.K : ℝ) < 1 := NNReal.coe_lt_one.mpr flow.hK.1
  have h_geom : Tendsto (fun k => (flow.K : ℝ) ^ k * dist f₁ f₂) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one flow.K.coe_nonneg hK_lt_one).mul_const (dist f₁ f₂)
  exact squeeze_zero (fun k => dist_nonneg) (fun k => flow.dist_iterate_le f₁ f₂ k) h_geom

/-- **RG Observable Universality Theorem.**
For any macroscopic observable `Obs : S → ℝ` continuous at the universal fixed point `g`, the RG
flow starting from any microscopic initial model `f : S` converges to the same universal constant
`Obs g`. -/
theorem rg_observable_universality (flow : ContractingRGFlow S) (Obs : S → ℝ)
    (hObs : ContinuousAt Obs flow.universalFixedPoint) (f : S) :
    Tendsto (fun k => Obs (flow.R^[k] f)) atTop (𝓝 (Obs flow.universalFixedPoint)) :=
  hObs.tendsto.comp (flow.tendsto_iterate_universalFixedPoint f)

/-- Any two microscopic initial models `f₁, f₂ : S` share the same universal RG limit for every
macroscopic observable continuous at the universal fixed point, so their observable discrepancy
vanishes in the RG limit. -/
theorem rg_observable_diff_tendsto_zero (flow : ContractingRGFlow S) (Obs : S → ℝ)
    (hObs : ContinuousAt Obs flow.universalFixedPoint) (f₁ f₂ : S) :
    Tendsto (fun k => Obs (flow.R^[k] f₁) - Obs (flow.R^[k] f₂)) atTop (𝓝 0) := by
  simpa only [sub_self] using
    (rg_observable_universality flow Obs hObs f₁).sub
      (rg_observable_universality flow Obs hObs f₂)

end Universality

end Mathmatica.RGUniversality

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
namespace Mathmatica.RGUniversality

variable {S : Type*} [MetricSpace S] [CompleteSpace S] [Nonempty S]

open scoped NNReal

/-- A local implementation defect induces a scalar tracking recurrence. -/
theorem inexact_step_error_le (flow : ContractingRGFlow S) (x : ℕ → S)
    (ε : ℕ → ℝ) (hε : ∀ k, dist (x (k + 1)) (flow.R (x k)) ≤ ε k) (k : ℕ) :
    dist (x (k + 1)) flow.universalFixedPoint ≤
      (flow.K : ℝ) * dist (x k) flow.universalFixedPoint + ε k := by
  have hg : flow.R flow.universalFixedPoint = flow.universalFixedPoint :=
    flow.universalFixedPoint_isFixedPt
  calc
    dist (x (k + 1)) flow.universalFixedPoint ≤
        dist (x (k + 1)) (flow.R (x k)) +
          dist (flow.R (x k)) flow.universalFixedPoint := dist_triangle _ _ _
    _ ≤ ε k + (flow.K : ℝ) * dist (x k) flow.universalFixedPoint := by
      apply add_le_add (hε k)
      simpa only [hg] using flow.hK.dist_le_mul (x k) flow.universalFixedPoint
    _ = _ := add_comm _ _

/-- Quantitative extension of the existing exact RG universality theorem. -/
theorem inexact_iterate_sharp (flow : ContractingRGFlow S) (x : ℕ → S) (ε : ℝ)
    (hε : ∀ k, dist (x (k + 1)) (flow.R (x k)) ≤ ε) (n : ℕ) :
    dist (x n) flow.universalFixedPoint ≤
      (flow.K : ℝ)^n * dist (x 0) flow.universalFixedPoint +
        (1 - (flow.K : ℝ)^n) * (ε / (1 - (flow.K : ℝ))) := by
  exact DiscreteControlCertificate.comparison_sharp
    (e := fun k => dist (x k) flow.universalFixedPoint) (ε := ε)
    (a := dist (x 0) flow.universalFixedPoint) flow.K.coe_nonneg
    (NNReal.coe_lt_one.mpr flow.hK.1) le_rfl
    (inexact_step_error_le flow x (fun _ => ε) hε) n

theorem inexact_iterate_floor (flow : ContractingRGFlow S) (x : ℕ → S)
    (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ∀ k, dist (x (k + 1)) (flow.R (x k)) ≤ ε) (n : ℕ) :
    dist (x n) flow.universalFixedPoint ≤
      (flow.K : ℝ)^n * dist (x 0) flow.universalFixedPoint + ε / (1 - (flow.K : ℝ)) := by
  exact DiscreteControlCertificate.comparison_floor
    (e := fun k => dist (x k) flow.universalFixedPoint) (ε := ε)
    (a := dist (x 0) flow.universalFixedPoint) flow.K.coe_nonneg
    (NNReal.coe_lt_one.mpr flow.hK.1) hε0 le_rfl
    (inexact_step_error_le flow x (fun _ => ε) hε) n

theorem inexact_observable_floor {Y : Type*} [PseudoMetricSpace Y]
    (flow : ContractingRGFlow S) (x : ℕ → S) (Obs : S → Y) {L : ℝ≥0}
    (hObs : LipschitzWith L Obs) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ∀ k, dist (x (k + 1)) (flow.R (x k)) ≤ ε) (n : ℕ) :
    dist (Obs (x n)) (Obs flow.universalFixedPoint) ≤
      (L : ℝ) * ((flow.K : ℝ)^n * dist (x 0) flow.universalFixedPoint +
        ε / (1 - (flow.K : ℝ))) :=
  (hObs.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
    (inexact_iterate_floor flow x ε hε0 hε n) L.coe_nonneg)

end Mathmatica.RGUniversality
#print axioms Mathmatica.RGUniversality.inexact_observable_floor
