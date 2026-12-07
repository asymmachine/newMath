import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

open scoped NNReal

namespace TauCeti.IsingDecimation

noncomputable section

open Function

/-- The real closed ball centered at zero, written using absolute value. -/
abbrev State (r : ℝ≥0) := {t : ℝ // |t| ≤ (r : ℝ)}

/-- The metric is inherited from `ℝ` through the subtype. -/
example (r : ℝ≥0) : MetricSpace (State r) := inferInstance

def origin (r : ℝ≥0) : State r :=
  ⟨0, by simpa using r.coe_nonneg⟩

@[simp]
theorem origin_val (r : ℝ≥0) : (origin r : ℝ) = 0 := rfl

instance instNonemptyState (r : ℝ≥0) : Nonempty (State r) :=
  ⟨origin r⟩

instance instCompleteSpaceState (r : ℝ≥0) : CompleteSpace (State r) :=
  (isClosed_le continuous_abs continuous_const :
    IsClosed {t : ℝ | |t| ≤ (r : ℝ)}).completeSpace_coe

/-- Preservation actually needs only `r ≤ 1`. -/
theorem square_mem (r : ℝ≥0) (hr : (r : ℝ) ≤ 1)
    {t : ℝ} (ht : |t| ≤ (r : ℝ)) :
    |t ^ 2| ≤ (r : ℝ) := by
  calc
    |t ^ 2| = |t| * |t| := by rw [pow_two, abs_mul]
    _ ≤ (r : ℝ) * (r : ℝ) :=
      mul_le_mul ht ht (abs_nonneg t) r.coe_nonneg
    _ ≤ (r : ℝ) := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hr r.coe_nonneg

/-- Normalized zero-field Ising decimation on the closed coupling ball. -/
def decimation (r : ℝ≥0) (hr : (r : ℝ) < 1 / 2)
    (t : State r) : State r :=
  ⟨(t : ℝ) ^ 2, square_mem r (by linarith) t.property⟩

@[simp]
theorem decimation_val (r : ℝ≥0) (hr : (r : ℝ) < 1 / 2)
    (t : State r) :
    (decimation r hr t : ℝ) = (t : ℝ) ^ 2 := rfl

@[simp]
theorem decimation_origin (r : ℝ≥0) (hr : (r : ℝ) < 1 / 2) :
    decimation r hr (origin r) = origin r := by
  apply Subtype.ext
  simp [decimation, origin]

theorem lipschitz_decimation (r : ℝ≥0) (hr : (r : ℝ) < 1 / 2) :
    LipschitzWith (2 * r) (decimation r hr) := by
  refine LipschitzWith.of_dist_le_mul ?_
  intro x y
  change
    dist ((x : ℝ) ^ 2) ((y : ℝ) ^ 2) ≤
      ((2 * r : ℝ≥0) : ℝ) * dist (x : ℝ) (y : ℝ)
  simp only [Real.dist_eq]
  have hsum :
      |(x : ℝ) + (y : ℝ)| ≤ (r : ℝ) + (r : ℝ) :=
    (abs_add_le (x : ℝ) (y : ℝ)).trans
      (add_le_add x.property y.property)
  calc
    |(x : ℝ) ^ 2 - (y : ℝ) ^ 2|
        = |(x : ℝ) - (y : ℝ)| * |(x : ℝ) + (y : ℝ)| := by
          rw [← abs_mul]
          congr 1
          ring
    _ ≤ |(x : ℝ) - (y : ℝ)| * ((r : ℝ) + (r : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = ((2 * r : ℝ≥0) : ℝ) * |(x : ℝ) - (y : ℝ)| := by
      push_cast
      ring

theorem contracting_decimation (r : ℝ≥0) (hr : (r : ℝ) < 1 / 2) :
    ContractingWith (2 * r) (decimation r hr) := by
  constructor
  · have h : (2 : ℝ) * (r : ℝ) < 1 := by linarith
    exact_mod_cast h
  · exact lipschitz_decimation r hr

/-- Exact finite-time coupling orbit, including iteration zero. -/
theorem iterate_val (r : ℝ≥0) (hr : (r : ℝ) < 1 / 2)
    (t : State r) (n : ℕ) :
    ((decimation r hr)^[n] t : ℝ) = (t : ℝ) ^ (2 ^ n) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      change
        (((decimation r hr)^[n] t : ℝ) ^ 2) =
          (t : ℝ) ^ (2 ^ (n + 1))
      rw [ih, ← pow_mul, Nat.pow_succ]

/-- At radius zero the state space is a singleton. -/
theorem state_zero (t : State 0) : t = origin 0 := by
  apply Subtype.ext
  change (t : ℝ) = 0
  apply abs_eq_zero.mp
  exact le_antisymm (by simpa using t.property) (abs_nonneg _)

/-- The zero-radius case has contraction constant exactly zero. -/
theorem contracting_decimation_zero :
    ContractingWith 0 (decimation 0 (by norm_num)) := by
  simpa only [mul_zero] using
    (contracting_decimation 0 (by norm_num))

end

end TauCeti.IsingDecimation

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

namespace Mathmatica.RGUniversality.Ising

noncomputable section

open Filter Function
open scoped Topology
open TauCeti.IsingDecimation

/-- The concrete Ising instance of the user's existing RG structure. -/
def flow (r : ℝ≥0) (hr : (r : ℝ) < 1 / 2) :
    ContractingRGFlow (State r) where
  R := decimation r hr
  K := 2 * r
  hK := contracting_decimation r hr

@[simp]
theorem flow_K_val (r : ℝ≥0) (hr : (r : ℝ) < 1 / 2) :
    ((flow r hr).K : ℝ) = 2 * (r : ℝ) := by
  simp [flow]

/-- Identification uses the user's fixed-point uniqueness theorem. -/
theorem universalFixedPoint_eq_origin
    (r : ℝ≥0) (hr : (r : ℝ) < 1 / 2) :
    (flow r hr).universalFixedPoint = origin r := by
  symm
  exact (flow r hr).eq_universalFixedPoint_of_isFixedPt
    (decimation_origin r hr)

theorem universalFixedPoint_val
    (r : ℝ≥0) (hr : (r : ℝ) < 1 / 2) :
    ((flow r hr).universalFixedPoint : ℝ) = 0 := by
  simp only [universalFixedPoint_eq_origin, origin_val]

/-- The user's iteration is exactly repeated squaring of the coupling. -/
theorem orbit_val (r : ℝ≥0) (hr : (r : ℝ) < 1 / 2)
    (t : State r) (n : ℕ) :
    ((flow r hr).R^[n] t : ℝ) = (t : ℝ) ^ (2 ^ n) :=
  iterate_val r hr t n

/-- Direct specialization of the user's geometric estimate. -/
theorem orbit_dist_le (r : ℝ≥0) (hr : (r : ℝ) < 1 / 2)
    (x y : State r) (n : ℕ) :
    dist ((flow r hr).R^[n] x) ((flow r hr).R^[n] y) ≤
      (2 * (r : ℝ)) ^ n * dist x y := by
  simpa only [flow_K_val r hr] using
    (flow r hr).dist_iterate_le x y n

/-- Only continuity at zero in the state space is required. -/
theorem observable_universality
    (r : ℝ≥0) (hr : (r : ℝ) < 1 / 2)
    (Obs : State r → ℝ)
    (hObs : ContinuousAt Obs (origin r)) (t : State r) :
    Tendsto (fun n => Obs ((flow r hr).R^[n] t))
      atTop (𝓝 (Obs (origin r))) := by
  have hObs' :
      ContinuousAt Obs (flow r hr).universalFixedPoint := by
    simpa only [universalFixedPoint_eq_origin r hr] using hObs
  simpa only [universalFixedPoint_eq_origin r hr] using
    (rg_observable_universality (flow r hr) Obs hObs' t)

/-- Real-valued observables applied to the explicit coupling orbit. -/
theorem coupling_observable_universality
    (r : ℝ≥0) (hr : (r : ℝ) < 1 / 2)
    (F : ℝ → ℝ) (hF : ContinuousAt F 0) (t : State r) :
    Tendsto (fun n => F ((t : ℝ) ^ (2 ^ n)))
      atTop (𝓝 (F 0)) := by
  have hObs :
      ContinuousAt (fun s : State r => F (s : ℝ)) (origin r) :=
    by
      have hv : ContinuousAt (fun s : State r => (s : ℝ)) (origin r) :=
        continuous_subtype_val.continuousAt
      exact hF.comp_of_eq hv (origin_val r)
  simpa only [orbit_val, origin_val] using
    (observable_universality r hr
      (fun s : State r => F (s : ℝ)) hObs t)

/-- Coordinate convergence is itself an observable corollary. -/
theorem coupling_tendsto_zero
    (r : ℝ≥0) (hr : (r : ℝ) < 1 / 2) (t : State r) :
    Tendsto (fun n => (t : ℝ) ^ (2 ^ n)) atTop (𝓝 0) := by
  simpa using
    (coupling_observable_universality r hr
      (fun x : ℝ => x) continuousAt_id t)

end

end Mathmatica.RGUniversality.Ising

#print axioms TauCeti.IsingDecimation.contracting_decimation
#print axioms Mathmatica.RGUniversality.Ising.universalFixedPoint_val
#print axioms Mathmatica.RGUniversality.Ising.coupling_observable_universality
