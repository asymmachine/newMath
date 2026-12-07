import Mathmatica.IsingDecimation
import Mathmatica.RGUniversality

open scoped NNReal

namespace Mathmatica.RGUniversality.Ising

noncomputable section

open Filter Function
open scoped Topology
open Mathmatica.IsingDecimation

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

#print axioms Mathmatica.IsingDecimation.contracting_decimation
#print axioms Mathmatica.RGUniversality.Ising.universalFixedPoint_val
#print axioms Mathmatica.RGUniversality.Ising.coupling_observable_universality
