import Mathmatica.RGUniversality
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic

namespace Mathmatica.RGUniversality
open Finset
private theorem comparison_sum {e : ℕ → ℝ} {ρ ε a : ℝ}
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
private theorem comparison_sharp {e : ℕ → ℝ} {ρ ε a : ℝ}
    (hρ : 0 ≤ ρ) (hlt : ρ < 1) (hinit : e 0 ≤ a)
    (hstep : ∀ k, e (k + 1) ≤ ρ * e k + ε) (n : ℕ) :
    e n ≤ ρ ^ n * a + (1 - ρ ^ n) * (ε / (1 - ρ)) := by
  have hd : 1 - ρ ≠ 0 := (sub_pos.mpr hlt).ne'
  calc
    e n ≤ ρ ^ n * a + ε * (∑ k ∈ range n, ρ ^ k) :=
      comparison_sum hρ hinit hstep n
    _ = ρ ^ n * a + (1 - ρ ^ n) * (ε / (1 - ρ)) := by
      rw [← geom_sum_mul_neg ρ n]
      field_simp [hd]

/-- A decaying initial-error term plus a time-independent disturbance term. -/
private theorem comparison_floor {e : ℕ → ℝ} {ρ ε a : ℝ}
    (hρ : 0 ≤ ρ) (hlt : ρ < 1) (hε : 0 ≤ ε) (hinit : e 0 ≤ a)
    (hstep : ∀ k, e (k + 1) ≤ ρ * e k + ε) (n : ℕ) :
    e n ≤ ρ ^ n * a + ε / (1 - ρ) := by
  have hF : 0 ≤ ε / (1 - ρ) := div_nonneg hε (sub_pos.mpr hlt).le
  have htail : (1 - ρ ^ n) * (ε / (1 - ρ)) ≤ ε / (1 - ρ) := by
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right (sub_le_self (1 : ℝ) (pow_nonneg hρ n)) hF)
  exact (comparison_sharp hρ hlt hinit hstep n).trans (add_le_add le_rfl htail)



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
  exact comparison_sharp
    (e := fun k => dist (x k) flow.universalFixedPoint) (ε := ε)
    (a := dist (x 0) flow.universalFixedPoint) flow.K.coe_nonneg
    (NNReal.coe_lt_one.mpr flow.hK.1) le_rfl
    (inexact_step_error_le flow x (fun _ => ε) hε) n

theorem inexact_iterate_floor (flow : ContractingRGFlow S) (x : ℕ → S)
    (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ∀ k, dist (x (k + 1)) (flow.R (x k)) ≤ ε) (n : ℕ) :
    dist (x n) flow.universalFixedPoint ≤
      (flow.K : ℝ)^n * dist (x 0) flow.universalFixedPoint + ε / (1 - (flow.K : ℝ)) := by
  exact comparison_floor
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