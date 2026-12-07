import Mathmatica.RGUniversality
import Mathmatica.BoundedFeedbackError
import Mathlib.Tactic

open scoped NNReal

namespace Mathmatica.RGUniversality

variable {S : Type*} [MetricSpace S] [CompleteSpace S] [Nonempty S]

theorem moving_equilibrium_step (flows : ℕ → ContractingRGFlow S) (x : ℕ → S)
    (ρ : ℝ≥0) (ε δ : ℝ) (hK : ∀ n, (flows n).K ≤ ρ)
    (hdef : ∀ n, dist (x (n + 1)) ((flows n).R (x n)) ≤ ε)
    (hdrift : ∀ n, dist (flows n).universalFixedPoint
      (flows (n + 1)).universalFixedPoint ≤ δ) (n : ℕ) :
    dist (x (n + 1)) (flows (n + 1)).universalFixedPoint ≤
      (ρ : ℝ) * dist (x n) (flows n).universalFixedPoint + (ε + δ) := by
  have hg : (flows n).R (flows n).universalFixedPoint =
      (flows n).universalFixedPoint := (flows n).universalFixedPoint_isFixedPt
  have hc : dist ((flows n).R (x n)) (flows n).universalFixedPoint ≤
      ((flows n).K : ℝ) * dist (x n) (flows n).universalFixedPoint := by
    simpa only [hg] using (flows n).hK.dist_le_mul (x n) (flows n).universalFixedPoint
  have hr : dist (x (n + 1)) (flows n).universalFixedPoint ≤
      ε + ((flows n).K : ℝ) * dist (x n) (flows n).universalFixedPoint :=
    (dist_triangle _ _ _).trans (add_le_add (hdef n) hc)
  have hkreal : ((flows n).K : ℝ) ≤ (ρ : ℝ) := hK n
  calc
    dist (x (n + 1)) (flows (n + 1)).universalFixedPoint ≤
        dist (x (n + 1)) (flows n).universalFixedPoint +
          dist (flows n).universalFixedPoint (flows (n + 1)).universalFixedPoint :=
      dist_triangle _ _ _
    _ ≤ (ε + ((flows n).K : ℝ) * dist (x n) (flows n).universalFixedPoint) + δ :=
      add_le_add hr (hdrift n)
    _ ≤ (ε + (ρ : ℝ) * dist (x n) (flows n).universalFixedPoint) + δ :=
      by
        have hm := mul_le_mul_of_nonneg_right hkreal
          (dist_nonneg : 0 ≤ dist (x n) (flows n).universalFixedPoint)
        linarith
    _ = _ := by ring

theorem moving_equilibrium_tracking (flows : ℕ → ContractingRGFlow S) (x : ℕ → S)
    (ρ : ℝ≥0) (hρ : ρ < 1) (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hK : ∀ n, (flows n).K ≤ ρ)
    (hdef : ∀ n, dist (x (n + 1)) ((flows n).R (x n)) ≤ ε)
    (hdrift : ∀ n, dist (flows n).universalFixedPoint
      (flows (n + 1)).universalFixedPoint ≤ δ) (n : ℕ) :
    dist (x n) (flows n).universalFixedPoint ≤
      (ρ : ℝ)^n * dist (x 0) (flows 0).universalFixedPoint +
        (ε + δ) / (1 - (ρ : ℝ)) := by
  exact DiscreteControlCertificate.comparison_floor
    (e := fun k => dist (x k) (flows k).universalFixedPoint)
    (a := dist (x 0) (flows 0).universalFixedPoint) ρ.coe_nonneg
    (NNReal.coe_lt_one.mpr hρ) (add_nonneg hε hδ) le_rfl
    (moving_equilibrium_step flows x ρ ε δ hK hdef hdrift) n

end Mathmatica.RGUniversality