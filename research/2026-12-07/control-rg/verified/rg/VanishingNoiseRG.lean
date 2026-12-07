import Mathmatica.RobustRGUniversality
import Mathlib.Tactic

open Filter Function
open scoped Topology

namespace Mathmatica.RGUniversality

variable {S : Type*} [MetricSpace S] [CompleteSpace S] [Nonempty S]

/-- Vanishing implementation defects preserve the existing universal RG limit. -/
theorem tendsto_of_vanishing_defects (flow : ContractingRGFlow S)
    (x : ℕ → S) (err : ℕ → ℝ)
    (hdef : ∀ n, dist (x (n + 1)) (flow.R (x n)) ≤ err n)
    (herr : Tendsto err atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 flow.universalFixedPoint) := by
  have hK : (flow.K : ℝ) < 1 := NNReal.coe_lt_one.mpr flow.hK.1
  have hden : 0 < 1 - (flow.K : ℝ) := sub_pos.mpr hK
  apply Metric.tendsto_atTop.2
  intro ε hε
  let c : ℝ := ε * (1 - (flow.K : ℝ)) / 2
  have hc : 0 < c := div_pos (mul_pos hε hden) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 herr).2 c hc)
  have htail (k : ℕ) :
      dist (x (N + (k + 1))) (flow.R (x (N + k))) ≤ c := by
    have hn : N ≤ N + k := Nat.le_add_right N k
    simpa only [Nat.add_assoc] using (hdef (N + k)).trans (hN (N + k) hn).le
  have hgeom : Tendsto (fun k : ℕ =>
      (flow.K : ℝ)^k * dist (x N) flow.universalFixedPoint) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one flow.K.coe_nonneg hK).mul_const
        (dist (x N) flow.universalFixedPoint)
  obtain ⟨M, hM⟩ := eventually_atTop.1
    ((tendsto_order.1 hgeom).2 (ε / 2) (by linarith))
  refine ⟨N + M, ?_⟩
  intro n hn
  let k := n - N
  have hk : M ≤ k := by dsimp [k]; omega
  have hn_eq : N + k = n := by dsimp [k]; omega
  have hb := inexact_iterate_floor flow (fun j => x (N + j)) c hc.le htail k
  simp only [Nat.add_zero, hn_eq] at hb
  have hf : c / (1 - (flow.K : ℝ)) = ε / 2 := by
    dsimp [c]
    field_simp [hden.ne']
  rw [hf] at hb
  have hm := hM k hk
  linarith

/-- The prior observable-universality conclusion remains true for noisy RG runs. -/
theorem observable_tendsto_of_vanishing_defects {Y : Type*} [TopologicalSpace Y]
    (flow : ContractingRGFlow S) (x : ℕ → S) (err : ℕ → ℝ)
    (hdef : ∀ n, dist (x (n + 1)) (flow.R (x n)) ≤ err n)
    (herr : Tendsto err atTop (𝓝 0)) (Obs : S → Y)
    (hObs : ContinuousAt Obs flow.universalFixedPoint) :
    Tendsto (fun n => Obs (x n)) atTop (𝓝 (Obs flow.universalFixedPoint)) :=
  hObs.tendsto.comp (tendsto_of_vanishing_defects flow x err hdef herr)

end Mathmatica.RGUniversality