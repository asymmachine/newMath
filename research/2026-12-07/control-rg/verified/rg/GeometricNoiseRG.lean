import Mathmatica.RobustRGUniversality
import Mathmatica.VanishingNoiseRG
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic

open Finset Filter Function
open scoped Topology

namespace Mathmatica.RGUniversality

noncomputable def errorKernel (n : ℕ) (a b : ℝ) : ℝ :=
  ∑ j ∈ range n, a ^ (n - 1 - j) * b ^ j

private theorem errorKernel_succ (n : ℕ) (a b : ℝ) :
    errorKernel (n + 1) a b = a * errorKernel n a b + b ^ n := by
  unfold errorKernel
  rw [sum_range_succ]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  have h : n - j = (n - 1 - j) + 1 := by have := mem_range.mp hj; omega
  rw [h, pow_succ]
  ring

private theorem geometric_forcing_bound {e : ℕ → ℝ} {a b C E : ℝ}
    (ha : 0 ≤ a) (h0 : e 0 ≤ E)
    (hstep : ∀ n, e (n + 1) ≤ a * e n + C * b ^ n) (n : ℕ) :
    e n ≤ a ^ n * E + C * errorKernel n a b := by
  induction n with
  | zero => simpa [errorKernel] using h0
  | succ n ih =>
    calc
      e (n + 1) ≤ a * e n + C * b ^ n := hstep n
      _ ≤ a * (a ^ n * E + C * errorKernel n a b) + C * b ^ n :=
        add_le_add (mul_le_mul_of_nonneg_left ih ha) le_rfl
      _ = _ := by rw [errorKernel_succ, pow_succ]; ring

variable {S : Type*} [MetricSpace S] [CompleteSpace S] [Nonempty S]

theorem inexact_geometric_tracking (flow : ContractingRGFlow S) (x : ℕ → S)
    (C θ : ℝ) (hdef : ∀ n, dist (x (n + 1)) (flow.R (x n)) ≤ C * θ ^ n)
    (n : ℕ) :
    dist (x n) flow.universalFixedPoint ≤
      (flow.K : ℝ)^n * dist (x 0) flow.universalFixedPoint +
        C * errorKernel n (flow.K : ℝ) θ := by
  exact geometric_forcing_bound (e := fun k => dist (x k) flow.universalFixedPoint)
    flow.K.coe_nonneg le_rfl
    (inexact_step_error_le flow x (fun k => C * θ ^ k) hdef) n

theorem errorKernel_closed {a b : ℝ} (h : a ≠ b) (n : ℕ) :
    errorKernel n a b = (a ^ n - b ^ n) / (a - b) := by
  calc
    errorKernel n a b = ∑ i ∈ range n, b ^ i * a ^ (n - 1 - i) := by
      simp only [errorKernel, mul_comm]
    _ = ∑ i ∈ range n, a ^ i * b ^ (n - 1 - i) := (geom_sum₂_comm a b n).symm
    _ = _ := geom₂_sum h n

theorem errorKernel_resonant (a : ℝ) (n : ℕ) :
    errorKernel n a a = (n : ℝ) * a ^ (n - 1) := by
  simpa only [errorKernel, mul_comm] using geom_sum₂_self a n

theorem inexact_geometric_closed (flow : ContractingRGFlow S) (x : ℕ → S)
    (C θ : ℝ) (hθ : (flow.K : ℝ) ≠ θ)
    (hdef : ∀ n, dist (x (n + 1)) (flow.R (x n)) ≤ C * θ ^ n) (n : ℕ) :
    dist (x n) flow.universalFixedPoint ≤
      (flow.K : ℝ)^n * dist (x 0) flow.universalFixedPoint +
        C * (((flow.K : ℝ)^n - θ ^ n) / ((flow.K : ℝ) - θ)) := by
  simpa only [errorKernel_closed hθ] using inexact_geometric_tracking flow x C θ hdef n

theorem inexact_geometric_resonant (flow : ContractingRGFlow S) (x : ℕ → S)
    (C : ℝ) (hdef : ∀ n,
      dist (x (n + 1)) (flow.R (x n)) ≤ C * (flow.K : ℝ) ^ n) (n : ℕ) :
    dist (x n) flow.universalFixedPoint ≤
      (flow.K : ℝ)^n * dist (x 0) flow.universalFixedPoint +
        C * (n : ℝ) * (flow.K : ℝ) ^ (n - 1) := by
  simpa only [errorKernel_resonant, mul_assoc] using
    inexact_geometric_tracking flow x C (flow.K : ℝ) hdef n

theorem tendsto_of_geometric_defects (flow : ContractingRGFlow S) (x : ℕ → S)
    (C θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hdef : ∀ n, dist (x (n + 1)) (flow.R (x n)) ≤ C * θ ^ n) :
    Tendsto x atTop (𝓝 flow.universalFixedPoint) := by
  apply tendsto_of_vanishing_defects flow x (fun n => C * θ ^ n) hdef
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).const_mul C

end Mathmatica.RGUniversality