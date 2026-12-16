import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A probabilistic totalistic rule for twelve independent samples with replacement.
This is a one-step binomial average, not a finite-system orbit identity. -/
namespace TotalisticCascade

noncomputable def prob (r : ℝ) (j : ℕ) : ℝ := r * j * (12 - (j : ℝ)) / 132

theorem admissible (r : ℝ) (hr : 0 ≤ r) (cap : r ≤ 11/3) (j : Fin 13) :
    0 ≤ prob r j.val ∧ prob r j.val ≤ 1 := by
  fin_cases j <;> norm_num [prob] <;> try constructor <;> linarith

noncomputable def average (r x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 13, (Nat.choose 12 j : ℝ) * x^j * (1-x)^(12-j) * prob r j

theorem logistic (r x : ℝ) : average r x = r*x*(1-x) := by
  norm_num [average, Finset.sum_range_succ, prob, Nat.choose]
  ring
end TotalisticCascade
