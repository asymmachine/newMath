import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace LeanMathContribution

def finiteAffineCount (p : ℕ) [NeZero p] : ℕ :=
  ((Finset.univ : Finset (ZMod p × ZMod p)).filter
    (fun z => z.1 ^ 3 - z.1 ^ 2 - z.2 ^ 2 - z.2 = 0)).card

theorem affine_count_two : finiteAffineCount 2 = 4 := by decide

theorem affine_count_three : finiteAffineCount 3 = 4 := by decide

theorem affine_count_five : finiteAffineCount 5 = 4 := by decide

theorem affine_count_seven : finiteAffineCount 7 = 9 := by decide

theorem affine_count_eleven : finiteAffineCount 11 = 10 := by decide

theorem affine_count_thirteen : finiteAffineCount 13 = 9 := by decide

end LeanMathContribution
