import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic

namespace LeanMathContribution

theorem infinite_squarefree : (Set.ofPred (Squarefree : ℕ → Prop)).Infinite := by
  apply Nat.infinite_setOfPred_prime.mono
  intro p hp
  exact hp.squarefree

theorem squarefree_nth (n : ℕ) : Squarefree (Nat.nth Squarefree n) :=
  Nat.nth_mem_of_infinite infinite_squarefree n

theorem positive_squarefree_nth (n : ℕ) : 0 < Nat.nth Squarefree n :=
  Nat.pos_of_ne_zero (squarefree_nth n).ne_zero

/-- The original sequence uses `n-1`; the value remains positive and squarefree even at n=0. -/
theorem original_argument_valid (n : ℕ) :
    Squarefree (Nat.nth Squarefree (n - 1)) ∧ 0 < Nat.nth Squarefree (n - 1) :=
  ⟨squarefree_nth _, positive_squarefree_nth _⟩

end LeanMathContribution
