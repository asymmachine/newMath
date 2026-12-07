In `roadmap.md` §1.1, the joint weight table has rows \((1,1)\) and \((1,3)\). Normalizing the row sums gives \(\pi=(1/3,2/3)\); normalizing each row separately gives the hidden conditional \(C\). The weight table is symmetric, so the return conditional is also \(C\), **not** \(C^\mathsf{T}\). With laws acting on the left, the visible chain of §3.2 (`isReversible_visibleChain`) is therefore \(Q=CC\).

The sign check follows from the column minima \(L=(5/16,5/8)\): subtracting \(L\) from each row of \(Q\) leaves exactly \(I/16\). For \(d=(s,-s)\) the common row cancels, so \(dQ=d/16\), not \(-d/16\). Thus \(1/16\) is attained by every nonzero zero-mass row; it is not merely the upper bound \(1/2\) from the uniform floor in §4.1 (`tvDist_bind_visibleChain_pow_le`).

```lean
import Mathlib

namespace RBMStandardVisible

-- Coordinates and rows are both ordered 0, 1.
abbrev Row := ℚ × ℚ
abbrev Mat := Row × Row

def C : Mat := ((1/2, 1/2), (1/4, 3/4))
def Q : Mat := ((3/8, 5/8), (5/16, 11/16))
def piRow : Row := (1/3, 2/3)
def rate : ℚ := 1/16

-- Right multiplication of a row by a matrix stored as two rows.
def act (u : Row) (M : Mat) : Row :=
  (u.1 * M.1.1 + u.2 * M.2.1,
   u.1 * M.1.2 + u.2 * M.2.2)

def pick {α : Type*} (p : α × α) : Bool → α
  | false => p.1
  | true  => p.2

def IsLaw (u : Row) : Prop :=
  0 ≤ u.1 ∧ 0 ≤ u.2 ∧ u.1 + u.2 = 1

-- One hidden update followed by one visible update.
theorem conditional_square : (act C.1 C, act C.2 C) = Q := by
  apply Prod.ext <;> apply Prod.ext <;> norm_num [act, C, Q]

theorem q_row_law (i : Bool) : IsLaw (pick Q i) := by
  cases i <;> norm_num [IsLaw, pick, Q]

theorem pi_law : IsLaw piRow := by
  norm_num [IsLaw, piRow]

theorem stationary : act piRow Q = piRow := by
  apply Prod.ext <;> norm_num [act, piRow, Q]

-- All four singleton balance equations, including the two diagonal ones.
theorem detailed_balance (i j : Bool) :
    pick piRow i * pick (pick Q i) j =
      pick piRow j * pick (pick Q j) i := by
  cases i <;> cases j <;> norm_num [pick, piRow, Q]

def signed (s : ℚ) : Row := (s, -s)
def scale (a : ℚ) (u : Row) : Row := (a * u.1, a * u.2)
def l1 (u : Row) : ℚ := |u.1| + |u.2|

-- This identity tests the sign before taking absolute values.
theorem signed_step (s : ℚ) :
    act (signed s) Q = signed (rate * s) := by
  apply Prod.ext <;> dsimp only [act, signed, Q, rate] <;> ring

-- Left eigenvalue in row convention, with an explicit nonzero witness.
theorem rate_left_eigenvalue :
    ∃ u : Row, u ≠ (0, 0) ∧ act u Q = scale rate u := by
  refine ⟨signed 1, ?_, ?_⟩
  · intro h
    have h0 : (1 : ℚ) = 0 := congrArg Prod.fst h
    norm_num at h0
  · rw [signed_step]
    apply Prod.ext <;> dsimp only [scale, signed] <;> ring

theorem l1_signed (s : ℚ) : l1 (signed s) = 2 * |s| := by
  simp [l1, signed, two_mul]

theorem signed_l1_step (s : ℚ) :
    l1 (act (signed s) Q) = rate * l1 (signed s) := by
  have hr : 0 ≤ rate := by norm_num [rate]
  simp only [signed_step, l1_signed, abs_mul, abs_of_nonneg hr] <;> ring

theorem l1_step_of_mass_zero (u : Row) (hu : u.1 + u.2 = 0) :
    l1 (act u Q) = rate * l1 u := by
  rcases u with ⟨x, y⟩
  change x + y = 0 at hu
  have hy : y = -x := by linarith
  subst y
  exact signed_l1_step x

def diff (u v : Row) : Row := (u.1 - v.1, u.2 - v.2)

-- For laws this is the event-distance convention: roadmap tvDist / 2.
def eventTV (u v : Row) : ℚ := l1 (diff u v) / 2

theorem diff_step (u v : Row) :
    diff (act u Q) (act v Q) = act (diff u v) Q := by
  apply Prod.ext <;> dsimp only [diff, act] <;> ring

theorem eventTV_step (u v : Row) (hm : u.1 + u.2 = v.1 + v.2) :
    eventTV (act u Q) (act v Q) = rate * eventTV u v := by
  have hz : (diff u v).1 + (diff u v).2 = 0 := by
    dsimp only [diff]
    linarith
  unfold eventTV
  rw [diff_step, l1_step_of_mass_zero (diff u v) hz]
  ring

-- A ratio alone cannot catch a missing factor of two. Test absolute values.
theorem point_mass_zero_check :
    eventTV (1, 0) piRow = 2/3 ∧
    l1 (diff (act (1, 0) Q) piRow) = 1/12 ∧
    eventTV (act (1, 0) Q) piRow = 1/24 := by
  norm_num [eventTV, l1, diff, act, Q, piRow]

end RBMStandardVisible
```

The last test distinguishes the two conventions: after one step from state \(0\), the signed difference from stationarity is \((1/24,-1/24)\), so its \(\ell^1\) norm is \(1/12\) while its largest absolute event difference is \(1/24\). The module concerns rational rows and singleton balance, not Mathlib measure kernels. It targets Lean 4.33.1 with Mathlib; no compilation log is available, so no successful build is claimed.