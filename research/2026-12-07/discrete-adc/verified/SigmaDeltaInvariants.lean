import Mathlib.Tactic

/-!
# Woomou: two first-order error-feedback model lemmas

The index `k` labels a sample. The output at `k` uses the state at `k`,
not the updated state at `k + 1`. All sums use `Finset.range N`, hence
include sample `0` and exclude sample `N`.

The proofs reuse mathlib's ordered-field floor inequalities and
`Finset.sum_range_succ`.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Woomou.SigmaDelta

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- The output sample, i.e. `q_k`. -/
def output (Q : F → F) (u x : ℕ → F) (k : ℕ) : F :=
  Q (u k + x k)

/-- The only dynamics assumed of a supplied state sequence. -/
def IsRun (Q : F → F) (u x : ℕ → F) : Prop :=
  ∀ k : ℕ, u (k + 1) = u k + x k - output Q u x k

/-- Construct a state sequence for any input and initial state. -/
def state (Q : F → F) (x : ℕ → F) (s : F) : ℕ → F
  | 0 => s
  | n + 1 =>
    let v := state Q x s n + x n
    v - Q v

theorem state_isRun (Q : F → F) (x : ℕ → F) (s : F) :
    IsRun Q (state Q x s) x := by
  intro k
  rfl

/-- Cancellation needs no boundedness assumption on input, state, or output. -/
theorem discrepancy {Q : F → F} {u x : ℕ → F}
    (h : IsRun Q u x) (N : ℕ) :
    (∑ k ∈ Finset.range N, (output Q u x k - x k)) = u 0 - u N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, h n]
    ring

/-- This also allows other tie conventions if they have the same residual bound. -/
theorem next_of_residual_bound {Q : F → F} {u x : ℕ → F} {b : F}
    (h : IsRun Q u x) (hq : ∀ v : F, |v - Q v| ≤ b) (k : ℕ) :
    |u (k + 1)| ≤ b := by
  rw [h k]
  exact hq (u k + x k)

/-- Only the two endpoint bounds are needed to turn cancellation into a
bound on the signed mean. -/
theorem mean_of_end_bounds {Q : F → F} {u x : ℕ → F} {Δ : F}
    (h : IsRun Q u x) (N : ℕ) (hN : 0 < N)
    (h0 : |u 0| ≤ Δ / 2) (hend : |u N| ≤ Δ / 2) :
    |(∑ k ∈ Finset.range N, (output Q u x k - x k)) / (N : F)| ≤
      Δ / (N : F) := by
  obtain ⟨hl0, hr0⟩ := abs_le.mp h0
  obtain ⟨hlN, hrN⟩ := abs_le.mp hend
  have hd : |u 0 - u N| ≤ Δ := by
    apply abs_le.mpr
    constructor
    · linarith only [hl0, hrN]
    · linarith only [hr0, hlN]
  have hpos : (0 : F) < (N : F) := by exact_mod_cast hN
  rw [discrepancy h N, abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right hd (le_of_lt hpos)

section Unlimited

variable [FloorRing F]

/-- Unlimited uniform grid. The integer index is `floor (v / Δ + 1/2)`. -/
def gridQ (Δ v : F) : F :=
  Δ * (Int.floor (v / Δ + (1 / 2 : F)) : F)

/-- Prove the quantizer bound rather than postulating it. -/
theorem gridQ_error {Δ : F} (hΔ : 0 < Δ) (v : F) :
    |v - gridQ Δ v| ≤ Δ / 2 := by
  let z : F := (Int.floor (v / Δ + (1 / 2 : F)) : F)
  have hf : z ≤ v / Δ + 1 / 2 :=
    Int.floor_le (v / Δ + (1 / 2 : F))
  have hg : v / Δ + 1 / 2 < z + 1 := by
    simpa [z] using (Int.lt_floor_add_one (v / Δ + (1 / 2 : F)))
  have hl : z - 1 / 2 ≤ v / Δ := by linarith only [hf]
  have hr : v / Δ ≤ z + 1 / 2 := by linarith only [hg]
  have hl' := (le_div_iff₀ hΔ).mp hl
  have hr' := (div_le_iff₀ hΔ).mp hr
  change |v - Δ * z| ≤ Δ / 2
  apply abs_le.mpr
  constructor
  · nlinarith only [hl']
  · nlinarith only [hr']

/-- No restriction on the previous state or on the input sample. -/
theorem grid_next {Δ : F} {u x : ℕ → F}
    (hΔ : 0 < Δ) (h : IsRun (gridQ Δ) u x) (k : ℕ) :
    |u (k + 1)| ≤ Δ / 2 :=
  next_of_residual_bound h (gridQ_error hΔ) k

theorem grid_sum {Δ : F} {u x : ℕ → F}
    (h : IsRun (gridQ Δ) u x) (N : ℕ) :
    (∑ k ∈ Finset.range N, (output (gridQ Δ) u x k - x k)) =
      u 0 - u N :=
  discrepancy h N

theorem grid_mean {Δ : F} {u x : ℕ → F}
    (hΔ : 0 < Δ) (h : IsRun (gridQ Δ) u x)
    (h0 : |u 0| ≤ Δ / 2) (N : ℕ) (hN : 0 < N) :
    |(∑ k ∈ Finset.range N, (output (gridQ Δ) u x k - x k)) / (N : F)| ≤
      Δ / (N : F) := by
  have hend : |u N| ≤ Δ / 2 := by
    cases N with
    | zero => exact h0
    | succ k => exact grid_next hΔ h k
  exact mean_of_end_bounds h N hN h0 hend

end Unlimited

section OneBit

/-- In particular, the output at argument zero is `1`. -/
def bitQ (v : F) : F :=
  if 0 ≤ v then 1 else -1

/-- Local invariance, including both endpoints and the switching point. -/
theorem bit_local (s a : F) (hs : |s| ≤ 1) (ha : |a| ≤ 1) :
    |s + a - bitQ (s + a)| ≤ 1 := by
  obtain ⟨hsl, hsr⟩ := abs_le.mp hs
  obtain ⟨hal, har⟩ := abs_le.mp ha
  by_cases hv : 0 ≤ s + a
  · rw [bitQ, if_pos hv, abs_le]
    constructor
    · linarith only [hv]
    · linarith only [hsr, har]
  · have hv' : s + a < 0 := lt_of_not_ge hv
    rw [bitQ, if_neg hv, abs_le]
    constructor
    · linarith only [hsl, hal]
    · linarith only [hv']

theorem bit_next {u x : ℕ → F} (h : IsRun bitQ u x) (k : ℕ)
    (hu : |u k| ≤ 1) (hx : |x k| ≤ 1) :
    |u (k + 1)| ≤ 1 := by
  rw [h k]
  exact bit_local (u k) (x k) hu hx

theorem bit_invariant {u x : ℕ → F} (h : IsRun bitQ u x)
    (h0 : |u 0| ≤ 1) (hx : ∀ k : ℕ, |x k| ≤ 1) (N : ℕ) :
    |u N| ≤ 1 := by
  induction N with
  | zero => exact h0
  | succ k ih => exact bit_next h k ih (hx k)

theorem bit_sum {u x : ℕ → F} (h : IsRun bitQ u x) (N : ℕ) :
    (∑ k ∈ Finset.range N, (output bitQ u x k - x k)) = u 0 - u N :=
  discrepancy h N

end OneBit

namespace RationalChecks

/-- With spacing 2 and initial state 1, the first two quantizer arguments
are 41 and -41: exact ties on opposite sides of zero. -/
def kicks (k : ℕ) : ℚ := if k = 0 then 40 else -40

noncomputable def tieState : ℕ → ℚ :=
  state (gridQ 2) kicks 1

theorem tie_test :
    output (gridQ 2) tieState kicks 0 = 42 ∧
    output (gridQ 2) tieState kicks 1 = -40 ∧
    tieState 2 = -1 := by
  first
  | decide
  | norm_num [output, tieState, state, kicks, gridQ]

/-- In this run the signed mean actually attains `Δ / N = 2 / 2`. -/
theorem tie_mean_test :
    (∑ k ∈ Finset.range 2, (output (gridQ 2) tieState kicks k - kicks k)) /
      (2 : ℚ) = 1 := by
  have h : IsRun (gridQ 2) tieState kicks := state_isRun (gridQ 2) kicks 1
  rw [discrepancy h 2, tie_test.2.2] <;> norm_num [tieState, state]

def point (i : Fin 5) : ℚ := ((i.val : ℚ) - 2) / 2

/-- Exhaust the 25 ordered pairs drawn from `{-1,-1/2,0,1/2,1}`.
This finite check is separate from the all-sequences proof. -/
theorem bit_grid_test :
    ∀ i j : Fin 5,
      |point i + point j - bitQ (point i + point j)| ≤ 1 := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [point, bitQ]

end RationalChecks

#print axioms state_isRun
#print axioms discrepancy
#print axioms gridQ_error
#print axioms grid_next
#print axioms grid_sum
#print axioms grid_mean
#print axioms bit_local
#print axioms bit_next
#print axioms bit_invariant
#print axioms bit_sum
#print axioms RationalChecks.tie_test
#print axioms RationalChecks.tie_mean_test
#print axioms RationalChecks.bit_grid_test

end Woomou.SigmaDelta
