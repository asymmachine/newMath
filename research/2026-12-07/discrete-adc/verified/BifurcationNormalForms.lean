import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Woomou: three real polynomial normal forms

The equilibrium classifications below concern zeros of the specified real
functions. The period-two result concerns iteration of `flipMap` itself.
The two-step multiplier is computed both as a product of slopes and as the
derivative of the composed map.
-/

set_option autoImplicit false

namespace Woomou.Bifurcation

/-! ## Common square-root algebra -/

private theorem square_cases (a b : ℝ) :
    a ^ 2 = b ^ 2 ↔ a = b ∨ a = -b := by
  -- Search for the generic library result, with a difference-of-squares
  -- proof as a fallback independent of the library result's name.
  first
  | exact?
  | constructor
    · intro he
      have hp : (a - b) * (a + b) = 0 := by
        nlinarith only [he]
      rcases mul_eq_zero.mp hp with h | h
      · left
        linarith only [h]
      · right
        linarith only [h]
    · rintro (h | h) <;> rw [h] <;> ring

private theorem sq_iff_branches {μ x : ℝ} (hμ : 0 ≤ μ) :
    x ^ 2 = μ ↔ x = Real.sqrt μ ∨ x = -(Real.sqrt μ) := by
  calc
    (x ^ 2 = μ) ↔ (x ^ 2 = (Real.sqrt μ) ^ 2) := by rw [Real.sq_sqrt hμ]
    _ ↔ _ := square_cases x (Real.sqrt μ)

private theorem neg_sqrt_square {μ : ℝ} (hμ : 0 ≤ μ) :
    (-(Real.sqrt μ)) ^ 2 = μ := by
  calc
    (-(Real.sqrt μ)) ^ 2 = (Real.sqrt μ) ^ 2 := by ring
    _ = μ := Real.sq_sqrt hμ

theorem sqrt_branch_order {μ : ℝ} (hμ : 0 < μ) :
    -(Real.sqrt μ) < 0 ∧ 0 < Real.sqrt μ := by
  have hp : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  exact ⟨by linarith only [hp], hp⟩

/-! ## Saddle-node equilibria -/

def saddle (μ x : ℝ) : ℝ := μ - x ^ 2

theorem saddle_eq_zero_iff (μ x : ℝ) :
    saddle μ x = 0 ↔ x ^ 2 = μ := by
  change μ - x ^ 2 = 0 ↔ x ^ 2 = μ
  constructor <;> intro h <;> linarith only [h]

theorem saddle_no_root {μ : ℝ} (hμ : μ < 0) :
    ¬ ∃ x : ℝ, saddle μ x = 0 := by
  rintro ⟨x, hx⟩
  have he := (saddle_eq_zero_iff μ x).mp hx
  linarith only [he, sq_nonneg x, hμ]

theorem saddle_zero_iff (x : ℝ) :
    saddle 0 x = 0 ↔ x = 0 := by
  rw [saddle_eq_zero_iff]
  simp [pow_two, mul_eq_zero]

theorem saddle_unique_at_zero : ∃! x : ℝ, saddle 0 x = 0 :=
  ⟨0, (saddle_zero_iff 0).mpr rfl, fun x hx => (saddle_zero_iff x).mp hx⟩

/-- The equivalence gives exhaustiveness and both inclusions; the strict
inequality rules out counting one root twice. -/
theorem saddle_pos_roots {μ : ℝ} (hμ : 0 < μ) :
    (∀ x : ℝ, saddle μ x = 0 ↔ x = Real.sqrt μ ∨ x = -(Real.sqrt μ)) ∧
      -(Real.sqrt μ) < Real.sqrt μ := by
  obtain ⟨hn, hp⟩ := sqrt_branch_order hμ
  refine ⟨?_, lt_trans hn hp⟩
  intro x
  exact (saddle_eq_zero_iff μ x).trans (sq_iff_branches hμ.le)

theorem saddle_hasDerivAt (μ x : ℝ) :
    HasDerivAt (saddle μ) (-2 * x) x := by
  convert! ((hasDerivAt_const x μ).sub (hasDerivAt_pow 2 x)) using 1 <;>
    norm_num [saddle] <;> ring

theorem saddle_deriv_at_origin : deriv (saddle 0) 0 = 0 := by
  simpa using (saddle_hasDerivAt 0 0).deriv

theorem saddle_branch_deriv_signs {μ : ℝ} (hμ : 0 < μ) :
    0 < deriv (saddle μ) (-(Real.sqrt μ)) ∧
      deriv (saddle μ) (Real.sqrt μ) < 0 := by
  have hp := (sqrt_branch_order hμ).2
  constructor
  · rw [(saddle_hasDerivAt μ (-(Real.sqrt μ))).deriv]
    linarith only [hp]
  · rw [(saddle_hasDerivAt μ (Real.sqrt μ)).deriv]
    linarith only [hp]

/-! ## Pitchfork equilibria -/

def pitch (μ x : ℝ) : ℝ := μ * x - x ^ 3

theorem pitch_eq_zero_iff (μ x : ℝ) :
    pitch μ x = 0 ↔ x = 0 ∨ x ^ 2 = μ := by
  have hf : pitch μ x = x * (μ - x ^ 2) := by
    unfold pitch
    ring
  rw [hf, mul_eq_zero, sub_eq_zero]
  exact or_congr Iff.rfl eq_comm

/-- This includes the collision of the branches at parameter zero. -/
theorem pitch_nonpos_roots {μ : ℝ} (hμ : μ ≤ 0) (x : ℝ) :
    pitch μ x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    rcases (pitch_eq_zero_iff μ x).mp hx with h | h
    · exact h
    · have hz : x ^ 2 = 0 := by
        linarith only [h, hμ, sq_nonneg x]
      simpa [pow_two, mul_eq_zero] using hz
  · intro hx
    exact (pitch_eq_zero_iff μ x).mpr (Or.inl hx)

theorem pitch_unique_nonpos {μ : ℝ} (hμ : μ ≤ 0) :
    ∃! x : ℝ, pitch μ x = 0 :=
  ⟨0, (pitch_nonpos_roots hμ 0).mpr rfl,
    fun x hx => (pitch_nonpos_roots hμ x).mp hx⟩

theorem pitch_pos_roots {μ : ℝ} (hμ : 0 < μ) :
    (∀ x : ℝ, pitch μ x = 0 ↔
      x = 0 ∨ x = Real.sqrt μ ∨ x = -(Real.sqrt μ)) ∧
      (-(Real.sqrt μ) < 0 ∧ 0 < Real.sqrt μ) := by
  refine ⟨?_, sqrt_branch_order hμ⟩
  intro x
  exact (pitch_eq_zero_iff μ x).trans (or_congr Iff.rfl (sq_iff_branches hμ.le))

theorem pitch_hasDerivAt (μ x : ℝ) :
    HasDerivAt (pitch μ) (μ - 3 * x ^ 2) x := by
  convert! (((hasDerivAt_const x μ).mul (hasDerivAt_id x)).sub
    (hasDerivAt_pow 3 x)) using 1 <;> norm_num [pitch] <;> ring

theorem pitch_deriv_at_zero (μ : ℝ) : deriv (pitch μ) 0 = μ := by
  simpa using (pitch_hasDerivAt μ 0).deriv

theorem pitch_deriv_of_sq {μ x : ℝ} (hx : x ^ 2 = μ) :
    deriv (pitch μ) x = -2 * μ := by
  rw [(pitch_hasDerivAt μ x).deriv, hx]
  ring

theorem pitch_outer_derivs {μ : ℝ} (hμ : 0 < μ) :
    deriv (pitch μ) (Real.sqrt μ) = -2 * μ ∧
      deriv (pitch μ) (-(Real.sqrt μ)) = -2 * μ :=
  ⟨pitch_deriv_of_sq (Real.sq_sqrt hμ.le),
    pitch_deriv_of_sq (neg_sqrt_square hμ.le)⟩

/-! ## Cubic flip cycle -/

def flipMap (μ x : ℝ) : ℝ := -(1 + μ) * x + x ^ 3

def flipTwo (μ : ℝ) : ℝ → ℝ := flipMap μ ∘ flipMap μ

theorem flip_step_of_sq {μ x : ℝ} (hx : x ^ 2 = μ) :
    flipMap μ x = -x := by
  unfold flipMap
  rw [← hx]
  ring

theorem flip_swaps {μ : ℝ} (hμ : 0 < μ) :
    flipMap μ (Real.sqrt μ) = -(Real.sqrt μ) ∧
      flipMap μ (-(Real.sqrt μ)) = Real.sqrt μ ∧
      Real.sqrt μ ≠ -(Real.sqrt μ) := by
  obtain ⟨hn, hp⟩ := sqrt_branch_order hμ
  refine ⟨flip_step_of_sq (Real.sq_sqrt hμ.le), ?_, ne_of_gt (lt_trans hn hp)⟩
  simpa only [neg_neg] using (flip_step_of_sq (neg_sqrt_square hμ.le))

/-- Return after two steps, but not after the only smaller positive
number of steps. -/
def ExactPeriodTwo {α : Type*} (f : α → α) (a : α) : Prop :=
  f (f a) = a ∧ f a ≠ a

private theorem exactPeriodTwo_of_swap {α : Type*} {f : α → α} {a b : α}
    (hab : f a = b) (hba : f b = a) (hne : a ≠ b) :
    ExactPeriodTwo f a ∧ ExactPeriodTwo f b :=
  ⟨⟨(congrArg f hab).trans hba, fun h => hne (h.symm.trans hab)⟩,
    ⟨(congrArg f hba).trans hab, fun h => hne (hba.symm.trans h)⟩⟩

theorem flip_exact_period_two {μ : ℝ} (hμ : 0 < μ) :
    ExactPeriodTwo (flipMap μ) (Real.sqrt μ) ∧
      ExactPeriodTwo (flipMap μ) (-(Real.sqrt μ)) := by
  obtain ⟨hab, hba, hne⟩ := flip_swaps hμ
  exact exactPeriodTwo_of_swap hab hba hne

theorem flip_hasDerivAt (μ x : ℝ) :
    HasDerivAt (flipMap μ) (-(1 + μ) + 3 * x ^ 2) x := by
  convert! (((hasDerivAt_const x (-(1 + μ))).mul (hasDerivAt_id x)).add
    (hasDerivAt_pow 3 x)) using 1 <;> norm_num [flipMap] <;> ring

theorem flip_hasDerivAt_of_sq {μ x : ℝ} (hx : x ^ 2 = μ) :
    HasDerivAt (flipMap μ) (-1 + 2 * μ) x := by
  have he : -(1 + μ) + 3 * x ^ 2 = -1 + 2 * μ := by
    rw [hx]
    ring
  rw [← he]
  exact flip_hasDerivAt μ x

theorem flip_cycle_slope_product {μ : ℝ} (hμ : 0 < μ) :
    deriv (flipMap μ) (-(Real.sqrt μ)) * deriv (flipMap μ) (Real.sqrt μ) =
      (-1 + 2 * μ) ^ 2 := by
  rw [(flip_hasDerivAt_of_sq (neg_sqrt_square hμ.le)).deriv,
    (flip_hasDerivAt_of_sq (Real.sq_sqrt hμ.le)).deriv, pow_two]

/-- Chain rule at a point on the square locus. The outer derivative must
be taken at the image point, so we first show that it stays on the locus. -/
theorem flipTwo_deriv_of_sq {μ x : ℝ} (hx : x ^ 2 = μ) :
    deriv (flipTwo μ) x = (-1 + 2 * μ) ^ 2 := by
  have hy : (flipMap μ x) ^ 2 = μ := by
    calc
      (flipMap μ x) ^ 2 = (-x) ^ 2 := by rw [flip_step_of_sq hx]
      _ = x ^ 2 := by ring
      _ = μ := hx
  have hi := flip_hasDerivAt_of_sq hx
  have ho := flip_hasDerivAt_of_sq hy
  simpa only [flipTwo, pow_two] using (ho.comp x hi).deriv

theorem flip_two_multipliers {μ : ℝ} (hμ : 0 < μ) :
    deriv (flipTwo μ) (Real.sqrt μ) = (-1 + 2 * μ) ^ 2 ∧
      deriv (flipTwo μ) (-(Real.sqrt μ)) = (-1 + 2 * μ) ^ 2 :=
  ⟨flipTwo_deriv_of_sq (Real.sq_sqrt hμ.le),
    flipTwo_deriv_of_sq (neg_sqrt_square hμ.le)⟩

theorem flip_multiplier_lt_one {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1) :
    (-1 + 2 * μ) ^ 2 < 1 := by
  have hp : 0 < μ * (1 - μ) := mul_pos h0 (sub_pos.mpr h1)
  nlinarith only [hp]

theorem flip_two_derivs_lt_one {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1) :
    deriv (flipTwo μ) (Real.sqrt μ) < 1 ∧
      deriv (flipTwo μ) (-(Real.sqrt μ)) < 1 := by
  obtain ⟨ha, hb⟩ := flip_two_multipliers h0
  rw [ha, hb]
  exact ⟨flip_multiplier_lt_one h0 h1, flip_multiplier_lt_one h0 h1⟩

#print axioms sqrt_branch_order

#print axioms saddle_eq_zero_iff
#print axioms saddle_no_root
#print axioms saddle_zero_iff
#print axioms saddle_unique_at_zero
#print axioms saddle_pos_roots
#print axioms saddle_hasDerivAt
#print axioms saddle_deriv_at_origin
#print axioms saddle_branch_deriv_signs

#print axioms pitch_eq_zero_iff
#print axioms pitch_nonpos_roots
#print axioms pitch_unique_nonpos
#print axioms pitch_pos_roots
#print axioms pitch_hasDerivAt
#print axioms pitch_deriv_at_zero
#print axioms pitch_deriv_of_sq
#print axioms pitch_outer_derivs

#print axioms flip_step_of_sq
#print axioms flip_swaps
#print axioms flip_exact_period_two
#print axioms flip_hasDerivAt
#print axioms flip_hasDerivAt_of_sq
#print axioms flip_cycle_slope_product
#print axioms flipTwo_deriv_of_sq
#print axioms flip_two_multipliers
#print axioms flip_multiplier_lt_one
#print axioms flip_two_derivs_lt_one

end Woomou.Bifurcation
