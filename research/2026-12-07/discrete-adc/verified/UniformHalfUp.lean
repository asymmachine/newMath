import Mathlib.Tactic

/-!
# Woomou: ideal half-up quantization

`code` is the integer output index; `Q` is the real-valued output.
The model has no clipping. The main cell theorem uses `Int.floor_eq_iff`
and specifies which endpoint belongs to each cell, including at negative
indices.
-/

namespace Woomou.HalfUp

noncomputable def code (Δ x : ℝ) : ℤ :=
  Int.floor (x / Δ + (1 / 2 : ℝ))

noncomputable def Q (Δ x : ℝ) : ℝ :=
  Δ * (code Δ x : ℝ)

/-- The cell of index `k` includes its left endpoint and excludes its right. -/
theorem code_cell {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) (k : ℤ) :
    code Δ x = k ↔
      ((k : ℝ) - 1 / 2) * Δ ≤ x ∧ x < ((k : ℝ) + 1 / 2) * Δ := by
  rw [← le_div_iff₀ hΔ, ← div_lt_iff₀ hΔ]
  simp only [code, Int.floor_eq_iff, Int.cast_add, Int.cast_one]
  constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> linarith only [ha, hb]

/-- The signed error uses the convention `output - input`. -/
theorem error_interval {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) :
    -(Δ / 2) < Q Δ x - x ∧ Q Δ x - x ≤ Δ / 2 := by
  obtain ⟨hleft, hright⟩ := (code_cell hΔ x (code Δ x)).mp rfl
  unfold Q
  constructor
  · nlinarith only [hright]
  · nlinarith only [hleft]

theorem abs_error {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) :
    |Q Δ x - x| ≤ Δ / 2 := by
  obtain ⟨hl, hu⟩ := error_interval hΔ x
  exact abs_le.mpr ⟨hl.le, hu⟩

/-- At the boundary between `k` and `k + 1`, the larger index wins. -/
theorem code_at_half {Δ : ℝ} (hΔ : 0 < Δ) (k : ℤ) :
    code Δ (((k : ℝ) + 1 / 2) * Δ) = k + 1 := by
  apply (code_cell hΔ _ _).mpr
  simp only [Int.cast_add, Int.cast_one]
  constructor <;> nlinarith only [hΔ]

theorem Q_at_half {Δ : ℝ} (hΔ : 0 < Δ) (k : ℤ) :
    Q Δ (((k : ℝ) + 1 / 2) * Δ) = ((k : ℝ) + 1) * Δ := by
  simp only [Q, code_at_half hΔ k, Int.cast_add, Int.cast_one]
  exact mul_comm _ _

theorem error_at_half {Δ : ℝ} (hΔ : 0 < Δ) (k : ℤ) :
    Q Δ (((k : ℝ) + 1 / 2) * Δ) - ((k : ℝ) + 1 / 2) * Δ = Δ / 2 := by
  rw [Q_at_half hΔ k]
  ring

/-- The closed endpoint of the signed-error interval is attained exactly at ties. -/
theorem error_eq_half_iff {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) :
    Q Δ x - x = Δ / 2 ↔ ∃ k : ℤ, x = ((k : ℝ) + 1 / 2) * Δ := by
  constructor
  · intro h
    refine ⟨code Δ x - 1, ?_⟩
    simp only [Int.cast_sub, Int.cast_one]
    unfold Q at h
    nlinarith only [h]
  · rintro ⟨k, rfl⟩
    exact error_at_half hΔ k

/-- Translating the input translates both endpoints of its cell. -/
theorem code_translate {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) (k : ℤ) :
    code Δ (x + (k : ℝ) * Δ) = code Δ x + k := by
  obtain ⟨hleft, hright⟩ := (code_cell hΔ x (code Δ x)).mp rfl
  apply (code_cell hΔ _ _).mpr
  simp only [Int.cast_add]
  constructor
  · nlinarith only [hleft]
  · nlinarith only [hright]

theorem Q_translate {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) (k : ℤ) :
    Q Δ (x + (k : ℝ) * Δ) = Q Δ x + (k : ℝ) * Δ := by
  simp only [Q, code_translate hΔ x k, Int.cast_add]
  ring

theorem Q_lattice {Δ : ℝ} (hΔ : 0 < Δ) (k : ℤ) :
    Q Δ ((k : ℝ) * Δ) = (k : ℝ) * Δ := by
  have hc : code Δ ((k : ℝ) * Δ) = k := by
    apply (code_cell hΔ _ _).mpr
    constructor <;> nlinarith only [hΔ]
  simpa only [Q, hc] using (mul_comm Δ (k : ℝ))

theorem Q_idempotent {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) :
    Q Δ (Q Δ x) = Q Δ x := by
  calc
    Q Δ (Q Δ x) = Q Δ ((code Δ x : ℝ) * Δ) :=
      congrArg (Q Δ) (mul_comm Δ (code Δ x : ℝ))
    _ = (code Δ x : ℝ) * Δ := Q_lattice hΔ (code Δ x)
    _ = Q Δ x := mul_comm _ _

theorem Q_monotone {Δ : ℝ} (hΔ : 0 < Δ) : Monotone (Q Δ) := by
  intro x y hxy
  have hc : code Δ x ≤ code Δ y := by
    unfold code
    apply Int.floor_mono
    exact add_le_add (div_le_div_of_nonneg_right hxy hΔ.le) le_rfl
  have hr : (code Δ x : ℝ) ≤ (code Δ y : ℝ) := by
    exact_mod_cast hc
  exact mul_le_mul_of_nonneg_left hr hΔ.le

-- Signed half-tie regressions at unit spacing.
example : Q 1 (-(1 / 2)) = 0 := by
  have hc : code 1 (-(1 / 2)) = 0 := by
    apply (code_cell (Δ := 1) (by norm_num) _ _).mpr
    constructor <;> norm_num
  rw [Q, hc] <;> norm_num

example : Q 1 (1 / 2) = 1 := by
  have hc : code 1 (1 / 2) = 1 := by
    apply (code_cell (Δ := 1) (by norm_num) _ _).mpr
    constructor <;> norm_num
  rw [Q, hc] <;> norm_num

end Woomou.HalfUp

#print axioms Woomou.HalfUp.code_cell
#print axioms Woomou.HalfUp.error_interval
#print axioms Woomou.HalfUp.abs_error
#print axioms Woomou.HalfUp.code_at_half
#print axioms Woomou.HalfUp.Q_at_half
#print axioms Woomou.HalfUp.error_at_half
#print axioms Woomou.HalfUp.error_eq_half_iff
#print axioms Woomou.HalfUp.code_translate
#print axioms Woomou.HalfUp.Q_translate
#print axioms Woomou.HalfUp.Q_lattice
#print axioms Woomou.HalfUp.Q_idempotent
#print axioms Woomou.HalfUp.Q_monotone
