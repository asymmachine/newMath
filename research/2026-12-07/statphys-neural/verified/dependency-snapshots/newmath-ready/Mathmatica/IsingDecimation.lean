import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

open scoped NNReal

namespace Mathmatica.IsingDecimation

noncomputable section

open Function

/-- The real closed ball centered at zero, written using absolute value. -/
abbrev State (r : ℝ≥0) := {t : ℝ // |t| ≤ (r : ℝ)}

/-- The metric is inherited from `ℝ` through the subtype. -/
example (r : ℝ≥0) : MetricSpace (State r) := inferInstance

def origin (r : ℝ≥0) : State r :=
  ⟨0, by simpa using r.coe_nonneg⟩

@[simp]
theorem origin_val (r : ℝ≥0) : (origin r : ℝ) = 0 := rfl

instance instNonemptyState (r : ℝ≥0) : Nonempty (State r) :=
  ⟨origin r⟩

instance instCompleteSpaceState (r : ℝ≥0) : CompleteSpace (State r) :=
  (isClosed_le continuous_abs continuous_const :
    IsClosed {t : ℝ | |t| ≤ (r : ℝ)}).completeSpace_coe

/-- Preservation actually needs only `r ≤ 1`. -/
theorem square_mem (r : ℝ≥0) (hr : (r : ℝ) ≤ 1)
    {t : ℝ} (ht : |t| ≤ (r : ℝ)) :
    |t ^ 2| ≤ (r : ℝ) := by
  calc
    |t ^ 2| = |t| * |t| := by rw [pow_two, abs_mul]
    _ ≤ (r : ℝ) * (r : ℝ) :=
      mul_le_mul ht ht (abs_nonneg t) r.coe_nonneg
    _ ≤ (r : ℝ) := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hr r.coe_nonneg

/-- Normalized zero-field Ising decimation on the closed coupling ball. -/
def decimation (r : ℝ≥0) (hr : (r : ℝ) < 1 / 2)
    (t : State r) : State r :=
  ⟨(t : ℝ) ^ 2, square_mem r (by linarith) t.property⟩

@[simp]
theorem decimation_val (r : ℝ≥0) (hr : (r : ℝ) < 1 / 2)
    (t : State r) :
    (decimation r hr t : ℝ) = (t : ℝ) ^ 2 := rfl

@[simp]
theorem decimation_origin (r : ℝ≥0) (hr : (r : ℝ) < 1 / 2) :
    decimation r hr (origin r) = origin r := by
  apply Subtype.ext
  simp [decimation, origin]

theorem lipschitz_decimation (r : ℝ≥0) (hr : (r : ℝ) < 1 / 2) :
    LipschitzWith (2 * r) (decimation r hr) := by
  refine LipschitzWith.of_dist_le_mul ?_
  intro x y
  change
    dist ((x : ℝ) ^ 2) ((y : ℝ) ^ 2) ≤
      ((2 * r : ℝ≥0) : ℝ) * dist (x : ℝ) (y : ℝ)
  simp only [Real.dist_eq]
  have hsum :
      |(x : ℝ) + (y : ℝ)| ≤ (r : ℝ) + (r : ℝ) :=
    (abs_add_le (x : ℝ) (y : ℝ)).trans
      (add_le_add x.property y.property)
  calc
    |(x : ℝ) ^ 2 - (y : ℝ) ^ 2|
        = |(x : ℝ) - (y : ℝ)| * |(x : ℝ) + (y : ℝ)| := by
          rw [← abs_mul]
          congr 1
          ring
    _ ≤ |(x : ℝ) - (y : ℝ)| * ((r : ℝ) + (r : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = ((2 * r : ℝ≥0) : ℝ) * |(x : ℝ) - (y : ℝ)| := by
      push_cast
      ring

theorem contracting_decimation (r : ℝ≥0) (hr : (r : ℝ) < 1 / 2) :
    ContractingWith (2 * r) (decimation r hr) := by
  constructor
  · have h : (2 : ℝ) * (r : ℝ) < 1 := by linarith
    exact_mod_cast h
  · exact lipschitz_decimation r hr

/-- Exact finite-time coupling orbit, including iteration zero. -/
theorem iterate_val (r : ℝ≥0) (hr : (r : ℝ) < 1 / 2)
    (t : State r) (n : ℕ) :
    ((decimation r hr)^[n] t : ℝ) = (t : ℝ) ^ (2 ^ n) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      change
        (((decimation r hr)^[n] t : ℝ) ^ 2) =
          (t : ℝ) ^ (2 ^ (n + 1))
      rw [ih, ← pow_mul, Nat.pow_succ]

/-- At radius zero the state space is a singleton. -/
theorem state_zero (t : State 0) : t = origin 0 := by
  apply Subtype.ext
  change (t : ℝ) = 0
  apply abs_eq_zero.mp
  exact le_antisymm (by simpa using t.property) (abs_nonneg _)

/-- The zero-radius case has contraction constant exactly zero. -/
theorem contracting_decimation_zero :
    ContractingWith 0 (decimation 0 (by norm_num)) := by
  simpa only [mul_zero] using
    (contracting_decimation 0 (by norm_num))

end

end Mathmatica.IsingDecimation
