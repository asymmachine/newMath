import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
Independent coefficient-stabilization lemmas for the finite eta product used in
Left to Solve problem oeis-a366417. This file contains no invocation of the
upstream conjecture, and no `sorry` or additional axioms.
-/

namespace LeanMathContribution

open scoped BigOperators

local notation "QX" => (PowerSeries.X : PowerSeries ℤ)

noncomputable def etaFac (k : ℕ) : PowerSeries ℤ :=
  (1 - QX ^ (k + 1)) ^ 2 * (1 - QX ^ (11 * (k + 1))) ^ 2

noncomputable def etaPref (M : ℕ) : PowerSeries ℤ :=
  ∏ k ∈ Finset.range M, etaFac k

theorem coeff_mul_X_large (P : PowerSeries ℤ) {d e : ℕ} (h : d < e) :
    PowerSeries.coeff d (P * QX ^ e) = 0 := by
  rw [PowerSeries.coeff_mul_X_pow', if_neg (Nat.not_le_of_gt h)]

theorem drop_binom (P : PowerSeries ℤ) {d e : ℕ} (h : d < e) :
    PowerSeries.coeff d (P * (1 - QX ^ e)) = PowerSeries.coeff d P := by
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_large P h, sub_zero]

theorem etaPref_step {d M : ℕ} (h : d ≤ M) :
    PowerSeries.coeff d (etaPref (M + 1)) =
      PowerSeries.coeff d (etaPref M) := by
  have h₁ : d < M + 1 := by omega
  have h₂ : d < 11 * (M + 1) := by omega
  rw [etaPref, Finset.prod_range_succ]
  change PowerSeries.coeff d (etaPref M * etaFac M) = _
  simp only [etaFac, pow_two, ← mul_assoc]
  rw [drop_binom _ h₂, drop_binom _ h₂, drop_binom _ h₁, drop_binom _ h₁]

theorem etaPref_extend (d M t : ℕ) (h : d ≤ M) :
    PowerSeries.coeff d (etaPref (M + t)) =
      PowerSeries.coeff d (etaPref M) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change PowerSeries.coeff d (etaPref ((M + t) + 1)) = _
    exact (etaPref_step (d := d) (M := M + t) (by omega)).trans ih

noncomputable def etaBody : PowerSeries ℤ :=
  PowerSeries.mk (fun d => PowerSeries.coeff d (etaPref d))

theorem coeff_etaBody (d M : ℕ) (h : d ≤ M) :
    PowerSeries.coeff d etaBody = PowerSeries.coeff d (etaPref M) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa [etaBody] using (etaPref_extend d d t (le_refl d)).symm

noncomputable def a006571 (m : ℕ) : ℤ :=
  if m = 0 then 0 else PowerSeries.coeff (m - 1) (etaPref m)

theorem a006571_succ_body (d : ℕ) :
    a006571 (d + 1) = PowerSeries.coeff d etaBody := by
  simpa [a006571] using (coeff_etaBody d (d + 1) (by omega)).symm



/-- Original finite product definition, copied without the unproved upstream theorem. -/
noncomputable def originalA006571 (m : ℕ) : ℤ :=
  if m = 0 then 0 else
    PowerSeries.coeff (m - 1)
      (∏ k ∈ Finset.range m,
        (1 - PowerSeries.X ^ (k + 1)) ^ 2 * (1 - PowerSeries.X ^ (11 * (k + 1))) ^ 2 :
          PowerSeries ℤ)

theorem originalA006571_eq (m : ℕ) : originalA006571 m = a006571 m := by rfl

noncomputable def etaForm : PowerSeries ℤ := PowerSeries.X * etaBody

theorem etaForm_coeff_eq_original (m : ℕ) :
    PowerSeries.coeff m etaForm = originalA006571 m := by
  cases m with
  | zero => simp [etaForm, originalA006571, PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    simpa [etaForm, originalA006571_eq] using (a006571_succ_body n).symm

end LeanMathContribution

set_option maxHeartbeats 10000000

namespace LeanMathContribution

theorem original_coeff_one : originalA006571 1 = 1 := by
  norm_num [originalA006571, PowerSeries.coeff_zero_eq_constantCoeff]

theorem original_coeff_two : originalA006571 2 = -2 := by
  norm_num [originalA006571, Finset.prod_range_succ, pow_two,
    PowerSeries.coeff_mul, PowerSeries.coeff_X, Finset.Nat.antidiagonal_succ]

theorem original_coeff_three : originalA006571 3 = -1 := by
  norm_num [originalA006571, Finset.prod_range_succ, pow_two,
    PowerSeries.coeff_mul, PowerSeries.coeff_X, Finset.Nat.antidiagonal_succ]


theorem original_coeff_4 : originalA006571 4 = 2 := by
  norm_num [originalA006571, Finset.prod_range_succ, pow_two,
    PowerSeries.coeff_mul, PowerSeries.coeff_X, Finset.Nat.antidiagonal_succ]

theorem original_coeff_5 : originalA006571 5 = 1 := by
  norm_num [originalA006571, Finset.prod_range_succ, pow_two,
    PowerSeries.coeff_mul, PowerSeries.coeff_X, Finset.Nat.antidiagonal_succ]

theorem original_coeff_7 : originalA006571 7 = -2 := by
  norm_num [originalA006571, Finset.prod_range_succ, pow_two,
    PowerSeries.coeff_mul, PowerSeries.coeff_X, Finset.Nat.antidiagonal_succ]

theorem original_coeff_11 : originalA006571 11 = 1 := by
  norm_num (maxSteps := 1000000) [originalA006571, Finset.prod_range_succ, pow_two,
    PowerSeries.coeff_mul, PowerSeries.coeff_X, Finset.Nat.antidiagonal_succ]

theorem original_coeff_13 : originalA006571 13 = 4 := by
  norm_num (maxSteps := 1000000) [originalA006571, Finset.prod_range_succ, pow_two,
    PowerSeries.coeff_mul, PowerSeries.coeff_X, Finset.Nat.antidiagonal_succ]

end LeanMathContribution
