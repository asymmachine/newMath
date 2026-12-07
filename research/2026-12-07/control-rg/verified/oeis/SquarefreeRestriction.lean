import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin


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

open scoped BigOperators

namespace OMA.S_oeis_a366417

def f (x y : ℤ) : ℤ := x ^ 3 - x ^ 2 - y ^ 2 - y

def T (n k : ℕ) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
    (fun p : ℕ × ℕ => Int.gcd (f p.1 p.2) n = k)).card

def A023900 (k : ℕ) : ℤ := ∏ p ∈ k.primeFactors, (1 - (p : ℤ))

def A366450 (n : ℕ) : ℚ :=
  (∑ k ∈ Finset.Icc 1 n, (T n k : ℚ) * (A023900 k : ℚ)) / n

private theorem intGcd_mem_Icc (z : ℤ) (m : ℕ) (hm : 0 < m) :
    Int.gcd z (m : ℤ) ∈ Finset.Icc 1 m := by
  rw [Int.gcd_def]
  change Nat.gcd z.natAbs m ∈ Finset.Icc 1 m
  have hd := Nat.gcd_dvd_right z.natAbs m
  have hne : Nat.gcd z.natAbs m ≠ 0 := by
    intro h
    rw [h] at hd
    exact hm.ne' (by simpa using hd)
  exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hne, Nat.le_of_dvd hm hd⟩

theorem A366450_eq_gcd_pair_sum (m : ℕ) (hm : 0 < m) :
    A366450 m =
      (1 / (m : ℚ)) *
        (∑ p ∈ (Finset.Icc 1 m ×ˢ Finset.Icc 1 m),
          (A023900 (Int.gcd (f p.1 p.2) (m : ℤ)) : ℚ)) := by
  let t : Finset ℕ := Finset.Icc 1 m
  let s : Finset (ℕ × ℕ) := t ×ˢ t
  let d : ℕ × ℕ → ℕ := fun p => Int.gcd (f p.1 p.2) (m : ℤ)
  let w : ℕ → ℚ := fun k => (A023900 k : ℚ)

  have hd : (s : Set (ℕ × ℕ)).MapsTo d (t : Set ℕ) := by
    intro p _
    exact intGcd_mem_Icc (f p.1 p.2) m hm

  have hfiber (k : ℕ) :
      (T m k : ℚ) * w k =
        ∑ p ∈ s.filter (fun p => d p = k), w (d p) := by
    calc
      (T m k : ℚ) * w k =
          ∑ _p ∈ s.filter (fun p => d p = k), w k := by
            change ((s.filter (fun p => d p = k)).card : ℚ) * w k = _
            simp only [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ p ∈ s.filter (fun p => d p = k), w (d p) := by
            apply Finset.sum_congr rfl
            intro p hp
            rw [(Finset.mem_filter.mp hp).2]

  have hnum : (∑ k ∈ t, (T m k : ℚ) * w k) = ∑ p ∈ s, w (d p) := by
    calc
      (∑ k ∈ t, (T m k : ℚ) * w k) =
          ∑ k ∈ t, ∑ p ∈ s.filter (fun p => d p = k), w (d p) :=
            Finset.sum_congr rfl (fun k _ => hfiber k)
      _ = ∑ p ∈ s, w (d p) := by
            simp only [Finset.sum_fiberwise_of_maps_to hd]

  change (∑ k ∈ t, (T m k : ℚ) * w k) / (m : ℚ) =
    (1 / (m : ℚ)) * (∑ p ∈ s, w (d p))
  rw [hnum, one_div, div_eq_mul_inv, mul_comm]

end OMA.S_oeis_a366417
namespace LeanMathContribution

theorem original_coefficient_four : originalA006571 4 = 2 := by
  norm_num [originalA006571, Finset.prod_range_succ, pow_two,
    PowerSeries.coeff_mul, PowerSeries.coeff_X, Finset.Nat.antidiagonal_succ]

theorem gcd_sum_four : OMA.S_oeis_a366417.A366450 4 = -4 := by
  norm_num [OMA.S_oeis_a366417.A366450, OMA.S_oeis_a366417.T,
    OMA.S_oeis_a366417.A023900, OMA.S_oeis_a366417.f, Nat.Icc_eq_range']
  decide +kernel

/-- Removing the squarefree-argument condition would make the claimed identity false. -/
theorem identity_fails_at_four :
    (originalA006571 4 : ℚ) ≠ OMA.S_oeis_a366417.A366450 4 := by
  rw [original_coefficient_four, gcd_sum_four]
  norm_num

end LeanMathContribution
