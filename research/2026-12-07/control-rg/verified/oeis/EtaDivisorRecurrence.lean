import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.NumberTheory.Divisors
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

end LeanMathContribution

namespace LeanMathContribution

open scoped BigOperators
open Finset

local notation "ZPS" => PowerSeries ℤ
local notation "EX" => (PowerSeries.X : ZPS)

noncomputable def etaEuler (F : ZPS) : ZPS :=
  PowerSeries.derivative ℤ F * EX

noncomputable def etaPulse (e : ℕ) : ZPS :=
  PowerSeries.mk fun k =>
    if k = 0 then 0 else if e ∣ k then (e : ℤ) else 0

noncomputable def etaTrace (M : ℕ) : ZPS :=
  ∑ j ∈ range M, (etaPulse (j + 1) + etaPulse (11 * (j + 1)))

private theorem eta_dvd_shift {e n : ℕ} (h : e ≤ n) :
    e ∣ n - e ↔ e ∣ n := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q + 1, ?_⟩
    rw [Nat.mul_succ]
    omega
  · rintro ⟨q, hq⟩
    cases q with
    | zero =>
      simp only [Nat.mul_zero] at hq
      simp [hq]
    | succ q =>
      refine ⟨q, ?_⟩
      rw [Nat.mul_succ] at hq
      omega

theorem etaPulse_mul_binom (e : ℕ) (he : 0 < e) :
    etaPulse e * (1 - EX ^ e) =
      PowerSeries.C (e : ℤ) * EX ^ e := by
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_mul_X_pow']
  by_cases h : e ≤ n
  · simp only [if_pos h]
    rcases eq_or_lt_of_le h with heq | hlt
    · subst n
      simp [etaPulse, Nat.ne_of_gt he]
    · have hn : n ≠ 0 := by omega
      have ht : n - e ≠ 0 := by omega
      rw [PowerSeries.coeff_C]
      simp [etaPulse, hn, ht, Ne.symm ht, eta_dvd_shift h]
  · by_cases hn : n = 0
    · subst n
      simp [etaPulse, h]
    · have hd : ¬ e ∣ n :=
        fun hd => h (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)
      simp [etaPulse, h, hn, hd]

theorem etaEuler_mul (F G : ZPS) :
    etaEuler (F * G) = etaEuler F * G + F * etaEuler G := by
  simp only [etaEuler, Derivation.leibniz, smul_eq_mul]
  ring

private theorem etaEuler_binom (e : ℕ) (he : 0 < e) :
    etaEuler (1 - EX ^ e) = -(etaPulse e * (1 - EX ^ e)) := by
  rw [etaPulse_mul_binom e he]
  cases e with
  | zero => omega
  | succ d =>
    simp only [etaEuler, map_sub, PowerSeries.derivative_one,
      PowerSeries.derivative_pow, PowerSeries.derivative_X,
      mul_one, zero_sub, Nat.succ_sub_one, map_natCast]
    rw [pow_succ EX d]
    ring

private theorem etaEuler_binom_sq (e : ℕ) (he : 0 < e) :
    etaEuler ((1 - EX ^ e) ^ 2) =
      (-2) * etaPulse e * (1 - EX ^ e) ^ 2 := by
  rw [pow_two, etaEuler_mul, etaEuler_binom e he]
  ring


private theorem etaEuler_fac (j : ℕ) :
    etaEuler (etaFac j) =
      (-2) * (etaPulse (j + 1) + etaPulse (11 * (j + 1))) * etaFac j := by
  unfold etaFac
  rw [etaEuler_mul, etaEuler_binom_sq (j + 1) (by omega),
    etaEuler_binom_sq (11 * (j + 1)) (by omega)]
  ring


theorem etaPref_euler_trace (M : ℕ) :
    etaEuler (etaPref M) = (-2) * etaTrace M * etaPref M := by
  induction M with
  | zero =>
    simp [etaPref, etaTrace, etaEuler, PowerSeries.derivative_one]
  | succ M ih =>
    have hp : etaPref (M + 1) = etaPref M * etaFac M := by
      simp only [etaPref, Finset.prod_range_succ]
    have ht : etaTrace (M + 1) =
        etaTrace M + (etaPulse (M + 1) + etaPulse (11 * (M + 1))) := by
      simp only [etaTrace, Finset.sum_range_succ]
    rw [hp, ht, etaEuler_mul, ih, etaEuler_fac]
    ring

def etaSigma1 (n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, (d : ℤ)

def etaWeight (n : ℕ) : ℤ :=
  etaSigma1 n + (if 11 ∣ n then 11 * etaSigma1 (n / 11) else 0)

private theorem eta_sum_from_one (f : ℕ → ℤ) (hf : f 0 = 0) (M : ℕ) :
    (∑ d ∈ range (M + 1), f d) = ∑ j ∈ range M, f (j + 1) := by
  induction M with
  | zero => simp [hf]
  | succ M ih =>
    calc
      (∑ d ∈ range ((M + 1) + 1), f d) =
          (∑ d ∈ range (M + 1), f d) + f (M + 1) :=
        Finset.sum_range_succ _ _
      _ = (∑ j ∈ range M, f (j + 1)) + f (M + 1) := by rw [ih]
      _ = ∑ j ∈ range (M + 1), f (j + 1) :=
        (Finset.sum_range_succ (fun j => f (j + 1)) M).symm

private theorem eta_sum_dvd (M n : ℕ) (hn : n ≠ 0) (h : n ≤ M) :
    (∑ j ∈ range M, if j + 1 ∣ n then ((j + 1 : ℕ) : ℤ) else 0) =
      etaSigma1 n := by
  let f : ℕ → ℤ := fun d => if d ∣ n then (d : ℤ) else 0
  change (∑ j ∈ range M, f (j + 1)) = _
  rw [← eta_sum_from_one f (by simp [f]) M]
  change (∑ d ∈ range (M + 1), if d ∣ n then (d : ℤ) else 0) = _
  rw [← Finset.sum_filter]
  have hs : (range (M + 1)).filter (fun d => d ∣ n) = n.divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
    constructor
    · intro hd
      exact ⟨hd.2, hn⟩
    · intro hd
      have hdle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd.1
      exact ⟨by omega, hd.1⟩
  rw [hs]
  <;> rfl

private theorem eta_dvd11 (d m : ℕ) :
    11 * d ∣ 11 * m ↔ d ∣ m := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [Nat.mul_assoc] at ht
    omega
  · rintro ⟨t, rfl⟩
    exact ⟨t, (Nat.mul_assoc 11 d t).symm⟩

private theorem eta_level11 (M n : ℕ) (hn : n ≠ 0) (h : n ≤ M) :
    (∑ j ∈ range M, PowerSeries.coeff n (etaPulse (11 * (j + 1)))) =
      (if 11 ∣ n then 11 * etaSigma1 (n / 11) else 0) := by
  by_cases hd : 11 ∣ n
  · rw [if_pos hd]
    obtain ⟨m, rfl⟩ := hd
    have hm : m ≠ 0 := by omega
    have hdiv : 11 * m / 11 = m := by omega
    rw [hdiv, ← eta_sum_dvd M m hm (by omega), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h' : j + 1 ∣ m <;> simp [etaPulse, hn, eta_dvd11, h']
  · rw [if_neg hd]
    apply Finset.sum_eq_zero
    intro j hj
    have h' : ¬ 11 * (j + 1) ∣ n :=
      fun hh => hd (dvd_trans (show 11 ∣ 11 * (j + 1) from ⟨_, rfl⟩) hh)
    simp [etaPulse, hn, h']

theorem coeff_etaTrace (n M : ℕ) (h : n ≤ M) :
    PowerSeries.coeff n (etaTrace M) = etaWeight n := by
  unfold etaTrace etaWeight
  rw [map_sum]
  simp only [map_add, Finset.sum_add_distrib]
  by_cases hn : n = 0
  · subst n
    simp [etaPulse, etaSigma1, Nat.divisors]
  · have h1 : (∑ j ∈ range M, PowerSeries.coeff n (etaPulse (j + 1))) =
        etaSigma1 n := by
      simpa [etaPulse, hn] using eta_sum_dvd M n hn h
    rw [h1, eta_level11 M n hn h]

theorem coeff_etaEuler (n : ℕ) (F : ZPS) :
    PowerSeries.coeff n (etaEuler F) = (n : ℤ) * PowerSeries.coeff n F := by
  rw [etaEuler, ← pow_one EX, PowerSeries.coeff_mul_X_pow']
  cases n with
  | zero => simp
  | succ n => simp [PowerSeries.coeff_derivative, mul_comm]

private theorem eta_coeff_conv (n : ℕ) (F G : ZPS) :
    PowerSeries.coeff n (F * G) =
      ∑ k ∈ range (n + 1), PowerSeries.coeff k F * PowerSeries.coeff (n - k) G := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_bij (fun (p : ℕ × ℕ) _ => p.1) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ hp
    have hij : i + j = n := Finset.mem_antidiagonal.mp hp
    exact Finset.mem_range.mpr (show i < n + 1 by omega)
  · rintro ⟨i,j⟩ hp ⟨a,b⟩ hq hh
    change i = a at hh
    have hp' : i + j = n := Finset.mem_antidiagonal.mp hp
    have hq' : a + b = n := Finset.mem_antidiagonal.mp hq
    have hj : j = b := by omega
    cases hh
    cases hj
    rfl
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    refine ⟨(k, n - k), Finset.mem_antidiagonal.mpr ?_, rfl⟩
    change k + (n - k) = n
    omega
  · rintro ⟨i,j⟩ hp
    have hij : i + j = n := Finset.mem_antidiagonal.mp hp
    have hj : n - i = j := by omega
    simp [hj]

theorem etaBody_trace_recurrence (n : ℕ) :
    (n : ℤ) * PowerSeries.coeff n etaBody =
      (-2) * ∑ j ∈ range n,
        etaWeight (j + 1) * PowerSeries.coeff (n - (j + 1)) etaBody := by
  let f : ℕ → ℤ := fun k =>
    etaWeight k * PowerSeries.coeff (n - k) etaBody
  have hf : f 0 = 0 := by
    simp [f, etaWeight, etaSigma1, Nat.divisors]
  have hcauchy : PowerSeries.coeff n (etaTrace n * etaPref n) =
      ∑ k ∈ range (n + 1), f k := by
    rw [eta_coeff_conv]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ n := by
      have := Finset.mem_range.mp hk
      omega
    dsimp only [f]
    rw [coeff_etaTrace k n hk',
      ← coeff_etaBody (n - k) n (Nat.sub_le n k)]
  have hder : etaEuler (etaPref n) =
      -(etaTrace n * etaPref n + etaTrace n * etaPref n) := by
    rw [etaPref_euler_trace]
    ring
  have hc := congrArg (PowerSeries.coeff n) hder
  rw [coeff_etaEuler, ← coeff_etaBody n n (le_refl n),
    map_neg, map_add, hcauchy, eta_sum_from_one f hf n] at hc
  change (n : ℤ) * PowerSeries.coeff n etaBody =
    (-2) * ∑ j ∈ range n, f (j + 1)
  rw [hc]
  ring

end LeanMathContribution

#print axioms LeanMathContribution.etaBody_trace_recurrence
