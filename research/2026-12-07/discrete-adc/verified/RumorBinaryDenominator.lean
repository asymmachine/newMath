import Mathlib.Tactic

/-!
# Woomou's exact denominator core for A177356

`popcount` is defined locally by binary division. Its zero, even, and odd
equations identify it independently of any particular bit-count API.
-/

namespace Woomou.A177356

def popcount (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else popcount (n / 2) + n % 2
termination_by n
decreasing_by omega

@[simp] theorem popcount_zero : popcount 0 = 0 := by
  rw [popcount] <;> simp

private theorem popcount_step (n : ℕ) (hn : n ≠ 0) :
    popcount n = popcount (n / 2) + n % 2 := by
  rw [popcount] <;> simp [hn]

theorem popcount_even (k : ℕ) : popcount (2 * k) = popcount k := by
  by_cases hk : k = 0
  · simp [hk]
  · have hd : 2 * k / 2 = k := by omega
    have hr : 2 * k % 2 = 0 := by omega
    simpa only [hd, hr, Nat.add_zero] using
      popcount_step (2 * k) (by omega)

theorem popcount_odd (k : ℕ) :
    popcount (2 * k + 1) = popcount k + 1 := by
  have hd : (2 * k + 1) / 2 = k := by omega
  have hr : (2 * k + 1) % 2 = 1 := by omega
  simpa only [hd, hr] using popcount_step (2 * k + 1) (by omega)

/-- The odd multiplier left after cancellation in the step `j → j+1`.
The exponent `s` is the exponent of HALF the new denominator. -/
theorem binary_carry (j : ℕ) :
    ∃ s k : ℕ, popcount (j + 1) = s + 1 ∧
      (j + 1) * 2 ^ s = (2 * k + 1) * 2 ^ popcount j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    obtain ⟨m, hm⟩ : ∃ m : ℕ, j = 2 * m ∨ j = 2 * m + 1 :=
      ⟨j / 2, by omega⟩
    rcases hm with hm | hm
    · refine ⟨popcount m, m, ?_, ?_⟩
      · rw [hm, popcount_odd]
      · rw [hm, popcount_even]
    · obtain ⟨s, k, hs, hk⟩ := ih m (by omega)
      have hj : j + 1 = 2 * (m + 1) := by omega
      refine ⟨s, k, ?_, ?_⟩
      · rw [hj, popcount_even, hs]
      · calc
          (j + 1) * 2 ^ s = 2 * ((m + 1) * 2 ^ s) := by
            rw [hj] <;> ring
          _ = 2 * ((2 * k + 1) * 2 ^ popcount m) := by rw [hk]
          _ = (2 * k + 1) * 2 ^ popcount j := by
            rw [hm, popcount_odd, pow_succ] <;> ring

/-- Integer corrections need not be floors. Starting at any odd integer,
the scaled coordinate is an odd integer at every index. -/
theorem scaled_odd
    (v : ℕ → ℚ) (a : ℕ → ℤ)
    (h0 : ∃ t : ℤ, v 0 = ((2 * t + 1 : ℤ) : ℚ))
    (step : ∀ j : ℕ,
      v (j + 1) = -((j : ℚ) + 1) * v j / 2 + (a j : ℚ))
    (j : ℕ) :
    ∃ t : ℤ, (2 : ℚ) ^ popcount j * v j = ((2 * t + 1 : ℤ) : ℚ) := by
  induction j with
  | zero =>
    simpa only [popcount_zero, pow_zero, one_mul] using h0
  | succ j ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨s, k, hs, hk⟩ := binary_carry j
    have hkq := congrArg (fun n : ℕ => (n : ℚ)) hk
    push_cast at hkq
    refine ⟨(2 : ℤ) ^ s * a j - ((k : ℤ) * (2 * t + 1) + t + 1), ?_⟩
    calc
      (2 : ℚ) ^ popcount (j + 1) * v (j + 1) =
          -(((j : ℚ) + 1) * (2 : ℚ) ^ s) * v j +
            2 * ((2 : ℚ) ^ s * (a j : ℚ)) := by
              rw [step j, hs, pow_succ] <;> ring
      _ = -(2 * (k : ℚ) + 1) * ((2 : ℚ) ^ popcount j * v j) +
            2 * ((2 : ℚ) ^ s * (a j : ℚ)) := by
              rw [hkq] <;> ring
      _ = _ := by rw [ht] <;> push_cast <;> ring

/-- Woomou's coordinates for `c = 2`, `r = 1`. -/
noncomputable def u : ℕ → ℚ
  | 0 => 1
  | j + 1 =>
      -((j : ℚ) + 1) * u j / 2 + ((⌊u j / 2⌋ : ℤ) : ℚ)

theorem u_scaled_odd (j : ℕ) :
    ∃ t : ℤ, (2 : ℚ) ^ popcount j * u j = ((2 * t + 1 : ℤ) : ℚ) := by
  refine scaled_odd u (fun i => ⌊u i / 2⌋) ?_ ?_ j
  · exact ⟨0, by norm_num [u]⟩
  · intro i
    rfl

/-! Relate a scaled-coordinate identity to Lean's canonical `Rat.den`. -/

private theorem den_mul (x : ℚ) : (x.den : ℚ) * x = (x.num : ℚ) := by
  have hn : x.den ≠ 0 := x.den_nz
  have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast hn
  have hf : (x.num : ℚ) / (x.den : ℚ) = x := by
    first | exact Rat.num_div_den x | exact?
  calc
    (x.den : ℚ) * x =
        (x.den : ℚ) * ((x.num : ℚ) / (x.den : ℚ)) :=
      congrArg (fun y : ℚ => (x.den : ℚ) * y) hf.symm
    _ = _ := by field_simp [hd] <;> ring

private theorem cross_eq (x : ℚ) (d z : ℤ)
    (h : (d : ℚ) * x = (z : ℚ)) :
    (x.den : ℤ) * z = d * x.num := by
  have hc : (((x.den : ℤ) * z : ℤ) : ℚ) = ((d * x.num : ℤ) : ℚ) := by
    push_cast
    rw [← h, ← den_mul x] <;> ring
  exact_mod_cast hc

theorem clears_iff_den_dvd (x : ℚ) (d : ℕ) :
    (∃ z : ℤ, (d : ℚ) * x = (z : ℚ)) ↔ x.den ∣ d := by
  constructor
  · rintro ⟨z, hz⟩
    have hi := (cross_eq x (d : ℤ) z (by simpa using hz)).symm
    have hn : d * x.num.natAbs = x.den * z.natAbs := by
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hi
    have hd : x.den ∣ x.num.natAbs * d :=
      ⟨z.natAbs, (Nat.mul_comm _ _).trans hn⟩
    have hc : Nat.Coprime x.den x.num.natAbs := Nat.Coprime.symm x.reduced
    first
    | exact hc.dvd_of_dvd_mul_left hd
    | exact hc.dvd_of_dvd_mul_right hd
    | exact?
  · rintro ⟨k, hk⟩
    refine ⟨(k : ℤ) * x.num, ?_⟩
    calc
      (d : ℚ) * x = (k : ℚ) * ((x.den : ℚ) * x) := by
        rw [hk] <;> push_cast <;> ring
      _ = _ := by rw [den_mul x] <;> push_cast <;> ring

/-- Explicit Bézout identity, also for negative odd numerators. -/
private theorem odd_bezout (t : ℤ) (e : ℕ) :
    ∃ a b : ℤ, a * (2 * t + 1) + b * (2 : ℤ) ^ e = 1 := by
  induction e with
  | zero => exact ⟨0, 1, by ring⟩
  | succ e ih =>
    obtain ⟨a, b, h⟩ := ih
    refine ⟨a + b * 2 ^ e, -b * t, ?_⟩
    rw [pow_succ]
    linear_combination h

theorem den_of_scaled_odd {x : ℚ} {e : ℕ} {t : ℤ}
    (ht : (2 : ℚ) ^ e * x = ((2 * t + 1 : ℤ) : ℚ)) :
    x.den = 2 ^ e := by
  apply Nat.dvd_antisymm
  · exact (clears_iff_den_dvd x (2 ^ e)).mp ⟨2 * t + 1, by simpa using ht⟩
  · have hz := cross_eq x ((2 : ℤ) ^ e) (2 * t + 1) (by simpa using ht)
    obtain ⟨a, b, hab⟩ := odd_bezout t e
    have hd : (2 : ℤ) ^ e ∣ (x.den : ℤ) := by
      refine ⟨a * x.num + b * (x.den : ℤ), ?_⟩
      linear_combination a * hz - (x.den : ℤ) * hab
    have hd' : ((2 ^ e : ℕ) : ℤ) ∣ (x.den : ℤ) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hd
    exact_mod_cast hd'

/-- The exact reduced denominator, with any additional binary shift. -/
theorem shifted_den (j s : ℕ) :
    (u j / (2 : ℚ) ^ s).den = 2 ^ (popcount j + s) := by
  obtain ⟨t, ht⟩ := u_scaled_odd j
  apply den_of_scaled_odd (t := t)
  calc
    (2 : ℚ) ^ (popcount j + s) * (u j / (2 : ℚ) ^ s) =
        (2 : ℚ) ^ popcount j * u j := by
          have hn : (2 : ℚ) ^ s ≠ 0 := by positivity
          rw [pow_add]
          field_simp [hn] <;> ring
    _ = _ := ht

theorem u_den (j : ℕ) : (u j).den = 2 ^ popcount j := by
  simpa using shifted_den j 0

theorem u_num_odd (j : ℕ) : ∃ t : ℤ, (u j).num = 2 * t + 1 := by
  obtain ⟨t, ht⟩ := u_scaled_odd j
  refine ⟨t, ?_⟩
  have hq : ((u j).num : ℚ) = ((2 * t + 1 : ℤ) : ℚ) := by
    calc
      ((u j).num : ℚ) = ((u j).den : ℚ) * u j := (den_mul (u j)).symm
      _ = _ := by rw [u_den] <;> simpa using ht
  exact_mod_cast hq

theorem half_den (j : ℕ) : (u j / 2).den = 2 ^ (popcount j + 1) := by
  simpa using shifted_den j 1

/-- Exact source-integrality criterion; no destination-range assumption. -/
theorem source_integral_iff (j b : ℕ) :
    (∃ z : ℤ, (b : ℚ) * (u j / 2) = (z : ℚ)) ↔
      2 ^ (popcount j + 1) ∣ b := by
  simpa only [half_den] using clears_iff_den_dvd (u j / 2) b

end Woomou.A177356

#print axioms Woomou.A177356.source_integral_iff
