import Mathlib.Tactic

/-!
# Woomou's survivor-coordinate transition for A177356

The identity is over ℚ. For the remainder test, `hM` identifies the
rational expression `c * b + j + 1` with a positive integer modulus.
No floor properties of `h` or `hNext` are needed for this single step.
-/

namespace Woomou.A177356

theorem transition
    {b c j u h hNext uNext X XNext : ℚ}
    (hc : c ≠ 0)
    (hu : uNext = -(j + 1) * u / c + h)
    (hX : X = b * u - h * (c * b + j))
    (hXNext : XNext = b * uNext - hNext * (c * b + j + 1)) :
    b * X - XNext =
      (b * u / c - b * h + hNext) * (c * b + j + 1) := by
  rw [hX, hXNext, hu]
  field_simp [hc] <;> ring

/-- A rational candidate `y` for the remainder of the integer `a`.
The quotient in `he` is rational too; neither is assumed integral. -/
theorem emod_cast_iff
    {a m : ℤ} {q y : ℚ}
    (hm : 0 < m)
    (he : (a : ℚ) - y = q * (m : ℚ)) :
    ((a % m : ℤ) : ℚ) = y ↔
      (∃ k : ℤ, q = (k : ℚ)) ∧ 0 ≤ y ∧ y < (m : ℚ) := by
  constructor
  · intro hy
    have hi : a % m + m * (a / m) = a := by
      simpa only [add_comm, mul_comm] using (Int.emod_add_mul_ediv a m)
    have hr : ((a % m : ℤ) : ℚ) +
        (m : ℚ) * ((a / m : ℤ) : ℚ) = (a : ℚ) := by
      exact_mod_cast hi
    have hmQ : (m : ℚ) ≠ 0 := by
      exact_mod_cast (ne_of_gt hm)
    refine ⟨⟨a / m, ?_⟩, ?_, ?_⟩
    · have hz : (q - ((a / m : ℤ) : ℚ)) * (m : ℚ) = 0 := by
        linear_combination hy - he - hr
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hmQ)
    · rw [← hy]
      exact_mod_cast (Int.emod_nonneg a (ne_of_gt hm))
    · rw [← hy]
      exact_mod_cast (Int.emod_lt_of_pos a hm)
  · rintro ⟨⟨k, rfl⟩, hy0, hym⟩
    let r : ℤ := a - k * m
    have hcast : (r : ℚ) = y := by
      change ((a - k * m : ℤ) : ℚ) = y
      push_cast
      linear_combination he
    rw [← hcast] at hy0 hym
    have hr0 : 0 ≤ r := by exact_mod_cast hy0
    have hrm : r < m := by exact_mod_cast hym
    have hdecomp : r + k * m = a := sub_add_cancel a (k * m)
    have hrem : a % m = r := calc
      a % m = (r + k * m) % m :=
        congrArg (fun t : ℤ => t % m) hdecomp.symm
      _ = r % m := by rw [Int.add_emod] <;> simp
      _ = r := Int.emod_eq_of_lt hr0 hrm
    exact (congrArg (fun t : ℤ => (t : ℚ)) hrem).trans hcast

/-- Signed integer step. `hX` identifies the actual source state `x`
with its survivor coordinate. -/
theorem int_step_iff
    {b x m h hNext : ℤ} {c j u uNext XNext : ℚ}
    (hc : c ≠ 0) (hm : 0 < m)
    (hM : (m : ℚ) = c * (b : ℚ) + j + 1)
    (hu : uNext = -(j + 1) * u / c + (h : ℚ))
    (hX : (x : ℚ) = (b : ℚ) * u - (h : ℚ) * (c * (b : ℚ) + j))
    (hXNext : XNext = (b : ℚ) * uNext -
      (hNext : ℚ) * (c * (b : ℚ) + j + 1)) :
    (((b * x) % m : ℤ) : ℚ) = XNext ↔
      (∃ k : ℤ, (b : ℚ) * u / c = (k : ℚ)) ∧
      0 ≤ XNext ∧ XNext < (m : ℚ) := by
  have hid := transition hc hu hX hXNext
  rw [← hM] at hid
  have he : ((b * x : ℤ) : ℚ) - XNext =
      ((b : ℚ) * u / c - (b : ℚ) * (h : ℚ) + (hNext : ℚ)) *
        (m : ℚ) := by
    simpa only [Int.cast_mul] using hid
  refine (emod_cast_iff hm he).trans ?_
  constructor
  · rintro ⟨⟨k, hk⟩, hrange⟩
    refine ⟨⟨k + b * h - hNext, ?_⟩, hrange⟩
    push_cast
    linear_combination hk
  · rintro ⟨⟨k, hk⟩, hrange⟩
    refine ⟨⟨k - b * h + hNext, ?_⟩, hrange⟩
    push_cast
    linear_combination hk

/-- Natural-number recurrence step. The left side computes multiplication
and `%` in ℕ before casting; the floor values `h`, `hNext` remain signed. -/
theorem nat_step_iff
    {b x m : ℕ} {h hNext : ℤ} {c j u uNext XNext : ℚ}
    (hc : c ≠ 0) (hm : 0 < m)
    (hM : (m : ℚ) = c * (b : ℚ) + j + 1)
    (hu : uNext = -(j + 1) * u / c + (h : ℚ))
    (hX : (x : ℚ) = (b : ℚ) * u - (h : ℚ) * (c * (b : ℚ) + j))
    (hXNext : XNext = (b : ℚ) * uNext -
      (hNext : ℚ) * (c * (b : ℚ) + j + 1)) :
    (((b * x) % m : ℕ) : ℚ) = XNext ↔
      (∃ k : ℤ, (b : ℚ) * u / c = (k : ℚ)) ∧
      0 ≤ XNext ∧ XNext < (m : ℚ) := by
  have hmZ : 0 < (m : ℤ) := by exact_mod_cast hm
  have H := int_step_iff
    (b := (b : ℤ)) (x := (x : ℤ)) (m := (m : ℤ))
    (h := h) (hNext := hNext) (c := c) (j := j)
    (u := u) (uNext := uNext) (XNext := XNext)
    hc hmZ (by simpa only [Int.cast_natCast] using hM) hu
    (by simpa only [Int.cast_natCast] using hX)
    (by simpa only [Int.cast_natCast] using hXNext)
  have hmod : ((b : ℤ) * (x : ℤ)) % (m : ℤ) =
      (((b * x) % m : ℕ) : ℤ) := by
    first | rfl | norm_cast
  rw [hmod] at H
  simpa only [Int.cast_natCast] using H

end Woomou.A177356

#print axioms Woomou.A177356.nat_step_iff
