import Mathlib.Tactic

/-!
# Expanding errors
Credit: Woomou.

These lemmas concern real error sequences. They do not assume or assert
termination of a rumor sequence.
-/

namespace Woomou

/-- `P` holds at every index from some cutoff onward. -/
def OnTail (P : ℕ → Prop) : Prop :=
  ∃ N : ℕ, ∀ k : ℕ, N ≤ k → P k

/-- A linear lower bound on the powers suffices for the Archimedean argument. -/
private theorem linear_le_pow {a : ℝ} (ha : 2 ≤ a) (t : ℕ) :
    (t : ℝ) + 1 ≤ a ^ t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [Nat.cast_succ, pow_succ]
    have ht : 0 ≤ (t : ℝ) := by positivity
    have hp : 0 ≤ a ^ t := pow_nonneg (by linarith : 0 ≤ a) t
    calc
      (t : ℝ) + 1 + 1 ≤ a ^ t * 2 := by linarith only [ih, ht]
      _ ≤ a ^ t * a := mul_le_mul_of_nonneg_left ha hp

/-- If the bound and the exact recurrence both hold from `N`, then the
error is zero from that very same `N`. No bound before `N` is needed. -/
theorem expanding_error_from (a : ℝ) (ha : 2 ≤ a) (e : ℕ → ℝ)
    (N : ℕ) (C : ℝ)
    (hbound : ∀ k : ℕ, N ≤ k → |e k| ≤ C)
    (hstep : ∀ k : ℕ, N ≤ k → e (k + 1) = a * e k) :
    ∀ k : ℕ, N ≤ k → e k = 0 := by
  intro k hk
  have ha0 : 0 ≤ a := by linarith
  have hpow (t : ℕ) : |e (k + t)| = a ^ t * |e k| := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.add_succ, hstep (k + t) (by omega), abs_mul,
          abs_of_nonneg ha0, ih, pow_succ]
      ring
  by_contra hn
  have hx : 0 < |e k| := abs_pos.mpr hn
  obtain ⟨t, ht⟩ := exists_nat_gt (C / |e k|)
  have hlarge : C < (t : ℝ) * |e k| := (div_lt_iff₀ hx).mp ht
  have ht_le : (t : ℝ) ≤ a ^ t := by
    linarith only [linear_le_pow ha t]
  have htop := hbound (k + t) (by omega)
  rw [hpow t] at htop
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right ht_le hx.le).trans htop)) hlarge

/-- Uniform boundedness and eventual exact expansion imply eventual vanishing. -/
theorem expanding_error (b : ℤ) (hb : 2 ≤ b) (e : ℕ → ℝ)
    (hbound : ∃ C : ℝ, ∀ k : ℕ, |e k| ≤ C)
    (hstep : OnTail (fun k => e (k + 1) = (b : ℝ) * e k)) :
    OnTail (fun k => e k = 0) := by
  obtain ⟨C, hC⟩ := hbound
  obtain ⟨N, hN⟩ := hstep
  exact ⟨N, expanding_error_from (b : ℝ) (by exact_mod_cast hb) e N C
    (fun k _ => hC k) hN⟩

/-- Two consecutive small errors force an integral one-step defect to vanish:
its absolute value is strictly less than `(1 + a) / (a + 1) = 1`. -/
theorem small_integer_defect_step {a x y : ℝ} (ha : 2 ≤ a)
    (hx : |x| < 1 / (a + 1)) (hy : |y| < 1 / (a + 1))
    (hdefect : ∃ m : ℤ, y - a * x = (m : ℝ)) :
    y = a * x := by
  obtain ⟨m, hm⟩ := hdefect
  have ha0 : 0 < a := by linarith
  have hden : a + 1 ≠ 0 := ne_of_gt (by linarith)
  have habs : |(m : ℝ)| < 1 := by
    calc
      |(m : ℝ)| = |y + -(a * x)| := by rw [← hm, sub_eq_add_neg]
      _ ≤ |y| + |(-(a * x))| := abs_add_le _ _
      _ = |y| + a * |x| := by rw [abs_neg, abs_mul, abs_of_nonneg ha0.le]
      _ < 1 / (a + 1) + a * (1 / (a + 1)) :=
        add_lt_add hy (mul_lt_mul_of_pos_left hx ha0)
      _ = 1 := by field_simp [hden] <;> ring
  obtain ⟨hlo, hhi⟩ := abs_lt.mp habs
  have hlo' : (-1 : ℤ) < m := by exact_mod_cast hlo
  have hhi' : m < (1 : ℤ) := by exact_mod_cast hhi
  have hm0 : m = 0 := by omega
  apply sub_eq_zero.mp
  simpa only [hm0, Int.cast_zero] using hm

/-- Eventual integrality of the defects and the eventual strict error bound
suffice. The two hypotheses may start at different cutoffs. -/
theorem integer_defect_expanding_error (b : ℤ) (hb : 2 ≤ b) (e : ℕ → ℝ)
    (hdefect : OnTail (fun k =>
      ∃ m : ℤ, e (k + 1) - (b : ℝ) * e k = (m : ℝ)))
    (hsmall : OnTail (fun k => |e k| < 1 / ((b : ℝ) + 1))) :
    OnTail (fun k => e k = 0) := by
  obtain ⟨D, hD⟩ := hdefect
  obtain ⟨S, hS⟩ := hsmall
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  refine ⟨max D S, expanding_error_from (b : ℝ) hbR e (max D S)
    (1 / ((b : ℝ) + 1)) ?_ ?_⟩
  · intro k hk
    exact (hS k ((le_max_right D S).trans hk)).le
  · intro k hk
    have hd : D ≤ k := (le_max_left D S).trans hk
    have hs : S ≤ k := (le_max_right D S).trans hk
    exact small_integer_defect_step hbR (hS k hs)
      (hS (k + 1) (by omega)) (hD k hd)

end Woomou

#print axioms Woomou.integer_defect_expanding_error
