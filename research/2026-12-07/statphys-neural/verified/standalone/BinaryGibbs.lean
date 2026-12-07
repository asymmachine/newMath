import Mathlib.Tactic

namespace BinaryGibbs

theorem visible_gap {K : Type*} [Field K] {a b c d : K}
    (hr0 : a + b ≠ 0) (hr1 : c + d ≠ 0)
    (hs0 : a + c ≠ 0) (hs1 : b + d ≠ 0) :
    (a / (a + b) * (a / (a + c)) +
     b / (a + b) * (b / (b + d))) -
    (c / (c + d) * (a / (a + c)) +
     d / (c + d) * (b / (b + d))) =
    (a * d - b * c)^2 /
      ((a + b) * (c + d) * (a + c) * (b + d)) := by
  field_simp [hr0, hr1, hs0, hs1] <;> ring

theorem denom_pos {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {a b c d : K}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    0 < (a + b) * (c + d) * (a + c) * (b + d) := by
  exact mul_pos
    (mul_pos (mul_pos (add_pos ha hb) (add_pos hc hd)) (add_pos ha hc))
    (add_pos hb hd)

abbrev Row (K : Type*) := K × K
abbrev Mat (K : Type*) := Row K × Row K

def kernel {K : Type*} [Field K] (a b c d : K) : Mat K :=
  ((a / (a+b) * (a / (a+c)) + b / (a+b) * (b / (b+d)),
    a / (a+b) * (c / (a+c)) + b / (a+b) * (d / (b+d))),
   (c / (c+d) * (a / (a+c)) + d / (c+d) * (b / (b+d)),
    c / (c+d) * (c / (a+c)) + d / (c+d) * (d / (b+d))))

def rate {K : Type*} [Field K] (a b c d : K) : K :=
  (a*d-b*c)^2 / ((a+b)*(c+d)*(a+c)*(b+d))

def act {K : Type*} [Field K] (u : Row K) (M : Mat K) : Row K :=
  (u.1*M.1.1 + u.2*M.2.1, u.1*M.1.2 + u.2*M.2.2)

section Field
variable {K : Type*} [Field K] {a b c d : K}
  (hr0 : a+b ≠ 0) (hr1 : c+d ≠ 0) (hs0 : a+c ≠ 0) (hs1 : b+d ≠ 0)

include hr0 hs0 hs1 in
theorem row_zero_sum_one : (kernel a b c d).1.1 + (kernel a b c d).1.2 = 1 := by
  unfold kernel
  dsimp only
  field_simp [hr0, hs0, hs1] <;> ring

include hr1 hs0 hs1 in
theorem row_one_sum_one : (kernel a b c d).2.1 + (kernel a b c d).2.2 = 1 := by
  unfold kernel
  dsimp only
  field_simp [hr1, hs0, hs1] <;> ring

include hr0 hr1 hs0 hs1 in
theorem signed_step (s : K) : act (s,-s) (kernel a b c d) =
    (rate a b c d * s, -(rate a b c d * s)) := by
  apply Prod.ext <;> dsimp [act, kernel, rate] <;>
    field_simp [hr0,hr1,hs0,hs1] <;> ring

def iterate {K : Type*} [Field K] (M : Mat K) : ℕ → Row K → Row K
  | 0, u => u
  | n+1, u => act (iterate M n u) M

include hr0 hr1 hs0 hs1 in
theorem signed_iterate (n : ℕ) (s : K) :
    iterate (kernel a b c d) n (s,-s) =
      ((rate a b c d)^n*s, -((rate a b c d)^n*s)) := by
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
    simp only [iterate, ih]
    rw [signed_step hr0 hr1 hs0 hs1]
    congr 1 <;> ring

include hr0 hr1 hs0 hs1 in
theorem stationary (hz : a+b+c+d ≠ 0) :
    act ((a+b)/(a+b+c+d), (c+d)/(a+b+c+d)) (kernel a b c d) =
      ((a+b)/(a+b+c+d), (c+d)/(a+b+c+d)) := by
  apply Prod.ext <;> dsimp [act, kernel] <;>
    field_simp [hr0,hr1,hs0,hs1,hz] <;> ring

end Field

section Ordered
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {a b c d : K} (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)

include ha hb hc hd

theorem rate_nonneg : 0 ≤ rate a b c d :=
  div_nonneg (sq_nonneg _) (denom_pos ha hb hc hd).le

theorem rate_lt_one : rate a b c d < 1 := by
  have h01 : 0 < (kernel a b c d).1.2 := by
    exact add_pos (mul_pos (div_pos ha (add_pos ha hb)) (div_pos hc (add_pos ha hc)))
      (mul_pos (div_pos hb (add_pos ha hb)) (div_pos hd (add_pos hb hd)))
  have h10 : 0 < (kernel a b c d).2.1 := by
    exact add_pos (mul_pos (div_pos hc (add_pos hc hd)) (div_pos ha (add_pos ha hc)))
      (mul_pos (div_pos hd (add_pos hc hd)) (div_pos hb (add_pos hb hd)))
  have hrow := row_zero_sum_one (add_pos ha hb).ne' (add_pos ha hc).ne' (add_pos hb hd).ne'
  have hgap : (kernel a b c d).1.1 - (kernel a b c d).2.1 = rate a b c d :=
    visible_gap (add_pos ha hb).ne' (add_pos hc hd).ne' (add_pos ha hc).ne' (add_pos hb hd).ne'
  linarith

theorem rate_eq_zero_iff : rate a b c d = 0 ↔ a*d=b*c := by
  have hden := (denom_pos ha hb hc hd).ne'
  constructor
  · intro h
    have he : rate a b c d * ((a+b)*(c+d)*(a+c)*(b+d)) = (a*d-b*c)^2 :=
      div_mul_cancel₀ _ hden
    rw [h, zero_mul] at he
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp he.symm)
  · intro h
    simp [rate, h]

end Ordered
#print axioms signed_iterate
#print axioms stationary
#print axioms visible_gap
#print axioms signed_step
#print axioms rate_lt_one
#print axioms rate_eq_zero_iff
end BinaryGibbs
