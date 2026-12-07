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


namespace BinaryGibbs

section TVField

variable {K : Type*} [Field K]

def diff (u v : Row K) : Row K :=
  (u.1 - v.1, u.2 - v.2)

theorem diff_act (M : Mat K) (u v : Row K) :
    diff (act u M) (act v M) = act (diff u v) M := by
  apply Prod.ext <;> dsimp only [diff, act] <;> ring

theorem diff_iterate (M : Mat K) (n : ℕ) (u v : Row K) :
    diff (iterate M n u) (iterate M n v) = iterate M n (diff u v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change diff (act (iterate M n u) M) (act (iterate M n v) M) =
      act (iterate M n (diff u v)) M
    rw [diff_act, ih]

theorem diff_of_equal_mass (u v : Row K)
    (hm : u.1 + u.2 = v.1 + v.2) :
    diff u v = (u.1 - v.1, -(u.1 - v.1)) := by
  apply Prod.ext
  · rfl
  · change u.2 - v.2 = -(u.1 - v.1)
    linear_combination hm

theorem diff_kernel_iterate {a b c d : K}
    (hr0 : a + b ≠ 0) (hr1 : c + d ≠ 0)
    (hs0 : a + c ≠ 0) (hs1 : b + d ≠ 0)
    (n : ℕ) (u v : Row K) (hm : u.1 + u.2 = v.1 + v.2) :
    diff (iterate (kernel a b c d) n u) (iterate (kernel a b c d) n v) =
      ((rate a b c d)^n * (u.1 - v.1),
       -((rate a b c d)^n * (u.1 - v.1))) := by
  rw [diff_iterate, diff_of_equal_mass u v hm]
  exact signed_iterate hr0 hr1 hs0 hs1 n (u.1 - v.1)

def piRow (a b c d : K) : Row K :=
  ((a + b) / (a + b + c + d), (c + d) / (a + b + c + d))

theorem iterate_fixed (M : Mat K) (u : Row K) (h : act u M = u) (n : ℕ) :
    iterate M n u = u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change act (iterate M n u) M = u
    rw [ih, h]

end TVField

section TVOrdered

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def IsLaw (u : Row K) : Prop :=
  0 ≤ u.1 ∧ 0 ≤ u.2 ∧ u.1 + u.2 = 1

def l1 (u : Row K) : K :=
  |u.1| + |u.2|

def eventTV (u v : Row K) : K :=
  l1 (diff u v) / 2

theorem half_l1_signed (s : K) : l1 (s, -s) / 2 = |s| := by
  change (|s| + |(-s)|) / 2 = |s|
  rw [abs_neg]
  ring

theorem eventTV_of_equal_mass (u v : Row K)
    (hm : u.1 + u.2 = v.1 + v.2) :
    eventTV u v = |u.1 - v.1| := by
  unfold eventTV
  rw [diff_of_equal_mass u v hm, half_l1_signed]

theorem eq_of_eventTV_zero (u v : Row K) (h : eventTV u v = 0) :
    u = v := by
  change (|u.1 - v.1| + |u.2 - v.2|) / 2 = 0 at h
  have hx : |u.1 - v.1| = 0 := by
    linarith [abs_nonneg (u.1 - v.1), abs_nonneg (u.2 - v.2)]
  have hy : |u.2 - v.2| = 0 := by
    linarith [abs_nonneg (u.1 - v.1), abs_nonneg (u.2 - v.2)]
  exact Prod.ext (sub_eq_zero.mp (abs_eq_zero.mp hx))
    (sub_eq_zero.mp (abs_eq_zero.mp hy))

theorem eventTV_zero_steps (M : Mat K) (u v : Row K) :
    eventTV (iterate M 0 u) (iterate M 0 v) = eventTV u v := rfl

theorem law_act (u : Row K) (M : Mat K)
    (hu : IsLaw u) (h0 : IsLaw M.1) (h1 : IsLaw M.2) :
    IsLaw (act u M) := by
  refine ⟨add_nonneg (mul_nonneg hu.1 h0.1) (mul_nonneg hu.2.1 h1.1),
          add_nonneg (mul_nonneg hu.1 h0.2.1) (mul_nonneg hu.2.1 h1.2.1),
          ?_⟩
  change (u.1 * M.1.1 + u.2 * M.2.1) + (u.1 * M.1.2 + u.2 * M.2.2) = 1
  calc
    _ = u.1 * (M.1.1 + M.1.2) + u.2 * (M.2.1 + M.2.2) := by ring
    _ = 1 := by simp only [h0.2.2, h1.2.2, mul_one, hu.2.2]

variable {a b c d : K} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)

include ha hb hc hd

theorem iterate_isLaw (n : ℕ) (u : Row K) (hu : IsLaw u) :
    IsLaw (iterate (kernel a b c d) n u) := by
  have h0 : IsLaw (kernel a b c d).1 := by
    refine ⟨?_, ?_, row_zero_sum_one (add_pos ha hb).ne'
      (add_pos ha hc).ne' (add_pos hb hd).ne'⟩ <;> dsimp [kernel] <;> positivity
  have h1 : IsLaw (kernel a b c d).2 := by
    refine ⟨?_, ?_, row_one_sum_one (add_pos hc hd).ne'
      (add_pos ha hc).ne' (add_pos hb hd).ne'⟩ <;> dsimp [kernel] <;> positivity
  induction n with
  | zero => exact hu
  | succ n ih => exact law_act _ _ ih h0 h1

theorem eventTV_iterate_of_equal_mass (n : ℕ) (u v : Row K)
    (hm : u.1 + u.2 = v.1 + v.2) :
    eventTV (iterate (kernel a b c d) n u) (iterate (kernel a b c d) n v) =
      (rate a b c d)^n * eventTV u v := by
  have hdiff := diff_kernel_iterate (add_pos ha hb).ne' (add_pos hc hd).ne'
    (add_pos ha hc).ne' (add_pos hb hd).ne' n u v hm
  have hp : 0 ≤ (rate a b c d)^n := pow_nonneg (rate_nonneg ha hb hc hd) n
  calc
    eventTV (iterate (kernel a b c d) n u) (iterate (kernel a b c d) n v) =
        |(rate a b c d)^n * (u.1 - v.1)| := by
          unfold eventTV
          rw [hdiff, half_l1_signed]
    _ = (rate a b c d)^n * eventTV u v := by
          rw [abs_mul, abs_of_nonneg hp, eventTV_of_equal_mass u v hm]

theorem eventTV_iterate_laws (n : ℕ) (u v : Row K)
    (hu : IsLaw u) (hv : IsLaw v) :
    eventTV (iterate (kernel a b c d) n u) (iterate (kernel a b c d) n v) =
      (rate a b c d)^n * eventTV u v :=
  eventTV_iterate_of_equal_mass ha hb hc hd n u v (hu.2.2.trans hv.2.2.symm)

theorem piRow_isLaw : IsLaw (piRow a b c d) := by
  have hz : 0 < a + b + c + d := add_pos (add_pos (add_pos ha hb) hc) hd
  refine ⟨div_nonneg (add_pos ha hb).le hz.le,
          div_nonneg (add_pos hc hd).le hz.le, ?_⟩
  change (a + b) / (a + b + c + d) + (c + d) / (a + b + c + d) = 1
  field_simp [hz.ne'] <;> ring

theorem iterate_piRow (n : ℕ) :
    iterate (kernel a b c d) n (piRow a b c d) = piRow a b c d := by
  apply iterate_fixed
  exact stationary (add_pos ha hb).ne' (add_pos hc hd).ne'
    (add_pos ha hc).ne' (add_pos hb hd).ne'
    (add_pos (add_pos (add_pos ha hb) hc) hd).ne'

theorem eventTV_iterate_pi (n : ℕ) (u : Row K) (hu : IsLaw u) :
    eventTV (iterate (kernel a b c d) n u) (piRow a b c d) =
      (rate a b c d)^n * eventTV u (piRow a b c d) := by
  simpa only [iterate_piRow ha hb hc hd n] using
    (eventTV_iterate_laws ha hb hc hd n u (piRow a b c d) hu
      (piRow_isLaw ha hb hc hd))

-- For a positive 2 × 2 table, independence is the determinant-zero case.
theorem eventTV_iterate_independent (hind : a*d = b*c) (n : ℕ)
    (u v : Row K) (hu : IsLaw u) (hv : IsLaw v) :
    eventTV (iterate (kernel a b c d) n u) (iterate (kernel a b c d) n v) =
      (if n = 0 then eventTV u v else 0) := by
  rw [eventTV_iterate_laws ha hb hc hd n u v hu hv,
      (rate_eq_zero_iff ha hb hc hd).2 hind]
  cases n <;> simp

theorem independent_iterate_eq_pi (hind : a*d = b*c) (n : ℕ)
    (u : Row K) (hu : IsLaw u) :
    iterate (kernel a b c d) (n + 1) u = piRow a b c d := by
  apply eq_of_eventTV_zero
  have h := eventTV_iterate_independent ha hb hc hd hind (n + 1)
    u (piRow a b c d) hu (piRow_isLaw ha hb hc hd)
  simpa [iterate_piRow ha hb hc hd (n + 1)] using h

end TVOrdered

-- Absolute normalization check, not just a comparison of decay ratios.
example (M : Mat ℚ) :
    eventTV (iterate M 0 (1, 0)) (iterate M 0 (0, 1)) = 1 := by
  norm_num [iterate, eventTV, l1, diff]

-- Equal mass cannot be deleted from eventTV_iterate_of_equal_mass.
example :
    eventTV (act (1, 0) (kernel (1 : ℚ) 1 1 1))
            (act (0, 0) (kernel (1 : ℚ) 1 1 1)) ≠
      rate (1 : ℚ) 1 1 1 * eventTV (1, 0) (0, 0) := by
  norm_num [eventTV, l1, diff, act, kernel, rate]

end BinaryGibbs

#print axioms BinaryGibbs.eventTV_iterate_pi
#print axioms BinaryGibbs.independent_iterate_eq_pi
