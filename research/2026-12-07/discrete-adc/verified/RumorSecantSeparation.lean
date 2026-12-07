import Mathlib.Tactic

/-!
Woomou: arithmetic separation of rational lines following common rumor digits.
-/

namespace Woomou.RumorSeparation

def coord (p : ℤ) (q : ℕ) : ℚ :=
  (p : ℚ) / (q : ℚ)

def det (p p' : ℤ) (q q' : ℕ) : ℤ :=
  p * (q' : ℤ) - p' * (q : ℤ)

/-- Exact signed determinant, with no reducedness hypothesis. -/
theorem coord_det (p p' : ℤ) {q q' : ℕ}
    (hq : 0 < q) (hq' : 0 < q') :
    ((q : ℚ) * (q' : ℚ)) * (coord p q - coord p' q') =
      (det p p' q q' : ℚ) := by
  have hn : (q : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hq)
  have hn' : (q' : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hq')
  unfold coord det
  push_cast
  field_simp [hn, hn'] <;> ring

/-- Exact absolute separation at any rational scale. -/
theorem scaled_det (p p' : ℤ) {q q' : ℕ}
    (hq : 0 < q) (hq' : 0 < q') (t : ℚ) :
    ((q : ℚ) * (q' : ℚ)) * |t * (coord p q - coord p' q')| =
      |t| * |(det p p' q q' : ℚ)| := by
  have h := congrArg (fun v : ℚ => |v|) (coord_det p p' hq hq')
  change |((q : ℚ) * (q' : ℚ)) * (coord p q - coord p' q')| =
    |(det p p' q q' : ℚ)| at h
  have hn : (0 : ℚ) ≤ (q : ℚ) * (q' : ℚ) := by positivity
  rw [abs_mul, abs_of_nonneg hn] at h
  rw [abs_mul, ← h]
  ring

private theorem int_unit_gap {k : ℤ} (hk : k ≠ 0) :
    (1 : ℚ) ≤ |(k : ℚ)| := by
  apply le_of_not_gt
  intro h
  obtain ⟨hl, hu⟩ := abs_lt.mp h
  have hi : (-1 : ℤ) < k := by exact_mod_cast hl
  have hj : k < (1 : ℤ) := by exact_mod_cast hu
  omega

/-- A known divisor of the nonzero determinant strengthens the unit gap. -/
theorem divisor_separation (p p' : ℤ) {q q' : ℕ}
    (hq : 0 < q) (hq' : 0 < q') (t : ℚ) {g : ℤ}
    (hg : g ∣ det p p' q q') (hne : coord p q ≠ coord p' q') :
    |t| * |(g : ℚ)| ≤
      ((q : ℚ) * (q' : ℚ)) * |t * (coord p q - coord p' q')| := by
  have hd : det p p' q q' ≠ 0 := by
    intro hz
    have he : ((q : ℚ) * (q' : ℚ)) * (coord p q - coord p' q') = 0 := by
      simpa only [hz, Int.cast_zero] using coord_det p p' hq hq'
    have hp : (0 : ℚ) < (q : ℚ) * (q' : ℚ) :=
      mul_pos (by exact_mod_cast hq) (by exact_mod_cast hq')
    exact hne (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (ne_of_gt hp)))
  obtain ⟨k, hk⟩ := hg
  have hk0 : k ≠ 0 := by
    intro hz
    apply hd
    simpa only [hz, mul_zero] using hk
  calc
    |t| * |(g : ℚ)| = (|t| * |(g : ℚ)|) * 1 := (mul_one _).symm
    _ ≤ (|t| * |(g : ℚ)|) * |(k : ℚ)| :=
      mul_le_mul_of_nonneg_left (int_unit_gap hk0)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = _ := by
      rw [scaled_det p p' hq hq' t, hk, Int.cast_mul,
        abs_mul (g : ℚ) (k : ℚ), mul_assoc]

/-- In particular, `divisor_separation` applies with the denominator gcd. -/
theorem gcd_dvd_det (p p' : ℤ) (q q' : ℕ) :
    (Nat.gcd q q' : ℤ) ∣ det p p' q q' := by
  obtain ⟨s, hs⟩ := Nat.gcd_dvd_left q q'
  obtain ⟨s', hs'⟩ := Nat.gcd_dvd_right q q'
  have h : (q : ℤ) = (Nat.gcd q q' : ℤ) * (s : ℤ) := by
    exact_mod_cast hs
  have h' : (q' : ℤ) = (Nat.gcd q q' : ℤ) * (s' : ℤ) := by
    exact_mod_cast hs'
  refine ⟨p * (s' : ℤ) - p' * (s : ℤ), ?_⟩
  unfold det
  rw [h, h']
  ring

private theorem eq_of_small (p p' : ℤ) {q q' : ℕ}
    (hq : 0 < q) (hq' : 0 < q') {t : ℚ}
    (hs : ((q : ℚ) * (q' : ℚ)) * |t * (coord p q - coord p' q')| < t) :
    coord p q = coord p' q' := by
  by_contra hn
  have h := divisor_separation p p' hq hq' t (one_dvd _) hn
  simp only [Int.cast_one, abs_one, mul_one] at h
  exact (not_lt_of_ge ((le_abs_self t).trans h)) hs

/-- `(a,c)` denotes the line `z = a*m + c`. -/
abbrev Line := ℚ × ℚ

/-- The intercept numerator is integral for the SAME denominator as the slope. -/
def line (p s : ℤ) (q : ℕ) : Line :=
  (coord p q, coord s q)

def step (b digit : ℕ) (x : Line) : Line :=
  ((b : ℚ) * x.1 - (digit : ℚ), (b : ℚ) * (x.2 - x.1))

def run (b : ℕ) (d : ℕ → ℕ) (x : Line) : ℕ → Line
  | 0 => x
  | k + 1 => step b (d k) (run b d x k)

/-- Exact differences after two runs agreeing only on digits `0,...,r-1`. -/
theorem run_diff (b : ℕ) (d e : ℕ → ℕ) (x y : Line) (r : ℕ)
    (hw : ∀ i < r, d i = e i) :
    (run b d x r).1 - (run b e y r).1 =
        (b : ℚ)^r * (x.1 - y.1) ∧
    (run b d x r).2 - (run b e y r).2 =
        (b : ℚ)^r * ((x.2 - y.2) - (r : ℚ) * (x.1 - y.1)) := by
  revert hw
  induction r with
  | zero =>
      intro _
      simp [run]
  | succ r ih =>
      intro hw
      obtain ⟨ha, hc⟩ :=
        ih (fun i hi => hw i (Nat.lt_trans hi (Nat.lt_succ_self r)))
      have hd : d r = e r := hw r (Nat.lt_succ_self r)
      constructor
      · simp only [run, step, hd, pow_succ]
        linear_combination (b : ℚ) * ha
      · simp only [run, step, Nat.cast_succ, pow_succ]
        linear_combination (b : ℚ) * hc - (b : ℚ) * ha

/-- Product-denominator test using the actual two endpoint differences.
No dyadic range or fixed coordinate bounds are required here. -/
theorem eq_of_small_endpoints {b r q q' : ℕ}
    (p s p' s' : ℤ) (d e : ℕ → ℕ)
    (hq : 0 < q) (hq' : 0 < q') (hw : ∀ i < r, d i = e i)
    (ha : ((q : ℚ) * (q' : ℚ)) *
        |(run b d (line p s q) r).1 - (run b e (line p' s' q') r).1| <
          (b : ℚ)^r)
    (hc : ((q : ℚ) * (q' : ℚ)) *
        |(run b d (line p s q) r).2 - (run b e (line p' s' q') r).2| <
          (b : ℚ)^r) :
    line p s q = line p' s' q' := by
  obtain ⟨hA, hC⟩ := run_diff b d e (line p s q) (line p' s' q') r hw
  rw [hA] at ha
  have hp : coord p q = coord p' q' :=
    eq_of_small p p' hq hq' (t := (b : ℚ)^r) ha
  have hz : (line p s q).1 - (line p' s' q').1 = 0 := sub_eq_zero.mpr hp
  rw [hz, mul_zero, sub_zero] at hC
  rw [hC] at hc
  have hs : coord s q = coord s' q' :=
    eq_of_small s s' hq hq' (t := (b : ℚ)^r) hc
  exact Prod.ext hp hs

def Bounded (x : Line) : Prop :=
  |x.1| ≤ 2 ∧ |x.2| ≤ 4

private theorem sub_bound {x y M : ℚ} (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |x - y| ≤ M + M := by
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
  obtain ⟨hy₁, hy₂⟩ := abs_le.mp hy
  apply abs_le.mpr
  constructor <;> linarith

/-- The strict upper band endpoint makes `32 * U^2` sufficient. -/
theorem band32 {b r U q q' : ℕ} (p s p' s' : ℤ) (d e : ℕ → ℕ)
    (hq : U ≤ q ∧ q < 2 * U) (hq' : U ≤ q' ∧ q' < 2 * U)
    (hpow : 32 * U^2 ≤ b^r) (hw : ∀ i < r, d i = e i)
    (hx : Bounded (run b d (line p s q) r))
    (hy : Bounded (run b e (line p' s' q') r)) :
    line p s q = line p' s' q' := by
  obtain ⟨hlo, hhi⟩ := hq
  obtain ⟨hlo', hhi'⟩ := hq'
  have hpos : 0 < q := by omega
  have hpos' : 0 < q' := by omega
  have hu : (q : ℚ) < 2 * (U : ℚ) := by exact_mod_cast hhi
  have hu' : (q' : ℚ) < 2 * (U : ℚ) := by exact_mod_cast hhi'
  have hqq : (q : ℚ) * (q' : ℚ) < (2 * (U : ℚ)) * (2 * (U : ℚ)) := calc
    (q : ℚ) * (q' : ℚ) < (2 * (U : ℚ)) * (q' : ℚ) :=
      mul_lt_mul_of_pos_right hu (by exact_mod_cast hpos')
    _ ≤ (2 * (U : ℚ)) * (2 * (U : ℚ)) :=
      mul_le_mul_of_nonneg_left hu'.le (by positivity)
  have h8 : ((q : ℚ) * (q' : ℚ)) * 8 < (b : ℚ)^r := calc
    ((q : ℚ) * (q' : ℚ)) * 8 < ((2 * (U : ℚ)) * (2 * (U : ℚ))) * 8 :=
      mul_lt_mul_of_pos_right hqq (by norm_num)
    _ = (32 : ℚ) * (U : ℚ)^2 := by ring
    _ ≤ (b : ℚ)^r := by exact_mod_cast hpow
  have hn : (0 : ℚ) ≤ (q : ℚ) * (q' : ℚ) := by positivity
  have ha := sub_bound hx.1 hy.1
  have hc := sub_bound hx.2 hy.2
  refine eq_of_small_endpoints (b := b) p s p' s' d e hpos hpos' hw ?_ ?_
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hn) h8
    exact ha.trans (by norm_num)
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hn) h8
    exact hc.trans (by norm_num)

/-- Woomou's cross-path identification lemma at the requested threshold. -/
theorem common_digits_line_eq {b r U q q' : ℕ}
    (p s p' s' : ℤ) (d e : ℕ → ℕ)
    (hq : U ≤ q ∧ q < 2 * U) (hq' : U ≤ q' ∧ q' < 2 * U)
    (hpow : 36 * U^2 ≤ b^r) (hw : ∀ i < r, d i = e i)
    (hx : Bounded (run b d (line p s q) r))
    (hy : Bounded (run b e (line p' s' q') r)) :
    line p s q = line p' s' q' := by
  have h32 : 32 * U^2 ≤ b^r :=
    le_trans (Nat.mul_le_mul_right (U^2) (by decide : 32 ≤ 36)) hpow
  exact band32 p s p' s' d e hq hq' h32 hw hx hy

end Woomou.RumorSeparation

#print axioms Woomou.RumorSeparation.common_digits_line_eq
