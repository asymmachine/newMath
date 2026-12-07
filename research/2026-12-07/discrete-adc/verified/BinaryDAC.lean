import Mathlib.Tactic

/-!
# Woomou — ideal binary DAC certificates

Indices are little-endian. Only indices `< n` are used at width `n`.
Codes are not cyclic: the last code has no successor in the code domain.

`weight_error` allows arbitrary binary coefficients, including ones not
presented via a natural-number encoding. `adjacent` uses a recursive
predicate for the exact number of trailing ones. `scan_prefix_iff` is the
loop invariant of an executable monotonicity checker.

The ordered-ring results apply in particular to `ℝ`. The finite regression
checks at the end use `ℤ` so that every comparison is executable and exact.
There are no assumptions about physical hardware.
-/

namespace Woomou
namespace DAC

open scoped BigOperators

def lowSum {A : Type*} [AddCommMonoid A] (w : ℕ → A) (n : ℕ) : A :=
  ∑ i ∈ Finset.range n, w i

private theorem lowSum_zero {A : Type*} [AddCommMonoid A] (w : ℕ → A) :
    lowSum w 0 = 0 := by
  simp [lowSum]

private theorem lowSum_succ {A : Type*} [AddCommMonoid A]
    (w : ℕ → A) (n : ℕ) :
    lowSum w (n + 1) = lowSum w n + w n :=
  Finset.sum_range_succ _ _

private theorem lowSum_head {A : Type*} [AddCommMonoid A]
    (w : ℕ → A) (n : ℕ) :
    lowSum w (n + 1) = w 0 + lowSum (fun i => w (i + 1)) n := by
  induction n with
  | zero => simp [lowSum]
  | succ n ih =>
    calc
      lowSum w (n + 1 + 1) = lowSum w (n + 1) + w (n + 1) :=
        lowSum_succ _ _
      _ = w 0 + (lowSum (fun i => w (i + 1)) n + w (n + 1)) := by
        rw [ih, add_assoc]
      _ = _ := by
        rw [lowSum_succ (fun i => w (i + 1)) n]

/-- `digit i k` is the bit at position `i` of `k`. -/
def digit : ℕ → ℕ → ℕ
  | 0, k => k % 2
  | i + 1, k => digit i (k / 2)

theorem digit_cases (i k : ℕ) : digit i k = 0 ∨ digit i k = 1 := by
  induction i generalizing k with
  | zero =>
    change k % 2 = 0 ∨ k % 2 = 1
    omega
  | succ i ih => exact ih (k / 2)

/-- Offset-free DAC output, using exactly the low `n` bits of `k`. -/
def D {A : Type*} [CommRing A] (n : ℕ) (w : ℕ → A) (k : ℕ) : A :=
  lowSum (fun i => (digit i k : A) * w i) n

private theorem D_succ {A : Type*} [CommRing A]
    (n : ℕ) (w : ℕ → A) (k : ℕ) :
    D (n + 1) w k =
      ((k % 2 : ℕ) : A) * w 0 + D n (fun i => w (i + 1)) (k / 2) := by
  exact lowSum_head (fun i => (digit i k : A) * w i) n

private theorem D_scale {A : Type*} [CommRing A]
    (n : ℕ) (c : A) (w : ℕ → A) (k : ℕ) :
    D n (fun i => c * w i) k = c * D n w k := by
  unfold D lowSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- The ideal weights reconstruct the unsigned code, including at width zero. -/
theorem ideal_value {A : Type*} [CommRing A] (n k : ℕ) (hk : k < 2 ^ n) :
    D n (fun i => (2 : A) ^ i) k = (k : A) := by
  induction n generalizing k with
  | zero =>
    simp only [pow_zero] at hk
    have hz : k = 0 := by omega
    subst k
    simp [D, lowSum]
  | succ n ih =>
    have hk' : k / 2 < 2 ^ n := by
      rw [pow_succ] at hk
      omega
    rw [D_succ]
    simp only [pow_zero, mul_one, pow_succ']
    rw [D_scale, ih (k / 2) hk']
    have hn : k % 2 + 2 * (k / 2) = k := by omega
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      (congrArg (fun z : ℕ => (z : A)) hn)

section Errors

variable {A : Type*} [CommRing A] [LinearOrder A] [IsStrictOrderedRing A]

/-- Arbitrary actual weights, offset, and ideal step size. No sign, ordering,
or matching assumption is imposed on any of them. -/
theorem weight_error (n : ℕ) (b w : ℕ → A) (o Δ : A)
    (hb : ∀ i < n, b i = 0 ∨ b i = 1) :
    |lowSum (fun i => b i * w i) n + o -
        Δ * lowSum (fun i => b i * (2 : A) ^ i) n| ≤
      |o| + lowSum (fun i => |w i - Δ * (2 : A) ^ i|) n := by
  induction n with
  | zero => simp [lowSum]
  | succ n ih =>
    have hp := ih (fun i hi => hb i (by omega))
    have ht : |b n * (w n - Δ * (2 : A) ^ n)| ≤ |w n - Δ * (2 : A) ^ n| := by
      rcases hb n (by omega) with h | h
      · simpa only [h, zero_mul, abs_zero] using
          (abs_nonneg (w n - Δ * (2 : A) ^ n))
      · simp [h]
    simp only [lowSum_succ]
    calc
      _ = |(lowSum (fun i => b i * w i) n + o -
              Δ * lowSum (fun i => b i * (2 : A) ^ i) n) +
            b n * (w n - Δ * (2 : A) ^ n)| := by
              congr 1 <;> ring
      _ ≤ |lowSum (fun i => b i * w i) n + o -
              Δ * lowSum (fun i => b i * (2 : A) ^ i) n| +
            |b n * (w n - Δ * (2 : A) ^ n)| := abs_add_le _ _
      _ ≤ (|o| + lowSum (fun i => |w i - Δ * (2 : A) ^ i|) n) +
            |w n - Δ * (2 : A) ^ n| := add_le_add hp ht
      _ = _ := add_assoc _ _ _

theorem code_error (n k : ℕ) (w : ℕ → A) (o Δ : A) :
    |D n w k + o - Δ * D n (fun i => (2 : A) ^ i) k| ≤
      |o| + lowSum (fun i => |w i - Δ * (2 : A) ^ i|) n := by
  apply weight_error n (fun i => (digit i k : A)) w o Δ
  intro i hi
  rcases digit_cases i k with h | h
  · left
    simp [h]
  · right
    simp [h]

theorem bounded_code_error (n k : ℕ) (w : ℕ → A) (o Δ : A)
    (hk : k < 2 ^ n) :
    |D n w k + o - Δ * (k : A)| ≤
      |o| + lowSum (fun i => |w i - Δ * (2 : A) ^ i|) n := by
  simpa only [ideal_value (A := A) n k hk] using code_error n k w o Δ

end Errors

/-- Exactly `t` trailing ones: stop at a zero bit, and count one for each
one bit removed by division by two. -/
inductive Trailing : ℕ → ℕ → Prop where
  | lowZero (k : ℕ) (h : k % 2 = 0) : Trailing k 0
  | lowOne (k t : ℕ) (h : k % 2 = 1) (tail : Trailing (k / 2) t) :
      Trailing k (t + 1)

/-- Rollover formula. Only the location of the first zero has to fit in the
width. Higher bits of `k` need not be zero. -/
theorem adjacent {A : Type*} [CommRing A] {k t : ℕ} (hr : Trailing k t) :
    ∀ (n : ℕ), t < n → ∀ (w : ℕ → A),
      D n w (k + 1) - D n w k = w t - lowSum w t := by
  induction hr with
  | lowZero k he =>
    intro n ht w
    cases n with
    | zero => omega
    | succ n =>
      have hp : (k + 1) % 2 = 1 := by omega
      have hq : (k + 1) / 2 = k / 2 := by omega
      simp [D_succ, hp, he, hq, lowSum_zero]
  | lowOne k t ho tail ih =>
    intro n ht w
    cases n with
    | zero => omega
    | succ n =>
      have hd := ih n (by omega) (fun i => w (i + 1))
      have hp : (k + 1) % 2 = 0 := by omega
      have hq : (k + 1) / 2 = k / 2 + 1 := by omega
      calc
        _ = (D n (fun i => w (i + 1)) (k / 2 + 1) -
              D n (fun i => w (i + 1)) (k / 2)) - w 0 := by
                simp only [D_succ, hp, hq, ho, Nat.cast_zero, Nat.cast_one,
                  zero_mul, one_mul, zero_add] <;> abel
        _ = _ := by
          rw [hd, lowSum_head w t] <;> abel

/-- No valid non-final code overflows all `n` low bits. -/
theorem exists_trailing (n k : ℕ) (hk : k + 1 < 2 ^ n) :
    ∃ t < n, Trailing k t := by
  induction n generalizing k with
  | zero =>
    simp only [pow_zero] at hk
    omega
  | succ n ih =>
    by_cases he : k % 2 = 0
    · exact ⟨0, by omega, Trailing.lowZero k he⟩
    · have ho : k % 2 = 1 := by omega
      have hk' : k / 2 + 1 < 2 ^ n := by
        rw [pow_succ] at hk
        omega
      obtain ⟨t, ht, hr⟩ := ih (k / 2) hk'
      exact ⟨t + 1, by omega, Trailing.lowOne k t ho hr⟩

/-- Each candidate gap is actually realized, at the code just below `2^t`. -/
theorem trailing_witness (t : ℕ) : Trailing (2 ^ t - 1) t := by
  induction t with
  | zero => exact Trailing.lowZero _ (by decide)
  | succ t ih =>
    rw [pow_succ]
    have hp : 0 < (2 : ℕ) ^ t := pow_pos (by decide) _
    apply Trailing.lowOne
    · omega
    · have hh : ((2 : ℕ) ^ t * 2 - 1) / 2 = 2 ^ t - 1 := by omega
      rw [hh]
      exact ih

private theorem pow2_lt {t n : ℕ} (ht : t < n) : (2 : ℕ) ^ t < 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hp : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
    rw [pow_succ]
    by_cases h : t < n
    · have hh := ih h
      omega
    · have he : t = n := by omega
      rw [he]
      omega

private theorem chain {A : Type*} [Preorder A] {f : ℕ → A} {B : ℕ}
    (hs : ∀ k, k + 1 < B → f k ≤ f (k + 1)) :
    ∀ b, b < B → ∀ a, a ≤ b → f a ≤ f b := by
  intro b
  induction b with
  | zero =>
    intro hb a ha
    have he : a = 0 := by omega
    subst a
    exact le_rfl
  | succ b ih =>
    intro hb a ha
    by_cases he : a = b + 1
    · subst a
      exact le_rfl
    · exact le_trans (ih (by omega) a (by omega)) (hs b hb)

section Monotonicity

variable {A : Type*} [CommRing A] [LinearOrder A] [IsStrictOrderedRing A]

theorem monotone_iff (n : ℕ) (w : ℕ → A) :
    Monotone (fun k : Fin (2 ^ n) => D n w k.val) ↔
      ∀ t < n, 0 ≤ w t - lowSum w t := by
  constructor
  · intro hm t ht
    have hpow := pow2_lt ht
    have hp : 0 < (2 : ℕ) ^ t := pow_pos (by decide) _
    let k : ℕ := 2 ^ t - 1
    have hk : k + 1 < 2 ^ n := by
      dsimp [k]
      omega
    have hprev : k < 2 ^ n := by omega
    have hD : D n w k ≤ D n w (k + 1) :=
      hm (show (⟨k, hprev⟩ : Fin (2 ^ n)) ≤ ⟨k + 1, hk⟩ from Nat.le_succ k)
    rw [← adjacent (trailing_witness t) n ht w]
    exact sub_nonneg.mpr hD
  · intro hc a b hab
    have hs : ∀ k : ℕ, k + 1 < 2 ^ n → D n w k ≤ D n w (k + 1) := by
      intro k hk
      obtain ⟨t, ht, hr⟩ := exists_trailing n k hk
      apply sub_nonneg.mp
      rw [adjacent hr n ht w]
      exact hc t ht
    exact chain (f := D n w) hs b.val b.isLt a.val hab

end Monotonicity

/-- Check `m` successive weights starting at `j`, with entering prefix sum `s`.
A failing comparison terminates the scan immediately. -/
def scan {A : Type*} [Add A] [LE A] [DecidableLE A] (w : ℕ → A) :
    ℕ → ℕ → A → Bool
  | 0, _, _ => true
  | m + 1, j, s =>
    if s ≤ w j then scan w m (j + 1) (s + w j) else false

theorem scan_prefix_iff {A : Type*} [AddCommMonoid A] [LE A] [DecidableLE A]
    (w : ℕ → A) (m j : ℕ) :
    scan w m j (lowSum w j) = true ↔
      ∀ t, j ≤ t → t < j + m → lowSum w t ≤ w t := by
  induction m generalizing j with
  | zero =>
    constructor
    · intro _ t hlo hhi
      omega
    · intro _
      rfl
  | succ m ih =>
    have step :
        scan w (m + 1) j (lowSum w j) = true ↔
          lowSum w j ≤ w j ∧ scan w m (j + 1) (lowSum w (j + 1)) = true := by
      by_cases h : lowSum w j ≤ w j <;> simp [scan, h, lowSum_succ]
    rw [step, ih (j + 1)]
    constructor
    · rintro ⟨hj, hrest⟩ t hlo hhi
      by_cases he : t = j
      · subst t
        exact hj
      · exact hrest t (by omega) (by omega)
    · intro h
      exact ⟨h j (by omega) (by omega),
        fun t hlo hhi => h t (by omega) (by omega)⟩

/-- Soundness and completeness of the `n`-comparison certificate against
monotonicity on all `2^n` codes. -/
theorem scan_monotone_iff {A : Type*} [CommRing A] [LinearOrder A]
    [IsStrictOrderedRing A] (n : ℕ) (w : ℕ → A) :
    scan w n 0 0 = true ↔ Monotone (fun k : Fin (2 ^ n) => D n w k.val) := by
  rw [monotone_iff]
  simpa [lowSum_zero, sub_nonneg] using scan_prefix_iff w n 0

namespace Validation

/-- Exhaustive Boolean test on `[0,n)`. -/
def allBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => if p n then allBelow p n else false

private theorem allBelow_intro (p : ℕ → Bool) (n : ℕ)
    (h : ∀ i < n, p i = true) : allBelow p n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn := h n (by omega)
    have hp := ih (fun i hi => h i (by omega))
    simp [allBelow, hn, hp]

/-- All widths 0 through 8, all codes at each width; compares the actual
offset output directly to `Δ*k`. -/
def errorsThrough8 (w : ℕ → ℤ) (o Δ : ℤ) : Bool :=
  allBelow (fun n =>
    allBelow (fun k =>
      decide (|D n w k + o - Δ * (k : ℤ)| ≤
        |o| + lowSum (fun i => |w i - Δ * (2 : ℤ) ^ i|) n)) (2 ^ n)) 9

theorem errorsThrough8_true (w : ℕ → ℤ) (o Δ : ℤ) :
    errorsThrough8 w o Δ = true := by
  unfold errorsThrough8
  apply allBelow_intro
  intro n hn
  apply allBelow_intro
  intro k hk
  exact decide_eq_true (bounded_code_error n k w o Δ hk)

/-- Concrete mismatch profile for the 511 width/code pairs. -/
def testWeights (i : ℕ) : ℤ :=
  3 * (2 : ℤ) ^ i + (if i % 2 = 0 then -1 else 2)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem concrete_error_sweep : errorsThrough8 testWeights (-3) 3 = true := by
  decide

/-- All triples in `{-1,0,1,2}^3`, all widths from 0 to 3. Compare the
prefix scan to a separate brute-force test on the actual adjacent outputs. -/
def smallWeightSweep : Bool :=
  let levels : List ℤ := [-1, 0, 1, 2]
  levels.all fun x =>
    levels.all fun y =>
      levels.all fun z =>
        let w : ℕ → ℤ := fun i => if i = 0 then x else if i = 1 then y else z
        allBelow (fun n =>
          scan w n 0 0 ==
            allBelow (fun k => decide (D n w k ≤ D n w (k + 1))) (2 ^ n - 1)) 4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem small_weight_sweep_ok : smallWeightSweep = true := by
  decide

end Validation

#print axioms ideal_value
#print axioms weight_error
#print axioms code_error
#print axioms bounded_code_error
#print axioms adjacent
#print axioms exists_trailing
#print axioms trailing_witness
#print axioms monotone_iff
#print axioms scan_prefix_iff
#print axioms scan_monotone_iff
#print axioms Validation.errorsThrough8_true
#print axioms Validation.concrete_error_sweep
#print axioms Validation.small_weight_sweep_ok

end DAC
end Woomou
