import Mathlib.Tactic

/-!
# Woomou — the positional-weight identity for A177356

Digits are indexed from the least significant digit. All divisions are in ℕ.
The main results are `weighted_eq_S` (word-length cutoff), `H_eq_S`
(canonical cutoff), and `S_strictMono`.
-/

open scoped BigOperators

namespace Woomou.A177356

def digit (b D j : ℕ) : ℕ :=
  (D / b ^ j) % b

def weighted (b D h : ℕ) : ℕ :=
  ∑ j ∈ Finset.range h, j * digit b D j * b ^ j

def H (b D : ℕ) : ℕ :=
  weighted b D (D + 1)

/-- The sum of the floor terms at exponents `0, …, h-1`. -/
def floorSum (b a h : ℕ) : ℕ :=
  ∑ k ∈ Finset.range h, b ^ k * (a / b ^ k)

/-- For `2 ≤ b`, all terms at positive exponents greater than `a` vanish. -/
def S (b a : ℕ) : ℕ :=
  a + ∑ k ∈ Finset.range a, b ^ (k + 1) * (a / b ^ (k + 1))

private theorem weighted_succ (b D h : ℕ) :
    weighted b D (h + 1) =
      weighted b D h + h * digit b D h * b ^ h := by
  simp only [weighted, Finset.sum_range_succ]

private theorem floorSum_succ (b a h : ℕ) :
    floorSum b a (h + 1) =
      floorSum b a h + b ^ h * (a / b ^ h) := by
  simp only [floorSum, Finset.sum_range_succ]

/-- No size hypothesis on `D`: the term involving `D / b^h` is
the exact boundary contribution. -/
theorem balance (b D h : ℕ) :
    weighted b D h + h * b ^ h * (D / b ^ h) =
      b * floorSum b (D / b) h := by
  induction h with
  | zero =>
      simp [weighted, floorSum]
  | succ h ih =>
      have hd :
          digit b D h + b * (D / b ^ (h + 1)) = D / b ^ h := by
        simpa only [digit, Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm]
          using (Nat.mod_add_div (D / b ^ h) b)
      have hq : (D / b) / b ^ h = D / b ^ (h + 1) := by
        simp only [Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm]
      rw [weighted_succ, floorSum_succ, mul_add, ← ih, hq, ← hd]
      simp only [pow_succ]
      ring

theorem index_lt_power {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    k < b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hm := Nat.mul_le_mul_left (b ^ k) hb
      rw [pow_succ]
      omega

/-- Once `a < b^h`, padding the floor sum adds only zeros. -/
private theorem floorSum_pad {b a h : ℕ} (hb : 2 ≤ b)
    (ha : a < b ^ h) (t : ℕ) :
    floorSum b a (h + t) = floorSum b a h := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have hp : 0 < b ^ t := pow_pos (by omega : 0 < b) t
      have hle : b ^ h ≤ b ^ (h + t) := by
        rw [pow_add]
        simpa only [mul_one] using
          (Nat.mul_le_mul_left (b ^ h) (show 1 ≤ b ^ t from hp))
      have hz : a / b ^ (h + t) = 0 :=
        Nat.div_eq_of_lt (lt_of_lt_of_le ha hle)
      rw [Nat.add_succ, floorSum_succ, hz, mul_zero, add_zero, ih]

/-- `S` can be evaluated at any cutoff above the last nonzero floor
term, not just at the cutoff used in its definition. -/
theorem floorSum_eq_S {b a h : ℕ} (hb : 2 ≤ b) (ha : a < b ^ h) :
    floorSum b a h = S b a := by
  have ha' : a < b ^ (a + 1) :=
    lt_trans (Nat.lt_succ_self a) (index_lt_power hb (a + 1))
  calc
    floorSum b a h = floorSum b a (h + (a + 1)) :=
      (floorSum_pad hb ha (a + 1)).symm
    _ = floorSum b a ((a + 1) + h) := by rw [Nat.add_comm h (a + 1)]
    _ = floorSum b a (a + 1) := floorSum_pad hb ha' h
    _ = S b a := by
      unfold floorSum S
      rw [Finset.sum_range_succ'] <;> simp [Nat.add_comm]

/-- Word-length form: leading zero digits are allowed. -/
theorem weighted_eq_S {b D h : ℕ} (hb : 2 ≤ b) (hD : D < b ^ h) :
    weighted b D h = b * S b (D / b) := by
  have hA : D / b < b ^ h :=
    lt_of_le_of_lt (Nat.div_le_self D b) hD
  have hz : D / b ^ h = 0 := Nat.div_eq_of_lt hD
  simpa only [hz, mul_zero, add_zero, floorSum_eq_S hb hA] using
    (balance b D h)

/-- Woomou's identity for every natural `D`, including zero. -/
theorem H_eq_S (b D : ℕ) (hb : 2 ≤ b) :
    H b D = b * S b (D / b) := by
  unfold H
  exact weighted_eq_S hb
    (lt_trans (Nat.lt_succ_self D) (index_lt_power hb (D + 1)))

/-- Strictness comes from the leading `a`, so no carry analysis is needed. -/
theorem S_strictMono (b : ℕ) : StrictMono (S b) := by
  intro a c hac
  unfold S
  apply add_lt_add_of_lt_of_le hac
  calc
    (∑ k ∈ Finset.range a, b ^ (k + 1) * (a / b ^ (k + 1))) ≤
        ∑ k ∈ Finset.range a, b ^ (k + 1) * (c / b ^ (k + 1)) := by
      apply Finset.sum_le_sum
      intro k _
      exact Nat.mul_le_mul_left _ (Nat.div_le_div_right hac.le)
    _ ≤ ∑ k ∈ Finset.range c, b ^ (k + 1) * (c / b ^ (k + 1)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        exact Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hk) hac)
      · intros
        exact Nat.zero_le _

/-- The uniqueness fact needed when searching for a prescribed target. -/
theorem S_injective (b : ℕ) : Function.Injective (S b) :=
  (S_strictMono b).injective

end Woomou.A177356

#print axioms Woomou.A177356.weighted_eq_S
#print axioms Woomou.A177356.H_eq_S
#print axioms Woomou.A177356.S_strictMono
