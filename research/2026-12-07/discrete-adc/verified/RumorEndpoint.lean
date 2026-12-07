import Mathlib.Tactic

open scoped BigOperators

/-!
# Woomou — finite-block endpoint identities for A177356
-/

namespace Woomou.A177356

/-- Modulus entered in the step from time `k` to time `k+1`. -/
def stepMod (n k : ℕ) : ℤ :=
  ((n + k + 1 : ℕ) : ℤ)

/-- The running-modulus recurrence. The initial seed may be any integer.
Since `stepMod n k` is positive, `%` gives the least nonnegative residue. -/
def state (b n : ℕ) (x : ℤ) : ℕ → ℤ
  | 0 => x
  | k + 1 => ((b : ℤ) * state b n x k) % stepMod n k

/-- Quotient in the step from time `k` to time `k+1`. -/
def quotDigit (b n : ℕ) (x : ℤ) (k : ℕ) : ℤ :=
  ((b : ℤ) * state b n x k) / stepMod n k

theorem step_sub (b n : ℕ) (x : ℤ) (k : ℕ) :
    state b n x (k + 1) =
      (b : ℤ) * state b n x k - stepMod n k * quotDigit b n x k := by
  change ((b : ℤ) * state b n x k) % stepMod n k =
    (b : ℤ) * state b n x k -
      stepMod n k * (((b : ℤ) * state b n x k) / stepMod n k)
  have h := Int.emod_add_mul_ediv ((b : ℤ) * state b n x k) (stepMod n k)
  linear_combination h

private def weightSum (B : ℤ) (f : ℕ → ℤ) (t : ℕ) : ℤ :=
  ∑ j ∈ Finset.range t, B ^ (t - (j + 1)) * f j

/-- Appending a step multiplies every old weight by `B` and gives
the new term weight one. -/
private theorem weightSum_succ (B : ℤ) (f : ℕ → ℤ) (t : ℕ) :
    weightSum B f (t + 1) = B * weightSum B f t + f t := by
  unfold weightSum
  rw [Finset.sum_range_succ, Finset.mul_sum]
  simp only [Nat.sub_self, pow_zero, one_mul]
  apply congrArg (fun a : ℤ => a + f t)
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < t := Finset.mem_range.mp hj
  have he : t + 1 - (j + 1) = (t - (j + 1)) + 1 := by omega
  rw [he, pow_succ]
  ring

/-- Exact endpoint, with quotient digits listed in chronological order.
The mathematical step number `i` is `j+1` in this sum. -/
theorem endpoint_forward (b n : ℕ) (x : ℤ) (s t : ℕ) :
    state b n x (s + t) =
      (b : ℤ) ^ t * state b n x s -
        (∑ j ∈ Finset.range t,
          (b : ℤ) ^ (t - (j + 1)) *
            (stepMod n (s + j) * quotDigit b n x (s + j))) := by
  let f : ℕ → ℤ :=
    fun j => stepMod n (s + j) * quotDigit b n x (s + j)
  change state b n x (s + t) =
    (b : ℤ) ^ t * state b n x s - weightSum (b : ℤ) f t
  induction t with
  | zero =>
      simp [weightSum]
  | succ t ih =>
      calc
        state b n x (s + (t + 1)) =
            (b : ℤ) * state b n x (s + t) - f t :=
          step_sub b n x (s + t)
        _ = (b : ℤ) ^ (t + 1) * state b n x s -
              weightSum (b : ℤ) f (t + 1) := by
          rw [ih, weightSum_succ, pow_succ]
          ring

/-- The same loss in reverse order. For endpoint modulus `M = n+s+t`,
the summand at `u` is `b^u * (M-u) * d_(t-u)`. In particular `u=0`
uses the quotient of the last step, not the first. -/
def reverseSum (b n : ℕ) (x : ℤ) (s t : ℕ) : ℤ :=
  ∑ u ∈ Finset.range t,
    (b : ℤ) ^ u *
      ((((n + s + t : ℕ) : ℤ) - (u : ℤ)) *
        quotDigit b n x (s + (t - (u + 1))))

theorem endpoint_reverse (b n : ℕ) (x : ℤ) (s t : ℕ) :
    state b n x (s + t) =
      (b : ℤ) ^ t * state b n x s - reverseSum b n x s t := by
  rw [endpoint_forward b n x s t]
  apply congrArg (fun a : ℤ => (b : ℤ) ^ t * state b n x s - a)
  unfold reverseSum
  refine Finset.sum_bij (fun j _ => t - (j + 1)) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' : j < t := Finset.mem_range.mp hj
    apply Finset.mem_range.mpr
    omega
  · intro j hj k hk he
    have hj' : j < t := Finset.mem_range.mp hj
    have hk' : k < t := Finset.mem_range.mp hk
    omega
  · intro u hu
    have hu' : u < t := Finset.mem_range.mp hu
    refine ⟨t - (u + 1), ?_, ?_⟩
    · apply Finset.mem_range.mpr
      omega
    · omega
  · intro j hj
    have hj' : j < t := Finset.mem_range.mp hj
    have hflip : t - ((t - (j + 1)) + 1) = j := by omega
    have hmod : stepMod n (s + j) =
        ((n + s + t : ℕ) : ℤ) - ((t - (j + 1) : ℕ) : ℤ) := by
      unfold stepMod
      omega
    simp only [hflip, hmod]

private theorem dropMultiple (q a v : ℤ) :
    Int.ModEq q (q * a - v) (-v) := by
  apply Int.modEq_iff_dvd.mpr
  exact ⟨-a, by ring⟩

theorem endpoint_forward_modEq (b n : ℕ) (x : ℤ) (s t : ℕ) :
    Int.ModEq ((b : ℤ) ^ t) (state b n x (s + t))
      (-(∑ j ∈ Finset.range t,
        (b : ℤ) ^ (t - (j + 1)) *
          (stepMod n (s + j) * quotDigit b n x (s + j)))) := by
  rw [endpoint_forward b n x s t]
  exact dropMultiple _ _ _

theorem endpoint_reverse_modEq (b n : ℕ) (x : ℤ) (s t : ℕ) :
    Int.ModEq ((b : ℤ) ^ t) (state b n x (s + t))
      (-(reverseSum b n x s t)) := by
  rw [endpoint_reverse b n x s t]
  exact dropMultiple _ _ _

end Woomou.A177356

#print axioms Woomou.A177356.endpoint_reverse_modEq
