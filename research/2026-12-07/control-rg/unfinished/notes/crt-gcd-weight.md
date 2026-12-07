The key is to **filter `n.primeFactors` by divisibility**, rather than intersect with `z.natAbs.primeFactors`. This handles `z = 0`: every prime dividing `n` survives the filter, even though `Nat.primeFactors 0 = ∅`.

```lean
import Mathlib

open scoped BigOperators

namespace OMA.S_oeis_a366417

/-- No nonzero assumption on `a`: when `a = 0`, the filter keeps every prime. -/
theorem primeFactors_natGcd_eq_filter (a n : ℕ) (hn : 0 < n) :
    (Nat.gcd a n).primeFactors = n.primeFactors.filter (fun p => p ∣ a) := by
  have hg : Nat.gcd a n ≠ 0 := by
    intro h
    have hd := Nat.gcd_dvd_right a n
    rw [h] at hd
    exact hn.ne' (by simpa using hd)
  ext p
  rw [Finset.mem_filter, Nat.mem_primeFactors_of_ne_zero hg,
    Nat.mem_primeFactors_of_ne_zero hn.ne', Nat.dvd_gcd_iff]
  tauto

/-- The signed divisibility test, reduced to divisibility of natural numbers. -/
theorem natCast_dvd_iff_dvd_natAbs (p : ℕ) (z : ℤ) :
    (p : ℤ) ∣ z ↔ p ∣ z.natAbs := by
  cases z with
  | ofNat m =>
      change (p : ℤ) ∣ (m : ℤ) ↔ p ∣ m
      rw [Int.natCast_dvd_natCast]
  | negSucc m =>
      change (p : ℤ) ∣ -(m.succ : ℤ) ↔ p ∣ m.succ
      rw [dvd_neg, Int.natCast_dvd_natCast]

/-- The support of the gcd weight, expressed using signed divisibility. -/
theorem primeFactors_intGcd_eq_filter (z : ℤ) (n : ℕ) (hn : 0 < n) :
    (Int.gcd z (n : ℤ)).primeFactors =
      n.primeFactors.filter (fun p => (p : ℤ) ∣ z) := by
  rw [Int.gcd_def]
  change (Nat.gcd z.natAbs n).primeFactors = _
  rw [primeFactors_natGcd_eq_filter z.natAbs n hn]
  ext p
  simp only [Finset.mem_filter, natCast_dvd_iff_dvd_natAbs]

/-- The original integer-valued gcd weight as a product over the primes of `n`. -/
theorem gcdWeight_eq_prod_ite (z : ℤ) (n : ℕ) (hn : 0 < n) :
    (∏ p ∈ (Int.gcd z (n : ℤ)).primeFactors, (1 - (p : ℤ))) =
      ∏ p ∈ n.primeFactors, (if (p : ℤ) ∣ z then 1 - (p : ℤ) else 1) := by
  rw [primeFactors_intGcd_eq_filter z n hn, Finset.prod_filter]

end OMA.S_oeis_a366417
```

In the original namespace, for a goal with left side `A023900 (Int.gcd (f x y) n)`, the specialization is `simpa only [A023900] using gcdWeight_eq_prod_ite (f x y) n hn`. No squarefreeness assumption is needed.

I have not executed Lean here; the standalone file can be checked with `lake env lean GcdWeight.lean`.