import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Int.GCD
import Mathlib.Tactic

open scoped BigOperators

namespace OMA.S_oeis_a366417

noncomputable def A023900 (k : ℕ) : ℤ :=
  ∏ p ∈ k.primeFactors, (1 - (p : ℤ))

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

theorem natCast_dvd_iff_dvd_natAbs (p : ℕ) (z : ℤ) :
    (p : ℤ) ∣ z ↔ p ∣ z.natAbs := by
  cases z with
  | ofNat m =>
      change (p : ℤ) ∣ (m : ℤ) ↔ p ∣ m
      rw [Int.natCast_dvd_natCast]
  | negSucc m =>
      change (p : ℤ) ∣ -(m.succ : ℤ) ↔ p ∣ m.succ
      rw [dvd_neg, Int.natCast_dvd_natCast]

theorem primeFactors_intGcd_eq_filter (z : ℤ) (n : ℕ) (hn : 0 < n) :
    (Int.gcd z (n : ℤ)).primeFactors =
      n.primeFactors.filter (fun (p : ℕ) => (p : ℤ) ∣ z) := by
  rw [Int.gcd_def]
  change (Nat.gcd z.natAbs n).primeFactors = _
  rw [primeFactors_natGcd_eq_filter z.natAbs n hn]
  ext p
  simp only [Finset.mem_filter, natCast_dvd_iff_dvd_natAbs]

theorem gcdWeight_eq_prod_ite (z : ℤ) (n : ℕ) (hn : 0 < n) :
    (∏ p ∈ (Int.gcd z (n : ℤ)).primeFactors, (1 - (p : ℤ))) =
      ∏ p ∈ n.primeFactors, (if (p : ℤ) ∣ z then 1 - (p : ℤ) else 1) := by
  rw [primeFactors_intGcd_eq_filter z n hn, Finset.prod_filter]

-- New lemmas

/-- Split the signed gcd weight over positive coprime moduli. -/
theorem A023900_intGcd_mul (z : ℤ) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (h : m.Coprime n) :
    A023900 (Int.gcd z ((m * n : ℕ) : ℤ)) =
      A023900 (Int.gcd z (m : ℤ)) * A023900 (Int.gcd z (n : ℤ)) := by
  unfold A023900
  rw [gcdWeight_eq_prod_ite z (m * n) (Nat.mul_pos hm hn),
      gcdWeight_eq_prod_ite z m hm, gcdWeight_eq_prod_ite z n hn,
      h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]

/-- Changing the signed input by a multiple of the modulus preserves the weight. -/
theorem A023900_intGcd_congr {k : ℕ} (hk : 0 < k) {u v : ℤ}
    (huv : (k : ℤ) ∣ u - v) :
    A023900 (Int.gcd u (k : ℤ)) = A023900 (Int.gcd v (k : ℤ)) := by
  unfold A023900
  rw [gcdWeight_eq_prod_ite u k hk, gcdWeight_eq_prod_ite v k hk]
  apply Finset.prod_congr rfl
  intro p hp
  have hpk : (p : ℤ) ∣ (k : ℤ) := by
    rw [Int.natCast_dvd_natCast]
    exact Nat.dvd_of_mem_primeFactors hp
  have hd : (p : ℤ) ∣ u - v := hpk.trans huv
  have he : (p : ℤ) ∣ u ↔ (p : ℤ) ∣ v := by
    constructor
    · intro hu
      simpa only [show u - (u - v) = v by ring] using (dvd_sub hu hd)
    · intro hv
      simpa only [sub_add_cancel] using (dvd_add hd hv)
  simp only [he]

end OMA.S_oeis_a366417
