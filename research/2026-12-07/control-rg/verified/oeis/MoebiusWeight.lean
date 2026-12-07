import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic

namespace OMA.S_oeis_a366417
noncomputable def A023900 (k : ℕ) : ℤ := ∏ p ∈ k.primeFactors, (1 - (p : ℤ))

open Nat Finset ArithmeticFunction UniqueFactorizationMonoid
open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta

private def weightAF : ArithmeticFunction ℤ :=
  ⟨fun n => (n : ℤ), by simp⟩

private theorem weightAF_mult : weightAF.IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  exact ⟨by simp [weightAF], fun {n m} _ _ _ => by simp [weightAF]⟩

theorem A023900_eq_sum_of_squarefree {g : ℕ} (hg : Squarefree g) :
    A023900 g = ∑ d ∈ g.divisors, μ d * (d : ℤ) := by
  simpa [A023900, weightAF] using
    (IsMultiplicative.prodPrimeFactors_one_sub_of_squarefree
      weightAF weightAF_mult hg)

private noncomputable def divSumAF : ArithmeticFunction ℤ :=
  (ζ : ArithmeticFunction ℤ) * (pmul μ weightAF)

private theorem divSumAF_apply (n : ℕ) :
    divSumAF n = ∑ d ∈ n.divisors, μ d * (d : ℤ) := by
  simp_rw [divSumAF, coe_zeta_mul_apply, ArithmeticFunction.pmul_apply, weightAF, coe_mk]

private theorem divSumAF_mult : divSumAF.IsMultiplicative :=
  isMultiplicative_zeta.natCast.mul (isMultiplicative_moebius.pmul weightAF_mult)

private theorem divSumAF_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    divSumAF (p ^ (k + 1)) = 1 - (p : ℤ) := by
  have hz (i : ℕ) : μ (p ^ (i + 1 + 1)) = 0 := by
    rw [moebius_apply_prime_pow hp (by omega), if_neg (by omega)]
  rw [divSumAF_apply, sum_divisors_prime_pow hp, sum_range_succ', sum_range_succ']
  simp [hz, moebius_apply_prime hp]
  all_goals ring

private theorem factors_prime_succ_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p ^ (k + 1)).primeFactors = {p} := by
  ext q
  rw [Nat.mem_primeFactors, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, hd, _⟩
    have hd' : q ∣ p := hq.dvd_of_dvd_pow hd
    exact (Nat.prime_dvd_prime_iff_eq hq hp).mp hd'
  · rintro rfl
    exact ⟨hp, by simp [pow_succ], pow_ne_zero _ hp.ne_zero⟩

private theorem A023900_mul_coprime {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : a.Coprime b) :
    A023900 (a * b) = A023900 a * A023900 b := by
  have hu : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors := by
    ext p
    by_cases hp : p.Prime
    · simp [Nat.mem_primeFactors, hp, hp.dvd_mul, ha, hb, mul_ne_zero ha hb]
    · simp [Nat.mem_primeFactors, hp]
  have hj : Disjoint a.primeFactors b.primeFactors := by
    apply Finset.disjoint_left.mpr
    intro p hpa hpb
    obtain ⟨hp, h₁, _⟩ := Nat.mem_primeFactors.mp hpa
    have h₂ := (Nat.mem_primeFactors.mp hpb).2.1
    have hd := Nat.dvd_gcd h₁ h₂
    change Nat.gcd a b = 1 at hc
    rw [hc] at hd
    exact hp.ne_one (by simpa using hd)
  simp only [A023900, hu, Finset.prod_union hj]

private theorem A023900_eq_divSumAF (n : ℕ) :
    n ≠ 0 → A023900 n = divSumAF n := by
  induction n using recOnPosPrimePosCoprime with
  | zero => simp
  | one =>
    intro _
    simp [A023900, divSumAF_apply]
  | prime_pow p k hp hk =>
    intro _
    cases k with
    | zero => omega
    | succ k =>
      rw [A023900, factors_prime_succ_pow hp k, Finset.prod_singleton,
        divSumAF_prime_pow hp k]
  | coprime a b _ _ hab iha ihb =>
    intro h
    have ha : a ≠ 0 := fun e => h (by simp [e])
    have hb : b ≠ 0 := fun e => h (by simp [e])
    rw [A023900_mul_coprime ha hb hab, divSumAF_mult.map_mul_of_coprime hab,
      iha ha, ihb hb]

theorem A023900_eq_sum {g : ℕ} (hg : 0 < g) :
    A023900 g = ∑ d ∈ g.divisors, μ d * (d : ℤ) :=
  (A023900_eq_divSumAF g hg.ne').trans (divSumAF_apply g)

end OMA.S_oeis_a366417
