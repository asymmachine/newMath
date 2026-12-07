import Mathlib.Tactic

namespace MultiplicativeFibre

open Polynomial

variable {S : Type*} [CommRing S]

/-- Evaluate the natural multiple of the multiplicative law at t. -/
def natAct (m : ℕ) (t : S) : S := (1 + t) ^ m - 1

theorem natAct_comp (m d : ℕ) (t : S) :
    natAct m (natAct d t) = natAct (d * m) t := by
  have h : 1 + natAct d t = (1 + t) ^ d := by
    unfold natAct
    ring
  change (1 + natAct d t) ^ m - 1 = (1 + t) ^ (d * m) - 1
  rw [h, pow_mul]

/-- n compositions, starting at t (so iteration zero is the identity). -/
def orbit (p : ℕ) (t : S) : ℕ → S
  | 0 => t
  | n + 1 => natAct p (orbit p t n)

theorem orbit_integral (p : ℕ) (t : S) (n : ℕ) :
    orbit p t n = natAct (p ^ n) t := by
  induction n with
  | zero => simp [orbit, natAct] <;> ring
  | succ n ih => rw [orbit, ih, natAct_comp, pow_succ]

theorem natAct_prime (p : ℕ) [Fact p.Prime] [CharP S p] (t : S) :
    natAct p t = t ^ p := by
  have h : (1 + t) ^ p = (1 : S) ^ p + t ^ p :=
    (frobenius S p).map_add 1 t
  rw [natAct, h, one_pow] <;> ring

theorem orbit_char (p : ℕ) [Fact p.Prime] [CharP S p] (t : S) (n : ℕ) :
    orbit p t n = t ^ (p ^ n) := by
  induction n with
  | zero => simp [orbit]
  | succ n ih => rw [orbit, natAct_prime p, ih, ← pow_mul, pow_succ]

theorem natAct_primePow (p : ℕ) [Fact p.Prime] [CharP S p] (n : ℕ) (t : S) :
    natAct (p ^ n) t = t ^ (p ^ n) :=
  (orbit_integral p t n).symm.trans (orbit_char p t n)

noncomputable section

variable {R : Type*} [CommRing R]

/-- Substitution in the input, fixing the coefficients. -/
private def dilate (q : ℕ) : Polynomial R →ₐ[R] Polynomial R :=
  Polynomial.aeval ((X : Polynomial R) ^ q)

private theorem dilate_mono (q i : ℕ) (a : R) :
    dilate q (monomial i a) = monomial (q * i) a := by
  calc
    dilate q (monomial i a) = dilate q (C a * X ^ i) := by
      rw [C_mul_X_pow_eq_monomial]
    _ = C a * (X ^ q) ^ i := by
      rw [map_mul, map_pow]
      simp [dilate]
    _ = monomial (q * i) a := by
      rw [← pow_mul, C_mul_X_pow_eq_monomial]

private theorem dilate_hit {q : ℕ} (hq : 0 < q) (f : Polynomial R) (j : ℕ) :
    (dilate q f).coeff (q * j) = f.coeff j := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, coeff_add, hf, hg]
  | monomial i a =>
    rw [dilate_mono]
    by_cases h : i = j
    · subst i
      simp [coeff_monomial]
    · have h' : q * i ≠ q * j := fun e =>
        h (Nat.eq_of_mul_eq_mul_left hq e)
      simp [coeff_monomial, h, Ne.symm h, h', Ne.symm h']

private theorem dilate_miss {q k : ℕ} (hk : ¬ q ∣ k) (f : Polynomial R) :
    (dilate q f).coeff k = 0 := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, coeff_add, hf, hg, zero_add]
  | monomial i a =>
    rw [dilate_mono]
    have h : q * i ≠ k := fun e => hk ⟨i, e.symm⟩
    simp [coeff_monomial, h, Ne.symm h]

private theorem act_dilate (p : ℕ) [Fact p.Prime] [CharP R p] (n m : ℕ) :
    natAct (p ^ n * m) (X : Polynomial R) =
      dilate (p ^ n) (natAct m (X : Polynomial R)) := by
  calc
    _ = natAct m (natAct (p ^ n) (X : Polynomial R)) :=
      (natAct_comp m (p ^ n) X).symm
    _ = natAct m ((X : Polynomial R) ^ (p ^ n)) := by
      rw [natAct_primePow p]
    _ = _ := by simp [natAct, dilate]

/-- The retained coefficients, including the constant coefficient. -/
theorem coeff_multiple (p : ℕ) [Fact p.Prime] [CharP R p] (n m j : ℕ) :
    (natAct (p ^ n * m) (X : Polynomial R)).coeff (p ^ n * j) =
      (natAct m (X : Polynomial R)).coeff j := by
  rw [act_dilate p n m]
  exact dilate_hit (pow_pos (Fact.out : p.Prime).pos n) _ _

/-- Every omitted degree has zero coefficient. -/
theorem coeff_off_multiple (p : ℕ) [Fact p.Prime] [CharP R p] (n m k : ℕ)
    (hk : ¬ p ^ n ∣ k) :
    (natAct (p ^ n * m) (X : Polynomial R)).coeff k = 0 := by
  rw [act_dilate p n m]
  exact dilate_miss hk _

/-- Reduction of the actual polynomial over the integers. -/
theorem reduce_natAct (p m : ℕ) :
    (natAct m (X : Polynomial ℤ)).map (Int.castRingHom (ZMod p)) =
      natAct m (X : Polynomial (ZMod p)) := by
  change (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))
      (natAct m (X : Polynomial ℤ)) = _
  simp only [natAct, map_sub, map_pow, map_add, map_one] <;> simp

/-- The residue of each integer coefficient, with no bound on k. -/
theorem reduce_primePow_coeff (p : ℕ) [Fact p.Prime] (n k : ℕ) :
    ((natAct (p ^ n) (X : Polynomial ℤ)).coeff k : ZMod p) =
      if k = p ^ n then 1 else 0 := by
  have h := congrArg (fun f : Polynomial (ZMod p) => f.coeff k)
    ((reduce_natAct p (p ^ n)).trans
      (natAct_primePow p n (X : Polynomial (ZMod p))))
  simpa [Polynomial.coeff_map, Polynomial.coeff_X_pow, eq_comm] using h

end

/-- Direct binomial-coefficient check, degrees 0 through m inclusive. -/
private def residues (p m : ℕ) : List (ZMod p) :=
  (List.range (m + 1)).map fun k =>
    if k = 0 then 0 else (Nat.choose m k : ZMod p)

example : residues 2 4 = [0, 0, 0, 0, 1] := by decide
example : residues 3 9 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by decide
example : residues 3 6 = [0, 0, 0, 2, 0, 0, 1] := by decide

end MultiplicativeFibre
#print axioms MultiplicativeFibre.coeff_multiple
#print axioms MultiplicativeFibre.coeff_off_multiple
#print axioms MultiplicativeFibre.reduce_primePow_coeff
