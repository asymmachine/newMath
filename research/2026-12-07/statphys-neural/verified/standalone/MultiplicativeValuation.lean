import Mathlib.Tactic

noncomputable section

open Polynomial

namespace PR55007

variable {R : Type*} [CommRing R]

def M (R : Type*) [CommRing R] (m : ℕ) : R[X] :=
  (1 + X) ^ m - 1

def Starts (f : R[X]) (d : ℕ) (c : R) : Prop :=
  (∀ k : ℕ, k < d → f.coeff k = 0) ∧ f.coeff d = c ∧ c ≠ 0

-- Ordinary binomial expansion. This part has no characteristic hypothesis.
private theorem grid (q u : ℕ) :
    (1 + (X : R[X]) ^ q) ^ u =
      ∑ j ∈ Finset.range (u + 1),
        C (u.choose j : R) * X ^ (q * j) := by
  calc
    (1 + (X : R[X]) ^ q) ^ u = ((X : R[X]) ^ q + 1) ^ u := by
      rw [add_comm 1]
    _ = _ := by
      rw [add_pow]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [one_pow, mul_one, ← pow_mul, map_natCast] <;> ring

private theorem gridCoeff (q u k : ℕ) :
    ((1 + (X : R[X]) ^ q) ^ u).coeff k =
      ∑ j ∈ Finset.range (u + 1),
        (if q * j = k then (u.choose j : R) else 0) := by
  classical
  rw [grid, finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : q * j = k
  · subst k
    simp [coeff_C_mul, coeff_X_pow]
  · simp [coeff_C_mul, coeff_X_pow, h, Ne.symm h]

private theorem gridHit (q u j : ℕ) (hq : 0 < q) :
    ((1 + (X : R[X]) ^ q) ^ u).coeff (q * j) = (u.choose j : R) := by
  classical
  rw [gridCoeff]
  calc
    _ = (if q * j = q * j then (u.choose j : R) else 0) := by
      apply Finset.sum_eq_single j
      · intro i hi hij
        exact if_neg (fun h => hij (Nat.eq_of_mul_eq_mul_left hq h))
      · intro hj
        have hj' : ¬ j < u + 1 := by
          simpa only [Finset.mem_range] using hj
        have hlt : u < j := by omega
        simp [Nat.choose_eq_zero_of_lt hlt]
    _ = _ := if_pos rfl

private theorem gridMiss (q u k : ℕ) (hk : ¬ q ∣ k) :
    ((1 + (X : R[X]) ^ q) ^ u).coeff k = 0 := by
  rw [gridCoeff]
  apply Finset.sum_eq_zero
  intro j hj
  exact if_neg (fun h => hk ⟨j, h.symm⟩)

theorem M_comp (a b : ℕ) :
    (M R a).comp (M R b) = M R (a * b) := by
  have hb : 1 + M R b = (1 + (X : R[X])) ^ b := by
    unfold M
    ring
  calc
    (M R a).comp (M R b) = (1 + M R b) ^ a - 1 := by
      simp [M, Polynomial.comp, Polynomial.eval₂_pow,
        Polynomial.eval₂_sub, Polynomial.eval₂_add]
    _ = M R (a * b) := by
      change (1 + M R b) ^ a - 1 = (1 + (X : R[X])) ^ (a * b) - 1
      rw [hb, Nat.mul_comm a b, pow_mul]

section InChar

variable (p : ℕ) [hp : Fact p.Prime] [nr : Nontrivial R] [hc : CharP R p]
include hp nr hc

private theorem freshman (z : R[X]) :
    (1 + z) ^ p = 1 + z ^ p := by
  change frobenius (R[X]) p (1 + z) = 1 + frobenius (R[X]) p z
  rw [map_add, map_one]

private theorem frobX (n : ℕ) :
    (1 + (X : R[X])) ^ (p ^ n) = 1 + X ^ (p ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      (1 + (X : R[X])) ^ (p ^ (n + 1)) =
          ((1 + (X : R[X])) ^ (p ^ n)) ^ p := by
            rw [pow_succ p n, pow_mul]
      _ = (1 + (X : R[X]) ^ (p ^ n)) ^ p := by rw [ih]
      _ = 1 + ((X : R[X]) ^ (p ^ n)) ^ p := freshman p _
      _ = 1 + (X : R[X]) ^ (p ^ (n + 1)) := by
            rw [pow_succ p n, pow_mul]

theorem shape (n u : ℕ) :
    M R (p ^ n * u) = (1 + (X : R[X]) ^ (p ^ n)) ^ u - 1 := by
  rw [M, pow_mul, frobX (R := R) p n]

-- All positive grid indices, including j > u (where choose is zero).
theorem coeff_hit (n u j : ℕ) (hj : 0 < j) :
    (M R (p ^ n * u)).coeff (p ^ n * j) = (u.choose j : R) := by
  have hq : 0 < p ^ n := pow_pos hp.out.pos _
  have hk : 0 < p ^ n * j := Nat.mul_pos hq hj
  rw [shape (R := R) p n u, coeff_sub, gridHit (R := R) _ u j hq]
  simp [coeff_one, hk.ne', Ne.symm hk.ne']

theorem coeff_miss (n u k : ℕ) (hk : ¬ p ^ n ∣ k) :
    (M R (p ^ n * u)).coeff k = 0 := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hk (dvd_zero _)
  rw [shape (R := R) p n u, coeff_sub, gridMiss (R := R) _ u k hk]
  simp [coeff_one, hk0, Ne.symm hk0]

theorem starts_factor (n u : ℕ) (hu : ¬ p ∣ u) :
    Starts (M R (p ^ n * u)) (p ^ n) (u : R) := by
  have hq : 0 < p ^ n := pow_pos hp.out.pos _
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    by_cases h : k = 0
    · subst k
      have hz : ((1 + (X : R[X]) ^ (p ^ n)) ^ u).coeff 0 = 1 := by
        simpa using gridHit (R := R) (p ^ n) u 0 hq
      rw [shape (R := R) p n u, coeff_sub, hz] <;> simp
    · apply coeff_miss (R := R) p n u k
      intro hd
      exact (not_le_of_gt hk) (Nat.le_of_dvd (Nat.pos_of_ne_zero h) hd)
  · simpa using coeff_hit (R := R) p n u 1 (by decide)
  · intro hz
    exact hu ((CharP.cast_eq_zero_iff R p u).mp hz)

-- Exact divisibility version: no convention for a valuation at zero.
theorem starts_of_exact_dvd (m n : ℕ)
    (hd : p ^ n ∣ m) (hn : ¬ p ^ (n + 1) ∣ m) :
    ∃ u : ℕ, m = p ^ n * u ∧ (¬ p ∣ u) ∧
      Starts (M R m) (p ^ n) (u : R) := by
  obtain ⟨u, rfl⟩ := hd
  have hu : ¬ p ∣ u := by
    rintro ⟨v, rfl⟩
    apply hn
    refine ⟨v, ?_⟩
    rw [pow_succ p n, Nat.mul_assoc]
  exact ⟨u, rfl, hu, starts_factor (R := R) p n u hu⟩

theorem starts_comp (n s u v : ℕ) (hu : ¬ p ∣ u) (hv : ¬ p ∣ v) :
    Starts ((M R (p ^ n * u)).comp (M R (p ^ s * v)))
      (p ^ n * p ^ s) ((u : R) * (v : R)) := by
  have huv : ¬ p ∣ u * v := fun h =>
    (hp.out.dvd_mul.mp h).elim hu hv
  have he : (p ^ n * u) * (p ^ s * v) = p ^ (n + s) * (u * v) := by
    rw [pow_add]
    ac_rfl
  rw [M_comp, he]
  simpa only [pow_add, Nat.cast_mul] using
    starts_factor (R := R) p (n + s) (u * v) huv

end InChar

-- F₂: M₁₂ = X⁴ + X⁸ + X¹². Test both the order and a later coefficient.
example : Starts (M (ZMod 2) 12) 4 1 := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  have he : ((3 : ℕ) : ZMod 2) = 1 := by decide
  rw [← he]
  exact starts_factor (R := ZMod 2) 2 2 3 (by decide)

example : (M (ZMod 2) 12).coeff 8 = 1 := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  calc
    (M (ZMod 2) 12).coeff 8 = (Nat.choose 3 2 : ZMod 2) :=
      coeff_hit (R := ZMod 2) 2 2 3 2 (by decide)
    _ = 1 := by decide

-- F₃: M₁₈ = 2 X⁹ + X¹⁸; the initial coefficient need not be 1.
example : Starts (M (ZMod 3) 18) 9 2 := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact starts_factor (R := ZMod 3) 3 2 2 (by decide)

end PR55007

#print axioms PR55007.starts_factor
#print axioms PR55007.starts_comp
