The singleton factorization is `hp.primeFactors`, and the signed divisibility test is `(ZMod.intCast_zmod_eq_zero_iff_dvd z p).symm`. The latter does not require primality or `z ≠ 0`.

The reindexing need not be a hypothesis: reduction is injective on `Icc 1 p` because its remainder is `i` for `i < p` and `0` for `i = p`. The image of the box then has cardinality `p * p`, so it is the entire residue-pair space.

Here is the extension source, to place after the supplied definitions and checked lemmas with `Mathlib` imported. The final theorem is `A366450_prime`; `a450_prime_weight` is the narrower pointwise result. I do not have a Lean runner or external API tool here, so I am not reporting a compilation check of the extension.

```lean
namespace OMA.S_oeis_a366417

open scoped BigOperators

def a450Box (n : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Icc 1 n ×ˢ Finset.Icc 1 n

def a450Red (p : ℕ) (u : ℕ × ℕ) : ZMod p × ZMod p :=
  ((u.1 : ZMod p), (u.2 : ZMod p))

abbrev a450On (p : ℕ) (v : ZMod p × ZMod p) : Prop :=
  v.1 ^ 3 - v.1 ^ 2 - v.2 ^ 2 - v.2 = 0

noncomputable def a450AffineCount (p : ℕ) [NeZero p] : ℕ :=
  (Finset.univ.filter (a450On p)).card

/-- The polynomial is evaluated in ℤ on the left and in ZMod p on the right. -/
theorem a450_dvd_f_iff (p : ℕ) (u : ℕ × ℕ) :
    (p : ℤ) ∣ f u.1 u.2 ↔ a450On p (a450Red p u) := by
  simpa only [f, a450On, a450Red, Int.cast_sub, Int.cast_pow, Int.cast_natCast]
    using (ZMod.intCast_zmod_eq_zero_iff_dvd (f u.1 u.2) p).symm

/-- The original signed gcd weight, specialized to a prime modulus. -/
theorem a450_prime_weight {p : ℕ} (hp : p.Prime) (u : ℕ × ℕ) :
    A023900 (Int.gcd (f u.1 u.2) (p : ℤ)) =
      if a450On p (a450Red p u) then (1 : ℤ) - p else 1 := by
  rw [A023900, gcdWeight_eq_prod_ite _ p hp.pos, hp.primeFactors,
    Finset.prod_singleton]
  simp only [a450_dvd_f_iff p u]

/- Reindexing. The endpoint p, not an extra representative 0, is in the box. -/

private theorem a450_cast_inj_Icc {p i j : ℕ}
    (hi : i ∈ Finset.Icc 1 p) (hj : j ∈ Finset.Icc 1 p)
    (hij : (i : ZMod p) = (j : ZMod p)) : i = j := by
  have hi' := Finset.mem_Icc.mp hi
  have hj' := Finset.mem_Icc.mp hj
  have hm := (ZMod.natCast_eq_natCast_iff' i j p).mp hij
  have hrem (k : ℕ) (hk : k ≤ p) :
      k % p = if k = p then 0 else k := by
    by_cases h : k = p
    · simp [h]
    · simp [h, Nat.mod_eq_of_lt (show k < p by omega)]
  rw [hrem i hi'.2, hrem j hj'.2] at hm
  split_ifs at hm <;> omega

private theorem a450_red_injOn (p : ℕ) :
    Set.InjOn (a450Red p) (↑(a450Box p) : Set (ℕ × ℕ)) := by
  intro u hu v hv h
  have hu' := Finset.mem_product.mp
    (show u ∈ Finset.Icc 1 p ×ˢ Finset.Icc 1 p from hu)
  have hv' := Finset.mem_product.mp
    (show v ∈ Finset.Icc 1 p ×ˢ Finset.Icc 1 p from hv)
  apply Prod.ext
  · exact a450_cast_inj_Icc hu'.1 hv'.1 (congrArg Prod.fst h)
  · exact a450_cast_inj_Icc hu'.2 hv'.2 (congrArg Prod.snd h)

/-- Reduction from the original box preserves the sum of any residue weight. -/
theorem a450_box_sum (p : ℕ) [NeZero p] (w : ZMod p × ZMod p → ℤ) :
    (∑ u ∈ a450Box p, w (a450Red p u)) = ∑ v, w v := by
  classical
  have hc : ((a450Box p).image (a450Red p)).card = (a450Box p).card :=
    Finset.card_image_of_injOn (a450_red_injOn p)
  have hfull : (a450Box p).image (a450Red p) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [hc]
    simp [a450Box, Finset.card_product, Nat.card_Icc, Fintype.card_prod,
      ZMod.card]
  calc
    _ = ∑ v ∈ (a450Box p).image (a450Red p), w v := by
      symm
      apply Finset.sum_image
      intro a ha b hb hab
      exact a450_red_injOn p ha hb hab
    _ = _ := by rw [hfull]

/- Regroup T by box point. This step uses positivity of n but not primality. -/

private theorem a450_group {α : Type*} (s : Finset α) (K : Finset ℕ)
    (g : α → ℕ) (w : ℕ → ℚ) (hg : ∀ u ∈ s, g u ∈ K) :
    (∑ k ∈ K, ((s.filter (fun u => g u = k)).card : ℚ) * w k) =
      ∑ u ∈ s, w (g u) := by
  classical
  calc
    _ = ∑ k ∈ K, ∑ u ∈ s, if g u = k then w k else 0 := by
      refine Finset.sum_congr rfl ?_
      intro k _
      simp [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ u ∈ s, ∑ k ∈ K, if g u = k then w k else 0 := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl ?_
      intro u hu
      simp [hg u hu]

private theorem a450_gcd_mem (z : ℤ) (n : ℕ) (hn : 0 < n) :
    Int.gcd z (n : ℤ) ∈ Finset.Icc 1 n := by
  have hd : Int.gcd z (n : ℤ) ∣ n := by
    rw [Int.gcd_def]
    exact Nat.gcd_dvd_right z.natAbs n
  have hz : Int.gcd z (n : ℤ) ≠ 0 := by
    intro h
    rw [h] at hd
    exact hn.ne' (by simpa using hd)
  exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_of_dvd hn hd⟩

theorem A366450_eq_box_div (n : ℕ) (hn : 0 < n) :
    A366450 n =
      (∑ u ∈ a450Box n, (A023900 (Int.gcd (f u.1 u.2) (n : ℤ)) : ℚ)) / n := by
  exact congrArg (fun t : ℚ => t / n)
    (a450_group (a450Box n) (Finset.Icc 1 n)
      (fun u => Int.gcd (f u.1 u.2) (n : ℤ))
      (fun k => (A023900 k : ℚ))
      (fun u _ => a450_gcd_mem (f u.1 u.2) n hn))

/-- Integer numerator identity before division or casting to ℚ. -/
theorem a450_prime_box {p : ℕ} [NeZero p] (hp : p.Prime) :
    (∑ u ∈ a450Box p, A023900 (Int.gcd (f u.1 u.2) (p : ℤ))) =
      (p : ℤ) * ((p : ℤ) - (a450AffineCount p : ℤ)) := by
  let w : ZMod p × ZMod p → ℤ :=
    fun v => if a450On p v then (1 : ℤ) - p else 1
  calc
    _ = ∑ u ∈ a450Box p, w (a450Red p u) :=
      Finset.sum_congr rfl (fun u _ => a450_prime_weight hp u)
    _ = ∑ v, w v := a450_box_sum p w
    _ = _ :=
      LeanMathContribution.local_weight_factor (a450On p) p
        (by simp [Fintype.card_prod, ZMod.card])

theorem A366450_prime {p : ℕ} (hp : p.Prime) :
    A366450 p = (p : ℚ) - (@a450AffineCount p ⟨hp.ne_zero⟩ : ℚ) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hq :
      (∑ u ∈ a450Box p, (A023900 (Int.gcd (f u.1 u.2) (p : ℤ)) : ℚ)) =
        (p : ℚ) * ((p : ℚ) - (a450AffineCount p : ℚ)) := by
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
      using congrArg (fun t : ℤ => (t : ℚ)) (a450_prime_box hp)
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [A366450_eq_box_div p hp.pos, hq]
  field_simp [hpq] <;> ring

end OMA.S_oeis_a366417
```