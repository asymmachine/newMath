The prime-power law is
\[
\boxed{A366450(p^{t+1})=p^t A366450(p)=p^t(p-N_p)}\qquad(t\ge 0).
\]
The key is to count **lifts of the weight**, not solutions of \(f=0\bmod p^{t+1}\). These are different counting problems.

**Derivation from the supplied source.** Set \(k=p^t\) and \(M=kp\). By `gcdWeight_eq_prod_ite`, the weight at modulus \(M\) tests just one condition, \(p\mid f(x,y)\), since \(M\) has prime-factor set \(\{p\}\). By `liftPolynomial_congr` and `A023900_intGcd_congr`, this gives precisely `residueWeight p` evaluated on the reduced pair. This remains true when \(f(x,y)=0\) as an integer.

For each representative \(0\le a<p\), the representatives in \([0,M)\) reducing to \(a\) are exactly \(jp+a\), \(0\le j<k\), by quotient and remainder. Thus every **pair** has \(k^2\) lifts, and exactly \(k^2N_p\) pairs receive weight \(1-p\). The unnormalized sum is
\[
M^2-pk^2N_p=k^2p(p-N_p).
\]
`A366450_eq_residue_sum` divides this by \(M=kp\), leaving \(k(p-N_p)\). No smoothness hypothesis, Hensel argument, or exception for a bad prime is needed.

**Lean candidate.** The following is intended to follow the supplied declarations, with the mathlib big-operator lemmas in scope (`import Mathlib` at the file header suffices for the imports). It gives a general pair-preimage cardinality theorem, then specializes the weight sum all the way to `A366450`. I had no Lean runner or external API tools in this session; this is a no-`sorry` candidate, not a claim of a new successful build.

```lean
open scoped BigOperators

namespace LeanMathContribution

/-- Use [0,m) as representatives. In contrast to an arbitrary cardinality
equivalence, the inverse here is the actual natural-number cast. -/
private theorem zsum_range_rep {R : Type*} [AddCommMonoid R]
    (m : ℕ) [NeZero m] (g : ZMod m → R) :
    (∑ z : ZMod m, g z) = ∑ i ∈ Finset.range m, g (i : ZMod m) := by
  refine Finset.sum_bij' (fun z _ => z.val) (fun i _ => (i : ZMod m))
    (fun z _ => Finset.mem_range.mpr (ZMod.val_lt z))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro z _
    exact ZMod.natCast_zmod_val z
  · intro i hi
    exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)
  · intro z _
    rw [ZMod.natCast_zmod_val]

/-- Split [0,k*m) into consecutive blocks of length m. Only the small
modulus needs to be positive; the empty-block base case is literal. -/
private theorem sum_range_residue_blocks {R : Type*} [Semiring R]
    (m : ℕ) [NeZero m] (g : ZMod m → R) (k : ℕ) :
    (∑ i ∈ Finset.range (k * m), g (i : ZMod m)) =
      (k : R) * ∑ a : ZMod m, g a := by
  have hm0 : (m : ZMod m) = 0 :=
    (ZMod.natCast_eq_zero_iff m m).2 (dvd_refl m)
  induction k with
  | zero => simp
  | succ k ih =>
    have hb (j : ℕ) : ((k * m + j : ℕ) : ZMod m) = (j : ZMod m) := by
      rw [Nat.cast_add, Nat.cast_mul, hm0, mul_zero, zero_add]
    calc
      _ = (∑ i ∈ Finset.range (k * m), g (i : ZMod m)) +
            ∑ j ∈ Finset.range m, g ((k * m + j : ℕ) : ZMod m) := by
            rw [Nat.succ_mul, Finset.sum_range_add]
      _ = _ := by
            simp only [hb, ih, ← zsum_range_rep m g, Nat.cast_succ,
              add_mul, one_mul]

/-- Uniform pushforward along the specific map `ZMod.cast`.
No coprimality of k and m is assumed. -/
theorem sum_cast_multiple {R : Type*} [Semiring R]
    (m k : ℕ) [NeZero m] [NeZero (k * m)] (g : ZMod m → R) :
    (∑ z : ZMod (k * m), g (ZMod.cast z)) =
      (k : R) * ∑ a : ZMod m, g a := by
  have hd : m ∣ k * m := ⟨k, by ac_rfl⟩
  calc
    _ = ∑ i ∈ Finset.range (k * m), g (ZMod.cast (i : ZMod (k * m))) :=
      zsum_range_rep (k * m) (fun z => g (ZMod.cast z))
    _ = _ := by
      simpa only [ZMod.cast_natCast hd] using
        (sum_range_residue_blocks m g k)

/-- Keep n as a separate parameter so callers can use `pow_succ` without
rewriting inside a sum with a modulus-dependent Fintype instance. -/
theorem sum_cast_pair_multiple {R : Type*} [Semiring R]
    (m k n : ℕ) [NeZero m] [NeZero n] (hn : n = k * m)
    (w : CRTResiduePair m → R) :
    (∑ z : CRTResiduePair n, w (ZMod.cast z.1, ZMod.cast z.2)) =
      (k : R)^2 * ∑ a : CRTResiduePair m, w a := by
  subst n
  calc
    _ = ∑ x : ZMod (k * m), ∑ y : ZMod (k * m),
          w (ZMod.cast x, ZMod.cast y) := Fintype.sum_prod_type _
    _ = ∑ x : ZMod (k * m), (k : R) *
          ∑ b : ZMod m, w (ZMod.cast x, b) := by
          apply Finset.sum_congr rfl
          intro x _
          exact sum_cast_multiple m k (fun b => w (ZMod.cast x, b))
    _ = (k : R) * ((k : R) * ∑ a : ZMod m, ∑ b : ZMod m, w (a, b)) := by
          rw [← Finset.mul_sum]
          exact congrArg (fun u : R => (k : R) * u)
            (sum_cast_multiple m k (fun a => ∑ b : ZMod m, w (a, b)))
    _ = _ := by rw [Fintype.sum_prod_type w, pow_two, mul_assoc]

/-- In particular take P to be equality to one pair, or the affine
zero predicate. This counts the preimage, not the zeros modulo n. -/
theorem card_cast_pair_preimage
    (m k n : ℕ) [NeZero m] [NeZero n] (hn : n = k * m)
    (P : CRTResiduePair m → Prop) [DecidablePred P] :
    ((Finset.univ : Finset (CRTResiduePair n)).filter
      (fun z => P (ZMod.cast z.1, ZMod.cast z.2))).card =
      k^2 * ((Finset.univ : Finset (CRTResiduePair m)).filter P).card := by
  simpa [Finset.sum_ite] using
    (sum_cast_pair_multiple m k n hn
      (fun a => if P a then (1 : ℕ) else 0))

end LeanMathContribution

namespace OMA.S_oeis_a366417

open LeanMathContribution

private theorem primeFactors_pow_succ_base {p : ℕ} (hp : p.Prime) (t : ℕ) :
    (p^(t+1)).primeFactors = p.primeFactors := by
  ext l
  rw [Nat.mem_primeFactors_of_ne_zero (pow_ne_zero (t+1) hp.ne_zero),
      Nat.mem_primeFactors_of_ne_zero hp.ne_zero]
  constructor
  · rintro ⟨hl, hd⟩
    exact ⟨hl, hl.dvd_of_dvd_pow hd⟩
  · rintro ⟨hl, hd⟩
    have h : p ∣ p^(t+1) := ⟨p^t, by rw [pow_succ]; ac_rfl⟩
    exact ⟨hl, hd.trans h⟩

/-- First remove the exponent from the support of the gcd weight.
Only then change the representatives used by liftPolynomial. -/
theorem residueWeight_pow_succ_base {p : ℕ} (hp : p.Prime) (t : ℕ)
    (z : CRTResiduePair (p^(t+1))) :
    residueWeight (p^(t+1)) z =
      residueWeight p (ZMod.cast z.1, ZMod.cast z.2) := by
  calc
    _ = A023900 (Int.gcd (liftPolynomial z) (p : ℤ)) := by
      unfold residueWeight A023900
      rw [gcdWeight_eq_prod_ite _ _ (pow_pos hp.pos (t+1)),
          gcdWeight_eq_prod_ite _ _ hp.pos,
          primeFactors_pow_succ_base hp t]
    _ = _ := A023900_intGcd_congr hp.pos (liftPolynomial_congr (m := p) z)

theorem A366450_prime_pow_succ {p : ℕ} (hp : p.Prime) (t : ℕ) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    A366450 (p^(t+1)) = (p : ℚ)^t * ((p : ℚ) - affineCount p) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero (p^(t+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hs :
      (∑ z : CRTResiduePair (p^(t+1)), (residueWeight (p^(t+1)) z : ℚ)) =
        ((p^t : ℕ) : ℚ)^2 * ∑ a : CRTResiduePair p, (residueWeight p a : ℚ) := by
    simp_rw [residueWeight_pow_succ_base hp t]
    exact sum_cast_pair_multiple p (p^t) (p^(t+1)) (pow_succ p t)
      (fun a => (residueWeight p a : ℚ))
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  calc
    A366450 (p^(t+1)) = (p : ℚ)^t * A366450 p := by
      rw [A366450_eq_residue_sum (p^(t+1)), A366450_eq_residue_sum p, hs]
      simp only [Nat.cast_pow, pow_succ (p : ℚ) t]
      field_simp [hpq, pow_ne_zero t hpq] <;> ring
    _ = _ := by rw [A366450_prime hp]

end OMA.S_oeis_a366417
```

**Passage to all positive \(n\).** For \(n>1\), factor \(n=\prod_{p\mid n}p^{r_p}\). The factors here are pairwise coprime, so the supplied `A366450_mul_coprime` applies to these **whole prime powers**. Multiplying the local formulas gives
\[
 A366450(n)
 =\left(\prod_{p\mid n}p^{r_p-1}\right)\prod_{p\mid n}(p-N_p)
 =\frac{n}{\operatorname{rad}(n)}\prod_{p\mid n}(p-N_p).
\]
The quotient is exact in \(\mathbb N\); the signed factors and final equality may be read in \(\mathbb Q\), as in the source. At \(n=1\) the unique pair has gcd \(1\) and weight \(1\), agreeing with the empty products.

**Why the eta identity stops.** The discrepancy is already visible at \(4\), without invoking a Hecke recurrence. Modulo \(2\), both \(x^3-x^2\) and \(y^2+y\) vanish for every residue, so \(N_2=4\) and \(A366450(4)=2(2-4)=-4\). For the level-11 eta product \(\eta(\tau)^2\eta(11\tau)^2\), the coefficient of \(q^4\) is instead the coefficient of \(q^3\) in \((1-q)^2(1-q^2)^2(1-q^3)^2\), namely \(4-2=2\). Agreement at primes plus coprime multiplicativity controls squarefree indices; it does not determine agreement on repeated prime factors.