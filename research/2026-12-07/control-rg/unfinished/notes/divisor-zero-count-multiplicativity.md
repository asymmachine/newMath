The zero test that factors under CRT is the one for the **integer lift of the same pair**. If \(u=\mathrm{liftPolynomial}(z)\), then the reduction of \(z\) at \(d\) is a zero exactly when \(d\mid u\). Thus coprimality splits the zero test, and `crtResiduePairEquiv h` reindexes the count. Neither step uses multiplicativity of `A366450`.

I don't have a Lean runner or external API tool in this session, so I can't report a compilation run of the new code. The first block needs only the supplied CRT, polynomial, and lift-count declarations. The second also needs `Mathlib.NumberTheory.ArithmeticFunction.Moebius` and `A023900_eq_sum` for the **same** `A023900` constant. If assembling the pasted text as one file, move imports to the header, restore `namespace LeanMathContribution` before `zsum_range_rep`, and do not redeclare `A023900` in the Möbius section.

### Zero-count multiplicativity and exact divisor count

```lean
namespace OMA.S_oeis_a366417

open LeanMathContribution
open scoped BigOperators

private noncomputable def curveVal {k : ℕ} (z : CRTResiduePair k) : ZMod k :=
  z.1 ^ 3 - z.1 ^ 2 - z.2 ^ 2 - z.2

private noncomputable def curveRed (d : ℕ) {N : ℕ} (z : CRTResiduePair N) :
    CRTResiduePair d :=
  (ZMod.cast z.1, ZMod.cast z.2)

/-- Reduce the integer polynomial value, not the result of an assumed
ring hom between arbitrary moduli. -/
private theorem dvd_lift_iff_curveRed (d : ℕ) {N : ℕ} (z : CRTResiduePair N) :
    (d : ℤ) ∣ liftPolynomial z ↔ curveVal (curveRed d z) = 0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [curveVal, curveRed, liftPolynomial, f, ZMod.intCast_cast]

private theorem curveVal_crt_zero_iff {m n : ℕ} (h : m.Coprime n)
    (z : CRTResiduePair (m * n)) :
    curveVal z = 0 ↔
      curveVal (curveRed m z) = 0 ∧ curveVal (curveRed n z) = 0 := by
  have hs : (((m * n : ℕ) : ℤ) ∣ liftPolynomial z) ↔ curveVal z = 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [curveVal, liftPolynomial, f, ZMod.intCast_cast]
  rw [← hs, ← dvd_lift_iff_curveRed m z, ← dvd_lift_iff_curveRed n z]
  simp only [natCast_dvd_iff_dvd_natAbs]
  constructor
  · intro hd
    exact ⟨(show m ∣ m * n by simp).trans hd,
           (show n ∣ m * n by simp).trans hd⟩
  · rintro ⟨hm, hn⟩
    exact h.mul_dvd_of_dvd_of_dvd hm hn

private noncomputable def curveInd {k : ℕ} (z : CRTResiduePair k) : ℕ :=
  if curveVal z = 0 then 1 else 0

private theorem sum_curveInd (k : ℕ) [NeZero k] :
    (∑ z : CRTResiduePair k, curveInd z) = affineCount k := by
  simp [curveInd, curveVal, affineCount, Finset.sum_ite]

private theorem curveInd_crt {m n : ℕ} (h : m.Coprime n)
    (z : CRTResiduePair (m * n)) :
    curveInd z = curveInd (curveRed m z) * curveInd (curveRed n z) := by
  unfold curveInd
  rw [curveVal_crt_zero_iff h z]
  by_cases hm : curveVal (curveRed m z) = 0 <;>
    by_cases hn : curveVal (curveRed n z) = 0 <;> simp [hm, hn]

local instance countNeZeroMul (m n : ℕ) [NeZero m] [NeZero n] :
    NeZero (m * n) :=
  ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩

theorem affineCount_mul_coprime {m n : ℕ} [NeZero m] [NeZero n]
    (h : m.Coprime n) :
    affineCount (m * n) = affineCount m * affineCount n := by
  let W : CRTResiduePair m × CRTResiduePair n → ℕ :=
    fun t => curveInd t.1 * curveInd t.2
  calc
    affineCount (m * n) = ∑ z : CRTResiduePair (m * n), curveInd z :=
      (sum_curveInd (m * n)).symm
    _ = ∑ z : CRTResiduePair (m * n), W (crtResiduePairEquiv h z) := by
      apply Finset.sum_congr rfl
      intro z _
      simpa only [W, crtResiduePairEquiv_apply, curveRed] using curveInd_crt h z
    _ = ∑ t : CRTResiduePair m × CRTResiduePair n, W t :=
      (crtResiduePairEquiv h).sum_comp W
    _ = ∑ a : CRTResiduePair m, ∑ b : CRTResiduePair n, curveInd a * curveInd b :=
      Fintype.sum_prod_type W
    _ = (∑ a : CRTResiduePair m, curveInd a) *
        (∑ b : CRTResiduePair n, curveInd b) :=
      (Fintype.sum_mul_sum (fun a : CRTResiduePair m => curveInd a)
        (fun b : CRTResiduePair n => curveInd b)).symm
    _ = _ := by rw [sum_curveInd m, sum_curveInd n]

/-- Total spelling for use under a divisor sum. The value at zero is a
convention; at every positive modulus this is the original `affineCount`. -/
noncomputable def affineZeroCount (d : ℕ) : ℕ :=
  if hd : d = 0 then 0 else @affineCount d ⟨hd⟩

theorem affineZeroCount_eq_count (d : ℕ) [NeZero d] :
    affineZeroCount d = affineCount d := by
  simp [affineZeroCount, NeZero.ne d]

theorem affineZeroCount_mul_coprime {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (h : m.Coprime n) :
    affineZeroCount (m * n) = affineZeroCount m * affineZeroCount n := by
  letI : NeZero m := ⟨hm.ne'⟩
  letI : NeZero n := ⟨hn.ne'⟩
  simpa only [affineZeroCount_eq_count] using affineCount_mul_coprime h

/-- The number of pairs *at N* on which d divides the integer polynomial.
No coprimality between d and N/d is required. -/
theorem card_dvd_liftPolynomial (d N : ℕ) [NeZero d] [NeZero N]
    (hd : d ∣ N) :
    ((Finset.univ : Finset (CRTResiduePair N)).filter
      (fun z => (d : ℤ) ∣ liftPolynomial z)).card =
      (N / d)^2 * affineCount d := by
  have hf :
      (Finset.univ : Finset (CRTResiduePair N)).filter
          (fun z => (d : ℤ) ∣ liftPolynomial z) =
        Finset.univ.filter (fun z : CRTResiduePair N =>
          curveVal (curveRed d z) = 0) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, dvd_lift_iff_curveRed]
  rw [hf]
  exact card_cast_pair_preimage d (N / d) N (Nat.div_mul_cancel hd).symm
    (fun a => curveVal a = 0)

end OMA.S_oeis_a366417
```

### All-positive-\(N\) divisor formula

The key reindexing is
\[
d\mid\gcd(u,N)\quad\Longleftrightarrow\quad d\mid N\ \land\ (d:\mathbb Z)\mid u.
\]
After interchanging the sums, `card_dvd_liftPolynomial` supplies the factor \((N/d)^2\). The original normalization \(1/N\) and the \(d\) from `A023900_eq_sum` turn this into \(N/d\), using exact natural division.

```lean
namespace OMA.S_oeis_a366417

open LeanMathContribution
open scoped BigOperators ArithmeticFunction.Moebius

private theorem residueWeight_divisor_expansion (N : ℕ) [NeZero N]
    (z : CRTResiduePair N) :
    residueWeight N z = ∑ d ∈ N.divisors,
      if (d : ℤ) ∣ liftPolynomial z then μ d * (d : ℤ) else 0 := by
  let u : ℤ := liftPolynomial z
  have hg : 0 < Int.gcd u (N : ℤ) := by
    change 0 < Nat.gcd u.natAbs N
    apply Nat.pos_of_ne_zero
    intro he
    have hd := Nat.gcd_dvd_right u.natAbs N
    rw [he] at hd
    exact (NeZero.ne N) (by simpa using hd)
  have hf : (Int.gcd u (N : ℤ)).divisors =
      N.divisors.filter (fun d => (d : ℤ) ∣ u) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, hg.ne', NeZero.ne N,
      and_true, natCast_dvd_iff_dvd_natAbs]
    change (d ∣ Nat.gcd u.natAbs N) ↔ d ∣ N ∧ d ∣ u.natAbs
    rw [Nat.dvd_gcd_iff, and_comm]
  change A023900 (Int.gcd u (N : ℤ)) =
    ∑ d ∈ N.divisors, if (d : ℤ) ∣ u then μ d * (d : ℤ) else 0
  rw [A023900_eq_sum hg, hf, Finset.sum_filter]

private theorem sum_residueWeight_divisors (N : ℕ) [NeZero N] :
    (∑ z : CRTResiduePair N, residueWeight N z) =
      ∑ d ∈ N.divisors,
        (((N / d : ℕ) : ℤ)^2 * (affineZeroCount d : ℤ)) * (μ d * (d : ℤ)) := by
  calc
    _ = ∑ z : CRTResiduePair N, ∑ d ∈ N.divisors,
          if (d : ℤ) ∣ liftPolynomial z then μ d * (d : ℤ) else 0 :=
      Finset.sum_congr rfl (fun z _ => residueWeight_divisor_expansion N z)
    _ = ∑ d ∈ N.divisors, ∑ z : CRTResiduePair N,
          if (d : ℤ) ∣ liftPolynomial z then μ d * (d : ℤ) else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      have hdiv : d ∣ N := (Nat.mem_divisors.mp hd).1
      letI : NeZero d := ⟨by
        intro he
        exact (NeZero.ne N) (by simpa [he] using hdiv)⟩
      rw [Finset.sum_ite]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero,
        card_dvd_liftPolynomial d N hdiv, affineZeroCount_eq_count,
        Nat.cast_mul, Nat.cast_pow]

theorem A366450_eq_divisor_sum (N : ℕ) (hN : 0 < N) :
    A366450 N = ∑ d ∈ N.divisors,
      (μ d : ℚ) * ((N / d : ℕ) : ℚ) * (affineZeroCount d : ℚ) := by
  letI : NeZero N := ⟨hN.ne'⟩
  have hnq : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have hq :
      (∑ z : CRTResiduePair N, (residueWeight N z : ℚ)) =
        ∑ d ∈ N.divisors,
          (((N / d : ℕ) : ℚ)^2 * (affineZeroCount d : ℚ)) *
          ((μ d : ℚ) * (d : ℚ)) := by
    exact_mod_cast sum_residueWeight_divisors N
  rw [A366450_eq_residue_sum, hq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  let q : ℚ := ((N / d : ℕ) : ℚ)
  let a : ℚ := affineZeroCount d
  let w : ℚ := μ d
  have hdiv : d ∣ N := (Nat.mem_divisors.mp hd).1
  have hqd : q * (d : ℚ) = (N : ℚ) := by
    change ((N / d : ℕ) : ℚ) * (d : ℚ) = (N : ℚ)
    exact_mod_cast Nat.div_mul_cancel hdiv
  change (1 / (N : ℚ)) * ((q^2 * a) * (w * (d : ℚ))) = w * q * a
  calc
    _ = (1 / (N : ℚ)) * ((q * (d : ℚ)) * (w * q * a)) := by ring
    _ = _ := by rw [hqd]; field_simp [hnq] <;> ring

open Classical in
theorem A366450_eq_squarefree_divisor_sum (N : ℕ) (hN : 0 < N) :
    A366450 N = ∑ d ∈ N.divisors.filter Squarefree,
      (μ d : ℚ) * ((N / d : ℕ) : ℚ) * (affineZeroCount d : ℚ) := by
  classical
  rw [A366450_eq_divisor_sum N hN, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hs : Squarefree d
  · rw [if_pos hs]
  · have hz : μ d = 0 := by
      first
      | exact if_neg hs
      | simpa [ArithmeticFunction.moebius, hs]
      | exact?
    simp [hs, hz]

end OMA.S_oeis_a366417
```

In particular, the prime-power case does **not** require a claim that every zero modulo \(p\) lifts to a zero modulo \(p^e\). What lifts uniformly is the condition **\(p\mid\mathrm{liftPolynomial}(z)\)** on pairs modulo \(p^e\). This distinction is why the divisor formula works without any nonsingularity hypothesis.