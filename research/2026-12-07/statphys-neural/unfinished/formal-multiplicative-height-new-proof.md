**The coefficient refinement is a shift of indices, not just a height calculation.** Write \(F(U,V)=U+V+UV\), and use the coordinate \(X\) of the PR. On a characteristic-\(p\) fibre, put \(q=p^n\). For a scalar \(a\) acting on \(F\), write \(c_j(a)=[X^j][a](X)\), including \(c_0(a)=0\). Then
\[
\boxed{\quad
 c_k(p^n a)=
 \begin{cases}
 c_{k/q}(a)&q\mid k,\\
 0&q\nmid k .
 \end{cases}\quad} \tag{1}
\]
In particular the entire coefficient vector of \([p]^{\circ n}\) is the delta function at \(p^n\), including for \(n=0\). For the \(\mathbb Z_p\)-action there is a converse use of the coefficients: **the coefficient at \(p^r\) of \([a]\) on the special fibre is digit \(r\) of \(a\)**. Thus those coefficients distinguish scalars that the tangent action does not distinguish.

### Relation to the supplied head

At `0eeb6dd5c14ac6be1fc10c0d5be4be5a5b457235`, `TauCeti.FormalModule.𝔾ₘ_act_toPowerSeries` identifies the **constructed** action with `binomialSeries R a - 1`. Its hypotheses put `BinomialRing` on the scalar ring \(A\), **not** on the coefficient algebra \(R\). `FormalGroup.homDefect_𝔾ₘ_binomialSeries_sub_one` is the endomorphism result used in that construction. The revised head already has `PowerSeries.one_add_mul_subst_derivative_binomialSeries`; the earlier review at `6792417` is not evidence that this helper is missing.

In contrast, `TauCeti.FormalModule.height_𝔾ₘ` takes **any** `ρ : FormalModule ℤ_[p] (FormalGroup.𝔾ₘ (R := R))`. Under `[IsLocalRing R]` and `[IsLocalHom (algebraMap ℤ_[p] R)]`, its proof puts characteristic \(p\) on `ResidueField R`: \(p\) is a nonunit in \(\mathbb Z_p\), its image remains a nonunit, and its residue is zero. The proof then uses `ρ.height_eq_formalGroup_height`, `FormalGroup.map_𝔾ₘ`, and `_root_.FormalGroup.height_𝔾ₘ`. Formula (1) describes coefficients on **that fibre**; it does not assert their vanishing in mixed characteristic before reduction.

### Proof and digit consequence

For a natural number \(m\), the group-law multiple \(B_m=[m]_F\) satisfies \(B_0=0\) and \(B_{m+1}=F(B_m,X)\). Since \(1+F(U,V)=(1+U)(1+V)\), induction gives, integrally,
\[
B_m(X)=(1+X)^m-1,\qquad B_m(B_d(X))=B_{dm}(X).
\]
These are polynomials over \(\mathbb Z\); no binomial-ring structure is needed. For any formal module structure on this law, `act_one` and `act_add` force the same natural multiples. In characteristic \(p\), Frobenius gives \(B_p(X)=X^p\), hence \(B_p^{\circ n}=B_{p^n}=X^q\). In particular the first nonzero degree for \([p]\) over the residue field is \(p=p^1\), with coefficient one: the height-one witness in this coordinate.

Now use scalar multiplication as **composition**, choosing the order
\[
[p^n a](X)=[a]\big(B_{p^n}(X)\big)=[a](X^q).
\]
Substitution sends \(c_jX^j\) to \(c_jX^{qj}\); since \(q>0\), these degrees are distinct. This proves (1), without raising any \(c_j\) to a power. For natural \(a=m\), the retained coefficients at \(qj\), \(j>0\), are exactly \(\binom mj\bmod p\); the coefficient at zero is zero, not \(\binom m0\).

For a stronger consequence, take the residue field in the PR's \(\mathbb Z_p\) setting. If \(a-b=p^s u\ne0\) with \(u\in\mathbb Z_p^\times\), scalar additivity gives the **ordinary series difference**
\[
[a]-[b]=(1+[b])\,[p^s u].
\]
The first factor has constant term one. By (1), the second has zero coefficients below \(p^s\) and coefficient \(\bar u\ne0\) at \(p^s\), because the linear coefficient of \([u]\) is the image of \(u\). Consequently
\[
\operatorname{ord}_X([a]-[b])=p^{v_p(a-b)},\qquad
[X^{p^s}]([a]-[b])=\bar u.
\]
In particular, to compute through degree \(k<p^L\), one can replace \(a\) by its ordinary integer representative \(m=\sum_{i<L}a_ip^i\) modulo \(p^L\). On the fibre,
\[
1+[m](X)=\prod_{i<L}(1+X^{p^i})^{a_i}.
\]
Writing \(k=\sum_{i<L}k_ip^i>0\), the coefficient is \(\prod_{i<L}\binom{a_i}{k_i}\) in the prime field: an exponent picked from factor \(i\) has digit at most \(a_i<p\), so uniqueness of base-\(p\) expansion permits only the indicated choices. Taking \(k=p^r\) gives the claimed digit \(a_r\). This argument needs no assumed continuity of the scalar action. It also shows why reducing the **scalar** modulo \(p\) first is wrong: \(1+p\) and \(1\) have the same tangent action, but \([1+p]=X+X^p+X^{p+1}\ne X\) on the fibre.

### Standalone Lean file

The implementation below targets Lean 4.33.1 with Mathlib. It proves the integral composition and iteration formulas, exact reduction of every integer coefficient of \(B_{p^n}\) in `ZMod p`, and both branches of (1) for **all natural scalar multiples** using polynomial substitution. The last three checks compute the binomial residues independently of the iteration proof. The power-series and \(\mathbb Z_p\)-digit consequences above are mathematical proofs, not claimed as Lean declarations in this file. No compilation log was supplied, and I have not verified elaboration by running Lean.

```lean
import Mathlib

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
```

The last check tests more than height: \([6]\) over \(\mathbb F_3\) retains the coefficient **two** from degree one of \([2]\), now at degree three. The shift law preserves the coefficient itself, not merely whether it vanishes.