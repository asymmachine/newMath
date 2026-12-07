**One rational factor determines the integral factorization.** Write \(A_E\) for the image of an integer polynomial in \(E[X]\), where \(E\) is a field over \(\mathbb Q\). Suppose \(P\in\mathbb Z[X]\) is monic and
\[
P_E=QD,\qquad Q\text{ monic},\qquad Q\in\operatorname{im}(\mathbb Q[X]\to E[X]).
\]
Then there are unique \(S,U\in\mathbb Z[X]\) with \(S_E=Q\) and \(U_E=D\). Both are monic, \(P=SU\), and **\(U=P/_{\mathrm m}S\)**, the quotient by monic division in \(\mathbb Z[X]\). There is no rationality or monicity hypothesis on \(D\).

**Proof.** Since \(D\) witnesses \(Q\mid P_E\), `PR55014.int_lifts_of_rat_monic_factor` from `MonicFactor.lean` gives an integer lift \(S\) of \(Q\). The coefficient map \(\mathbb Z\to E\) is injective, being the composite through \(\mathbb Q\); hence \(S\) is monic.

Divide **over \(\mathbb Z\)**: write \(P=SU+R\), with \(R=0\) or \(\deg R<\deg S\). If \(R\ne0\), then \(R_E\ne0\) and
\[
R_E=Q(D-U_E).
\]
By injectivity, \(\deg R_E=\deg R<\deg S=\deg Q\), whereas a nonzero multiple of \(Q\) in \(E[X]\) has degree at least \(\deg Q\). Thus \(R=0\). Cancelling the nonzero polynomial \(Q\) now gives \(U_E=D\). Taking leading coefficients in \(P=SU\) gives \(\operatorname{lc}(U)=1\). Uniqueness of each lift follows coefficientwise from injectivity. In particular, the argument identifies the lift of the **specified** cofactor \(D\), not just some integral divisor of complementary degree.

### Standalone Lean candidate

This is a Lean 4.33.1 candidate, not a compilation claim. It inlines the first-factor descent so it needs no local `MonicFactor` or Tau Ceti import. For the new step, it maps the monic **quotient** rather than the remainder: over \(E\), the quotient of \(QD\) by \(Q\) is \(D\). It then reflects the product equality coefficientwise. The `exact?` calls are for the displayed monic-division identities.

```lean
import Mathlib

open Polynomial

namespace PR55014

set_option maxHeartbeats 800000 in
theorem int_factorization_of_one_rat_factor
    {E : Type*} [Field E] [Algebra ℚ E]
    {P : ℤ[X]} {Q D : E[X]}
    (hP : P.Monic) (hQ : Q.Monic)
    (hrat : Q ∈ lifts (algebraMap ℚ E))
    (hfac : P.map (algebraMap ℤ E) = Q * D) :
    ∃ S U : ℤ[X], S.Monic ∧ U.Monic ∧
      S.map (algebraMap ℤ E) = Q ∧ U.map (algebraMap ℤ E) = D ∧
      P = S * U ∧ U = P /ₘ S := by
  classical
  have ht (A : ℤ[X]) :
      (A.map (algebraMap ℤ ℚ)).map (algebraMap ℚ E) =
        A.map (algebraMap ℤ E) := by
    rw [map_map, ← IsScalarTower.algebraMap_eq ℤ ℚ E]
  have hinj : Function.Injective (algebraMap ℤ E) := by
    rw [IsScalarTower.algebraMap_eq ℤ ℚ E]
    exact (algebraMap ℚ E).injective.comp (IsFractionRing.injective ℤ ℚ)

  -- Only Q goes through rational-factor descent.
  obtain ⟨q, hq⟩ := (mem_lifts _).mp hrat
  have hqm : q.Monic :=
    monic_of_injective (algebraMap ℚ E).injective (hq.symm ▸ hQ)
  have hd : q ∣ P.map (algebraMap ℤ ℚ) := by
    apply (map_dvd_map' (algebraMap ℚ E)).mp
    refine ⟨D, ?_⟩
    rw [ht, hq, hfac]
  obtain ⟨S, hS⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hP hd
  have hSq : S.map (algebraMap ℤ ℚ) = q := by
    simpa only [hqm.leadingCoeff, C_1, mul_one] using hS
  have hSm : S.Monic :=
    monic_of_injective (IsFractionRing.injective ℤ ℚ) (hSq.symm ▸ hqm)
  have hSQ : S.map (algebraMap ℤ E) = Q := by
    rw [← ht S, hSq, hq]

  -- Construct the other lift in ℤ[X], without a rational witness for D.
  have hUD : (P /ₘ S).map (algebraMap ℤ E) = D := by
    have hmap :
        (P /ₘ S).map (algebraMap ℤ E) =
          P.map (algebraMap ℤ E) /ₘ S.map (algebraMap ℤ E) := by
      first | exact? | symm; exact?
    rw [hmap, hfac, hSQ]
    -- Exact division by the monic factor, in either product order.
    first
    | (simp [hQ] <;> done)
    | exact?
    | rw [mul_comm Q D]
      first | (simp [hQ] <;> done) | exact?

  have hprod : P = S * (P /ₘ S) := by
    have he : P.map (algebraMap ℤ E) =
        (S * (P /ₘ S)).map (algebraMap ℤ E) := by
      rw [Polynomial.map_mul, hSQ, hUD, hfac]
    ext n
    apply hinj
    simpa only [Polynomial.coeff_map] using
      congrArg (fun B : E[X] => B.coeff n) he

  have hUm : (P /ₘ S).Monic := by
    have hl : (S * (P /ₘ S)).leadingCoeff = 1 :=
      (congrArg (fun B : ℤ[X] => B.leadingCoeff) hprod).symm.trans
        hP.leadingCoeff
    change (P /ₘ S).leadingCoeff = 1
    simpa only [leadingCoeff_mul, hSm.leadingCoeff, one_mul] using hl

  exact ⟨S, P /ₘ S, hSm, hUm, hSQ, hUD, hprod, rfl⟩

theorem both_mem_int_lifts_of_one_rat_factor
    {E : Type*} [Field E] [Algebra ℚ E]
    {P : ℤ[X]} {Q D : E[X]}
    (hP : P.Monic) (hQ : Q.Monic)
    (hrat : Q ∈ lifts (algebraMap ℚ E))
    (hfac : P.map (algebraMap ℤ E) = Q * D) :
    Q ∈ lifts (algebraMap ℤ E) ∧ D ∈ lifts (algebraMap ℤ E) := by
  obtain ⟨S, U, _, _, hS, hU, _, _⟩ :=
    int_factorization_of_one_rat_factor hP hQ hrat hfac
  exact ⟨(mem_lifts _).mpr ⟨S, hS⟩, (mem_lifts _).mpr ⟨U, hU⟩⟩

end PR55014
```

### Short exact sequences, including rank zero

For \(0\to\sigma\xrightarrow{i}\rho\xrightarrow{\pi}\tau\to0\), assume `hρ : ρ.HasIntegralCharpolyOutside I F T`. A sufficient hypothesis for **both** ends to have integral characteristic polynomials outside \(T\) is the placewise disjunction
\[
\forall v\notin T,\quad
\chi_{\sigma,v}\in\operatorname{im}\mathbb Q[X]
\quad\lor\quad
\chi_{\tau,v}\in\operatorname{im}\mathbb Q[X].
\]
The rational end need not be the same end at every place.

Indeed, at \(v\notin T\), take the monic \(P\) from `hρ.exists_monic_map_eq hv`, as in `Representation.HasIntegralCharpolyOutside.of_charpoly_dvd` in `pr55014.diff`. The exact product identity is `i.charpoly_apply_eq_mul_of_exact π hi hπ hex (F v)`, used in `Representation.isPureOutside_iff_of_exact` in `PurityOperations.lean`. Compose those equalities and apply the two-lift lemma, commuting the product if the rational end is \(\tau\). The required monicity is `charpoly_monic`. The unramified components follow separately from `Representation.IsUnramifiedOutside.of_injective` and `Representation.IsUnramifiedOutside.of_surjective`. In fact, under `hρ`, the placewise disjunction is also **necessary**: if both ends have integer lifts, mapping either lift through \(\mathbb Q[X]\) gives a rational lift.

There is no positive-rank condition hidden in cancellation. If \(Q=1\), injectivity forces \(S=1\), and the quotient is \(P\), lifting \(D=P_E\). If \(D=1\), injectivity forces \(U=1\), and \(S=P\). These are exactly the cases of a rank-zero end, whose characteristic polynomial is the empty determinant \(1\); if the middle has rank zero, both ends do as well. By contrast, dropping rationality of **both** ends fails already for \((X-\sqrt2)(X+\sqrt2)=X^2-2\) over \(\mathbb R\): neither constant coefficient is rational. This is the obstruction realized by the two eigenlines in the final example of `PurityOperations.lean`.