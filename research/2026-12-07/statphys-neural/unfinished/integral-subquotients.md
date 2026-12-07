**Verdict: no substantiated mathematical blocker.** The direction of descent in `Representation.HasIntegralCharpolyOutside.of_charpoly_dvd` is correct: first produce a divisor **over \(\mathbb Q\)**, then descend its coefficients to \(\mathbb Z\). Neither the existence of a divisor over \(E\) alone nor the integrality of its roots would justify the second step. The injective and surjective wrappers both put the smaller characteristic polynomial on the divisor side.

This is a review of the supplied diff for head `d7ac3a18b91c03ae53b3b6b4529f175eb1e7e565` against the supplied `PurityOperations.lean`. The acquisition record says there were no reviews then. I have not independently verified live PR state, Lean elaboration, or CI; the verification narrative in the PR body is not a build log.

### 1. Audit of the arithmetic step

Fix \(v\notin T\). Write \(f=\chi_{\rho(Fv)}\), \(g=\chi_{\sigma(Fv)}\), and denote coefficient maps by subscripts. The proof has four distinct obligations.

1. **Choose the right lifts.** `h.exists_monic_map_eq hv` gives a **monic** \(P\in\mathbb Z[X]\) with \(P_E=f\). `Polynomial.mem_lifts` applied to `hrat v hv` gives \(Q\in\mathbb Q[X]\) with \(Q_E=g\). The rationality assumption is about this polynomial, not a rational model for the representation. Since \(\mathbb Q\to E\) is an injective unital map from a field, it preserves the leading term. Thus \(g\) monic implies \(Q\) monic, as used by `Polynomial.monic_of_injective`. This also works for \(Q=1\).

2. **Reflect divisibility before invoking integral closure.** The input `hd v hv` says \(Q_E\mid P_E\). The `.mp` use of `Polynomial.map_dvd_map' (algebraMap ℚ E)` needs the right-hand polynomial in the form \((P_{\mathbb Q})_E\). `Polynomial.map_map` and `IsScalarTower.algebraMap_eq` supply exactly
   \[
   (P_{\mathbb Q})_E=P_E:
   \]
   the composite \(\mathbb Z\to\mathbb Q\to E\) agrees with the integer cast to \(E\). The resulting conclusion `hdQ` is \(Q\mid P_{\mathbb Q}\), **not** a claim that every factorization of \(P_E\) is rational.

   An independent check is to divide \(P_{\mathbb Q}=QS+R\) in \(\mathbb Q[X]\), with \(R=0\) or \(\deg R<\deg Q\). After mapping to \(E\), \(Q_E\mid R_E\). A nonzero \(R\) would retain its degree and give a nonzero multiple of \(Q_E\) of smaller degree. Hence \(R=0\). No finite-degree, algebraicity, or splitting hypothesis on \(E/\mathbb Q\) is hidden here.

3. **Remove the scalar ambiguity.** The call `IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hPmonic hdQ` is over \(\mathbb Z\) and its fraction field \(\mathbb Q\), not over \(\mathbb Z\) and \(E\). It gives the integer polynomial up to the scalar `C Q.leadingCoeff`. The line using `hQmonic.leadingCoeff`, `C_1`, and `mul_one` needs and obtains the specialization \((Q_0)_{\mathbb Q}=Q\). Discarding the scalar without proving monicity would be wrong.

   Here is a direct Gauss-lemma check of precisely this specialization. Write \(P_{\mathbb Q}=QS\); since \(P,Q\) are monic, so is \(S\). Write \(Q=A/a,\ S=B/b\) with \(A,B\in\mathbb Z[X]\) primitive and positive leading coefficients \(a,b\), respectively. Then \(AB=abP\). For every prime \(p\), both primitive polynomials are nonzero modulo \(p\), so their product is nonzero in \(\mathbb F_p[X]\). Consequently no prime divides \(ab\), and \(a=b=1\). In particular **both** the divisor and its cofactor are integral.

4. **Return to the actual predicate.** The goal is an integer lift in \(E[X]\), not just an equality in \(\mathbb Q[X]\). The last `rw` expands the direct integer map into the composite, giving
   \[
   (Q_0)_E=((Q_0)_{\mathbb Q})_E=Q_E=g .
   \]
   This explains why the tower rewrite in the final witness goes the other way from the simplification in `hdQ`. The unramified component of the result is exactly `hσ`. In this general criterion the *polynomial* component of the ambient hypothesis suffices for all the arithmetic; ambient unramifiedness is useful in the wrappers, not in Gauss descent.

### 2. Transport and boundary cases

| New declaration under `Representation.HasIntegralCharpolyOutside` | Intertwiner | Why \(\chi_\sigma\mid\chi_\rho\) and inertia descends |
|---|---|---|
| `of_injective` | \(i:\sigma\to\rho\) | \(\operatorname{im}i\) is invariant and its action is conjugate to that on \(\sigma\). In a basis adapted to the image, \(\chi_\rho=\chi_\sigma\chi_{\mathrm{coker}\,i}\). If \(\rho(s)=1\), then \(i\sigma(s)=i\), so cancel \(i\) by injectivity. |
| `of_surjective` | \(\pi:\rho\to\sigma\) | \(\ker\pi\) is invariant and the quotient action is conjugate to that on \(\sigma\). Thus \(\chi_\rho=\chi_{\ker\pi}\chi_\sigma\). If \(\rho(s)=1\), then \(\sigma(s)\pi=\pi\), so cancel \(\pi\) by surjectivity. |

The exact polynomial calls are `LinearMap.charpoly_dvd_of_injective_of_comp_eq_comp` and `LinearMap.charpoly_dvd_of_surjective_of_comp_eq_comp`. Passing `isIntertwining' (F v)` in both directions as written matches the two `Representation.IsIotaPureOutside.of_injective` / `.of_surjective` divisibility calls in `PurityOperations.lean`. The inertia calls are separately supported there by `Representation.IsUnramifiedOutside.of_injective` and `.of_surjective`. No equivariant complement or semisimplicity is needed.

`Representation.HasIntegralCharpolyOutside.subrepresentation` uses `Rep.subtype`; `.quotient` uses `Rep.mkQ`. The coercion checks with `Rep.coe_subtype_hom` and `Rep.coe_mkQ_hom` reproduce the corresponding parts of `Representation.isPureOutside_iff_subrepresentation_quotient`. The condition `∀ g, U ≤ U.comap (ρ g)` means \(\rho(g)U\subseteq U\), the correct direction for **both** actions. Without stability the statements need not even be defined: swapping the two coordinates does not restrict to the first coordinate line, and sends its zero coset representative \(e_1\) to the nonzero coset of \(e_2\) modulo that line.

Rank zero gives characteristic polynomial **\(1\), not \(0\)**. For \(U=0\) or \(U=V\) the two factors are \(1\) and the full characteristic polynomial in opposite orders. If the ambient rank is zero, a monic divisor of its polynomial \(1\) must be \(1\), so divisibility forces the other rank to be zero too. No positive-rank hypothesis is missing. Finite dimensionality matters to this determinant argument: an infinite-dimensional identity contains identity subspaces of every finite rank \(n\), so no nonzero ordinary polynomial could serve as its characteristic polynomial and be divisible by every \((X-1)^n\). In the injective and surjective wrappers the smaller space is mathematically finite-dimensional already by the map from or into the finite-dimensional ambient space. Finally, if \(T\) contains every place, both outside conditions are vacuous; there is no need for a finite or nonempty set of good places.

### 3. Two consequences relevant to the API

* **A genuine two-stage subquotient needs rationality only at the end.** Suppose \(U\hookrightarrow\rho\) and \(U\twoheadrightarrow W\) are equivariant. At each good place the two linear-map lemmas give \(\chi_W\mid\chi_U\mid\chi_\rho\), and the two unramifiedness lemmas give unramifiedness of \(W\). Applying `of_charpoly_dvd` **directly to \(W,\rho\)** proves the result from rationality of \(\chi_W\). Iterating the two *integrality* wrappers would demand an unnecessary rationality hypothesis on \(\chi_U\). The distinction is real: take generator action \(\operatorname{diag}(1,\sqrt2,-\sqrt2)\), \(U\) the first two coordinates and \(W\) its quotient by the second. The three polynomials are \((X-1)(X^2-2)\), \((X-1)(X-\sqrt2)\), and \(X-1\). With cyclic group and trivial inertia this is an example in the stated setting.

* **In a short exact sequence, rationality of either end suffices for integrality of both ends**, given ambient integrality. The identity used in `PurityOperations.lean` is `i.charpoly_apply_eq_mul_of_exact π hi hπ hex (F v)`. Descend the rational end to a monic \(Q_0\in\mathbb Z[X]\) as above. Division of \(P\) by monic \(Q_0\) takes place in \(\mathbb Z[X]\); the remainder vanishes after mapping to \(E\) by the product identity, hence vanishes over \(\mathbb Z\). Cancellation of \((Q_0)_E\ne0\) identifies the mapped integer quotient with the other end's characteristic polynomial. Both ends inherit unramifiedness. Thus the separate `hrat` arguments on the two standalone wrappers do not indicate two independent rationality obligations in an exact-sequence application.

### 4. Counterexamples and exact tests

For a compact polynomial suite, put \(H=X^2-2,\ P_*=H^2,\ a=\sqrt2,\ E=\mathbb Q(a)\), and \(D=X-\tfrac12\). The following are exact expectations, not reported Lean test runs.

| Ambient \(P\) | Candidate \(Q\) | Expected result / reason |
|---|---|---|
| \(P_*\) | \(H\) | Proper rational monic divisor; integer lift \(H\), cofactor \(H\). Tests repeated factors with no coprimality and an irreducible rational divisor that splits in \(E\). |
| \(P_*\) | \(1,\ P_*\) | Both pass, with cofactors \(P_*,1\); for the empty ambient space the specialization is \(1=1\cdot1\). |
| \(P_*\) | \(X-a\) | Divides over \(E\), with cofactor \((X+a)H\); its root is integral, but its constant coefficient is not rational, so no integer lift. |
| \(P_*\) | \(H/2\) | Rational divisor, cofactor \(2H\); not in \(\mathbb Z[X]\). It is the **normalized** divisor \(H\) that descends. This tests divisor monicity at the polynomial layer. |
| \(P_*\) | \(D\) | Rational and monic, no integer lift, **not** a divisor: \(P_*(1/2)=49/16\ne0\). |
| \(2X-1\) | \(D\) | Divides with cofactor \(2\); ambient polynomial integer and primitive but **not monic**. Primitivity of the ambient polynomial is not a substitute here. |
| \(D\) | \(D\) | Monic and divides by equality, but ambient integrality is gone and the conclusion fails. |

This uses one nontrivial positive ambient fixture. For independent tests of the two ambient arithmetic hypotheses, three ambient regimes are necessary: monic integer, nonmonic integer, and monic noninteger. The nonmonic rows are polynomial tests, not purported characteristic polynomials. The positive proper-factor row can also test both intertwiner APIs **without** inadvertently testing only split representations: use generator matrix
\[
 A=\begin{pmatrix}0&2\\1&0\end{pmatrix},\qquad
 B=\begin{pmatrix}A&I_2\\0&A\end{pmatrix}.
\]
Restriction to the first plane and quotient by it both have polynomial \(H\); \(B\) has polynomial \(H^2\). This extension is nonsplit: \(B^2-2I\) has nonzero upper-right block \(2A\), whereas \(A\oplus A\) is annihilated by \(H\).

For the assumptions specific to representations:

* **Rationality.** The final example of `PurityOperations.lean` uses one place, \(T=\varnothing\), trivial inertia, and the generator of `Multiplicative ℤ` acting by \(\sqrt2,-\sqrt2\) on two lines. The ambient polynomial is \(X^2-2\); the first line and the quotient by it have polynomials \(X-\sqrt2\) and \(X+\sqrt2\). Neither lifts from \(\mathbb Q\), although both roots are algebraic integers. In fact under monic ambient integrality and divisibility, root integrality is *automatic*, so adding it in place of `hrat` imposes no protection at all.
* **Unramifiedness of an unrelated divisor representation.** Take one place, \(T=\varnothing\), \(G=C_2,\ I=G,\ F=1\), over \(\mathbb Q\). Let \(\rho\) be the trivial line and \(\sigma\) the sign line. Both Frobenius polynomials are exactly \(X-1\), but the generator of inertia acts by \(-1\) on \(\sigma\). Even **equality** of all tested polynomials cannot supply `hσ`.
* **Injectivity, surjectivity, and equivariance.** With cyclic group, trivial inertia and generator \(F\), take \(\rho(F)=1\) and \(\sigma(F)=1/2\) on rational lines. The zero map intertwines in either direction but is neither injective nor surjective; the target conclusion for \(\sigma\) fails by its constant coefficient \(-1/2\). Conversely the underlying identity of the two vector spaces is bijective but does not intertwine. Thus neither the rank condition on the map nor equivariance can do the other's job.
* **Integral closure in a proposed generalization.** Replace \(\mathbb Z\) by \(R=\mathbb Z[2\sqrt2]\), with fraction field \(\mathbb Q(\sqrt2)\). The monic \(X-\sqrt2\) is now a **fraction-field-rational** divisor of \(X^2-2\in R[X]\), but does not belong to \(R[X]\): elements of \(R\) have the form \(m+2n\sqrt2\) with \(m,n\in\mathbb Z\). Thus the integrally closed base in the invoked Mathlib result is substantive, not just an artifact of the proof.

The main API point is to retain the standalone divisibility criterion: it proves more about actual subquotients than chaining the convenience wrappers, while keeping the inertia obligation visible exactly where polynomial data cannot discharge it.