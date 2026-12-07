The polynomial conclusion of `Representation.HasIntegralCharpolyOutside.of_charpoly_dvd` is **membership in the image of** \(\mathbb Z[X]\to E[X]\), not just integrality of the coefficients over \(\mathbb Z\). The distinction matters: the latter property does not require rationality.

### Standalone Lean candidate

The file separates the integer-lift theorem over \(\mathbb Q\), the divisibility equivalence over the tower, and the `lifts` statement used by the PR. It is a candidate for Mathlib v4.33.1; I have no compilation log. I use `import Mathlib` to avoid making an untested claim about a minimal import set. The two targeted Mathlib imports in the diff are `Mathlib.Algebra.GCDMonoid.IntegrallyClosed` and `Mathlib.RingTheory.Polynomial.GaussLemma`.

```lean
import Mathlib

open Polynomial

namespace PR55014

theorem rat_monic_factor {P : ℤ[X]} {Q : ℚ[X]}
    (hP : P.Monic) (hQ : Q.Monic) (hd : Q ∣ P.map (algebraMap ℤ ℚ)) :
    ∃ S : ℤ[X], S.Monic ∧ S.map (algebraMap ℤ ℚ) = Q := by
  obtain ⟨S, hS⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hP hd
  have hSQ : S.map (algebraMap ℤ ℚ) = Q := by
    simpa only [hQ.leadingCoeff, C_1, mul_one] using hS
  refine ⟨S, ?_, hSQ⟩
  exact monic_of_injective (IsFractionRing.injective ℤ ℚ) (hSQ.symm ▸ hQ)

theorem dvd_tower_iff {E : Type*} [Field E] [Algebra ℚ E]
    (Q : ℚ[X]) (P : ℤ[X]) :
    Q.map (algebraMap ℚ E) ∣ P.map (algebraMap ℤ E) ↔
      Q ∣ P.map (algebraMap ℤ ℚ) := by
  have ht : (P.map (algebraMap ℤ ℚ)).map (algebraMap ℚ E) =
      P.map (algebraMap ℤ E) := by
    rw [map_map, ← IsScalarTower.algebraMap_eq ℤ ℚ E]
  rw [← ht]
  exact map_dvd_map' (algebraMap ℚ E)

theorem int_lifts_of_rat_monic_factor {E : Type*} [Field E] [Algebra ℚ E]
    {P : ℤ[X]} {D : E[X]} (hP : P.Monic) (hD : D.Monic)
    (hrat : D ∈ lifts (algebraMap ℚ E))
    (hd : D ∣ P.map (algebraMap ℤ E)) :
    D ∈ lifts (algebraMap ℤ E) := by
  obtain ⟨Q, rfl⟩ := (mem_lifts _).mp hrat
  have hQ : Q.Monic := monic_of_injective (algebraMap ℚ E).injective hD
  obtain ⟨S, _, hSQ⟩ := rat_monic_factor hP hQ ((dvd_tower_iff (E := E) Q P).mp hd)
  refine (mem_lifts _).mpr ⟨S, ?_⟩
  rw [IsScalarTower.algebraMap_eq ℤ ℚ E, ← map_map, hSQ]

end PR55014
```

### Proof audit against the diff

Write \(i:\mathbb Z\to\mathbb Q\), \(j:\mathbb Q\to E\), \(k:\mathbb Z\to E\) for the algebra maps.

* **Inputs at one place.** In the diff, `h.exists_monic_map_eq hv` supplies \(P\) monic with \(P.map(k)=(\rho(Fv)).charpoly\). Taking \(D=(\sigma(Fv)).charpoly\), `charpoly_monic` supplies `hD`. `Polynomial.mem_lifts` supplies precisely a \(Q:\mathbb Q[X]\) with \(Q.map(j)=D\); it does not supply an integer polynomial. Substitution by `rfl` exposes this map to `Polynomial.monic_of_injective`.
* **Descent of divisibility.** `Polynomial.map_map` composes the two coefficient maps in the order \(j\circ i\); `IsScalarTower.algebraMap_eq ℤ ℚ E` identifies \(k\) with that composite. After the rewrite by `← ht`, both sides of the divisibility *over \(E\)* are maps along \(j\). The `.mp` direction of `Polynomial.map_dvd_map'` now reflects divisibility to \(\mathbb Q[X]\). Neither monicity assumption is needed for `dvd_tower_iff`. This reflection should not be attributed just to injectivity of an arbitrary ring map: for example the constant \(2\) divides \(1\) after mapping to \(\mathbb Q[X]\), but not in \(\mathbb Z[X]\).
* **Removal of the scalar.** `IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hP hd` supplies the integer witness with a factor `C Q.leadingCoeff` multiplying its image. It is `hQ`, not `hP`, that reduces this scalar to `1`. The resulting map equality is already enough for the diff. The standalone base theorem also reflects monicity to the witness \(S\). Finally the tower identity gives \(S.map(k)=(S.map(i)).map(j)=D\).

There is even an actual factorization over \(\mathbb Z\): write \(P.map(i)=QH\). Both sides are monic and \(Q\) is monic, so comparison of leading coefficients gives \(H\) monic. Apply `rat_monic_factor` to \(H\) as well, obtaining an integer lift \(U\). Then \(P=SU\) by coefficientwise injectivity of \(i\). The PR needs only the lift of \(Q\), not this second application.

No algebraic closedness, algebraicity, or finite degree of \(E/\mathbb Q\) is assumed. The unramifiedness hypothesis in the representation theorem provides the other component of `HasIntegralCharpolyOutside`; it plays no role in the polynomial implication.

### Alternate proof by integral coefficients

One can avoid **reflecting divisibility** altogether. Let \(D=Q.map(j)\), and take a splitting field \(L\) over \(E\) of \(P.map(k)\). Divisibility maps *forward* to \(L[X]\), so the monic \(D\) there is a product \(\prod_{s=1}^{d}(X-\alpha_s)\), with roots counted with multiplicity. Each \(\alpha_s\) satisfies the original monic integer polynomial \(P\), hence is integral over \(\mathbb Z\).

The coefficient of \(X^{d-t}\) is \((-1)^t e_t(\alpha_1,\ldots,\alpha_d)\), hence is integral over \(\mathbb Z\). Indeed, the ring \(\mathbb Z[\alpha_1,\ldots,\alpha_d]\) is finite as a \(\mathbb Z\)-module: reduce powers of each generator using its monic equation. It is torsion-free inside \(L\), hence finite free over \(\mathbb Z\). Multiplication by any of its elements satisfies its monic integer characteristic polynomial; applying that identity to \(1\) proves the claimed integrality.

Now take a coefficient \(c\) of \(Q\). Its image in \(L\) is the corresponding coefficient just proved integral. A monic integer equation for that image holds for \(c\) in \(\mathbb Q\) as well, by injectivity of \(\mathbb Q\to L\). Write \(c=a/b\) in lowest terms with \(b>0\). Clearing denominators in a monic equation of degree \(m\) gives \(b\mid a^m\), whence \(b=1\). Thus every coefficient of \(Q\) is an integer, and using those integers as coefficients gives \(S\). This last step is **\(\mathbb Z\) integrally closed in \(\mathbb Q\)**, not a claim that integral elements of \(L\) are integers.

This is a mathematical alternate proof, not a second claimed Lean implementation. It replaces `map_dvd_map'` and the factor-lifting theorem with splitting, the elementary symmetric coefficient formula, and coefficientwise integral descent. It requires no stronger hypothesis on \(E\), but needs more machinery than the extracted Lean proof.

### Exact failures when hypotheses are removed

| Hypothesis removed | Factorization | Obstruction |
|---|---|---|
| Rationality of \(D\) | \(X^2-2=(X-\sqrt2)(X+\sqrt2)\) in \(\mathbb Q(\sqrt2)[X]\) | \(D=X-\sqrt2\) is monic and its root is integral, but its constant coefficient is not rational. Indeed, \(a^2=2b^2\) for a reduced fraction \(a/b=\sqrt2\) would force first \(a\), then \(b\), even. |
| Monicity of \(D\) | \(X^2-1=\bigl(\tfrac12(X-1)\bigr)\bigl(2(X+1)\bigr)\) in \(\mathbb Q[X]\) | The first factor has leading coefficient \(1/2\), so cannot lift from \(\mathbb Z[X]\), even though its only root is the integer \(1\). |
| Monicity of \(P\) | \(2X^2+X-1=(X-\tfrac12)\bigl(2(X+1)\bigr)\) in \(\mathbb Q[X]\) | The first factor is rational and monic but its constant coefficient is \(-1/2\). Even primitivity of the integer ambient polynomial does not suffice. |

The first row is the polynomial content of the two-eigenline example at the end of `PurityOperations.lean`. Selecting just one root preserves integrality of the root but loses invariance under \(\sqrt2\mapsto-\sqrt2\). Its symmetric functions are still algebraic integers; they need not be **rational** integers. The second row shows the independent problem with dropping monicity: roots do not detect a nonzero scalar multiplier at all.