Let \(R\) be an integrally closed domain, \(K\) its fraction field, and \(E\) any field extension of \(K\). Write \(i:R\to K\), \(j:K\to E\), and \(k:R\to E\), with \(k=j\circ i\). Use subscripts for polynomial base change along these maps.

**Simultaneous descent.** Let \(P\in R[X]\) be monic. If \(D\in E[X]\) is a monic divisor of \(P_E\), then
\[
D\in\operatorname{im}(K[X]\to E[X])
\quad\Longleftrightarrow\quad
\exists S,T\in R[X]\text{ monic},\qquad D=S_E,\quad P=ST.
\]
When they exist, \(S,T\) are unique. In particular, if \(P_E=DH\), then \(H=T_E\); **no field-of-definition hypothesis on the cofactor** is needed. Conversely, for a domain \(R\), the forward implication even just for *linear* \(D\), for one fixed extension \(E/K\), characterizes integral closedness.

### Proof of descent

First suppose \(P_K=QU\) with \(Q\in K[X]\) monic. The key use of the supplied source is the call
```lean
IsIntegrallyClosed.eq_map_mul_C_of_dvd K hP hd
```
where `hd : Q ∣ P.map (algebraMap R K)`. The witness equation used in `MonicFactor.lean` has the orientation
\[
S_K\cdot C(\operatorname{lc} Q)=Q.
\]
It is **monicity of \(Q\)** that removes the scalar. Thus \(S_K=Q\), and \(S\) is monic by injectivity of \(i\). Now \(U\) is monic because \(QU=P_K\) and \(Q\) are monic over a field. Applying the same argument to the divisor \(U\) gives a monic \(T\) with \(T_K=U\). Since \((ST)_K=QU=P_K\), injectivity on polynomials gives \(P=ST\).

For the tower, write \(D=Q_E\). Injectivity of \(j\) reflects monicity to \(Q\). By coherence, \(P_E=(P_K)_E\), so `Polynomial.map_dvd_map'` for \(j:K\to E\) reflects \(D\mid P_E\) to \(Q\mid P_K\). This is field-to-field divisibility reflection, **not** divisibility reflection for every injective ring map. The preceding factorization over \(R\) now gives \(S,T\), with \(S_E=(S_K)_E=D\). The reverse implication follows from the same coherence identity.

Finally \(k\) is injective as a composite, so \(S_E=D\) determines \(S\). Since \(S\) is monic and hence nonzero, \(P=ST\) determines \(T\) by cancellation in \(R[X]\). Likewise \(DH=P_E=D T_E\) implies \(H=T_E\).

### Standalone Lean candidate

The base hypotheses are `[CommRing R] [IsDomain R] [IsIntegrallyClosed R]` and `[Field K] [Algebra R K] [IsFractionRing R K]`. In the tower it matters to supply **both** `[Algebra R E]` and `[IsScalarTower R K E]`: the conclusion uses the chosen direct algebra map, and the tower instance identifies it with the composite. Injectivity of \(i\) comes from `IsFractionRing.injective R K`, and that of \(j\) from `(algebraMap K E).injective`. The divisibility equivalence itself does not need the fraction-ring or integral-closedness assumptions.

This candidate uses the two imports and the factor-lifting call from the supplied `MonicFactor.lean`; I have no compilation log for the generalized file.

```lean
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.GaussLemma

open Polynomial

namespace TauCetiMonic

section Base

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] [IsIntegrallyClosed R]

theorem monic_factor {P : R[X]} {Q : K[X]}
    (hP : P.Monic) (hQ : Q.Monic) (hd : Q ∣ P.map (algebraMap R K)) :
    ∃ S : R[X], S.Monic ∧ S.map (algebraMap R K) = Q := by
  classical
  obtain ⟨S, hS⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K hP hd
  have hSQ : S.map (algebraMap R K) = Q := by
    simpa only [hQ.leadingCoeff, C_1, mul_one] using hS
  refine ⟨S, ?_, hSQ⟩
  exact monic_of_injective (IsFractionRing.injective R K) (hSQ.symm ▸ hQ)

/-- Descend the specified product, identifying the lift of each factor. -/
theorem monic_product {P : R[X]} {Q U : K[X]}
    (hP : P.Monic) (hQ : Q.Monic)
    (heq : P.map (algebraMap R K) = Q * U) :
    ∃ S T : R[X], S.Monic ∧ T.Monic ∧
      S.map (algebraMap R K) = Q ∧ T.map (algebraMap R K) = U ∧
      P = S * T := by
  classical
  have hU : U.Monic :=
    hQ.of_mul_monic_left (heq ▸ hP.map (algebraMap R K))
  have hdQ : Q ∣ P.map (algebraMap R K) := ⟨U, heq⟩
  have hdU : U ∣ P.map (algebraMap R K) :=
    ⟨Q, by simpa [mul_comm] using heq⟩
  obtain ⟨S, hS, hSQ⟩ := monic_factor hP hQ hdQ
  obtain ⟨T, hT, hTU⟩ := monic_factor hP hU hdU
  refine ⟨S, T, hS, hT, hSQ, hTU, ?_⟩
  apply Polynomial.map_injective (algebraMap R K) (IsFractionRing.injective R K)
  calc
    P.map (algebraMap R K) = Q * U := heq
    _ = (S * T).map (algebraMap R K) := by
      rw [Polynomial.map_mul, hSQ, hTU]

theorem monic_factorization {P : R[X]} {Q : K[X]}
    (hP : P.Monic) (hQ : Q.Monic) (hd : Q ∣ P.map (algebraMap R K)) :
    ∃ S T : R[X], S.Monic ∧ T.Monic ∧
      S.map (algebraMap R K) = Q ∧ P = S * T := by
  obtain ⟨U, heq⟩ := hd
  obtain ⟨S, T, hS, hT, hSQ, _, hST⟩ := monic_product hP hQ heq
  exact ⟨S, T, hS, hT, hSQ, hST⟩

end Base

section Tower

variable {R K E : Type*} [CommRing R] [Field K] [Field E]
    [Algebra R K] [Algebra K E] [Algebra R E] [IsScalarTower R K E]

theorem dvd_tower_iff (Q : K[X]) (P : R[X]) :
    Q.map (algebraMap K E) ∣ P.map (algebraMap R E) ↔
      Q ∣ P.map (algebraMap R K) := by
  classical
  have ht : (P.map (algebraMap R K)).map (algebraMap K E) =
      P.map (algebraMap R E) := by
    rw [map_map, ← IsScalarTower.algebraMap_eq R K E]
  rw [← ht]
  exact map_dvd_map' (algebraMap K E)

variable [IsDomain R] [IsFractionRing R K] [IsIntegrallyClosed R]

theorem tower_factorization {P : R[X]} {D : E[X]}
    (hP : P.Monic) (hD : D.Monic)
    (hK : D ∈ lifts (algebraMap K E))
    (hd : D ∣ P.map (algebraMap R E)) :
    ∃ S T : R[X], S.Monic ∧ T.Monic ∧
      S.map (algebraMap R E) = D ∧ P = S * T := by
  classical
  obtain ⟨Q, rfl⟩ := (mem_lifts _).mp hK
  have hQ : Q.Monic := monic_of_injective (algebraMap K E).injective hD
  have hdQ : Q ∣ P.map (algebraMap R K) :=
    (dvd_tower_iff (E := E) Q P).mp hd
  obtain ⟨S, T, hS, hT, hSQ, hST⟩ := monic_factorization hP hQ hdQ
  refine ⟨S, T, hS, hT, ?_, hST⟩
  rw [IsScalarTower.algebraMap_eq R K E, ← map_map, hSQ]

theorem tower_lifts {P : R[X]} {D : E[X]}
    (hP : P.Monic) (hD : D.Monic)
    (hK : D ∈ lifts (algebraMap K E))
    (hd : D ∣ P.map (algebraMap R E)) :
    D ∈ lifts (algebraMap R E) := by
  obtain ⟨S, T, hS, hT, hSD, hST⟩ :=
    tower_factorization (K := K) hP hD hK hd
  exact (mem_lifts _).mpr ⟨S, hSD⟩

end Tower

end TauCetiMonic
```

### Sharpness: linear factors detect integral closedness

Drop the assumption that \(R\) is integrally closed. Suppose only that for every monic \(P\in R[X]\), each monic **linear** divisor of \(P_E\) defined over \(K\) lifts to \(R[X]\). Let \(a\in K\) be integral over \(R\), and choose a monic equation \(P_K(a)=0\). Then \(X-a\mid P_K\), so \(D=X-j(a)\mid P_E\). By the supposed lifting property, \(D=S_E\) for some \(S\in R[X]\). Comparing constant terms gives
\[
j(i(S(0)))=-j(a).
\]
Injectivity of \(j\) gives \(a=i(-S(0))\). Thus every element of \(K\) integral over \(R\) belongs to \(i(R)\), proving the characterization. Neither this argument nor the descent proof requires principal ideals, unique factorization, or freeness of finite torsion-free modules.

**Exact failure.** Take \(t\) indeterminate,
\[
R=\mathbb Q[t^2,t^3]\subset K=\mathbb Q(t),\qquad E=K.
\]
This is the fraction field: \(t=t^3/t^2\in\operatorname{Frac}(R)\), and the reverse inclusion \(\operatorname{Frac}(R)\subseteq\mathbb Q(t)\) follows from \(R\subseteq\mathbb Q[t]\). Every monomial in \(t^2,t^3\) has exponent \(2m+3n\) for \(m,n\ge0\), never \(1\). Hence every element of \(R\) has zero coefficient of \(t^1\), and \(t\notin R\). Yet \(t\) is integral over \(R\), witnessed by the monic polynomial \(P=X^2-t^2\in R[X]\). Its factorization
\[
P_K=(X-t)(X+t)
\]
has a monic \(K\)-defined divisor \(X-t\) that cannot lift: its constant coefficient is \(-t\notin R\). All the fraction-field, injectivity, and tower assumptions hold here; it is integral closedness alone that fails.