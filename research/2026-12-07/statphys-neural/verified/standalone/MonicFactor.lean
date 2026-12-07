import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.GaussLemma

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

/-- Both factors of a rational monic factorization descend together to integers. -/
theorem rat_monic_factorization {P : ℤ[X]} {Q : ℚ[X]}
    (hP : P.Monic) (hQ : Q.Monic) (hd : Q ∣ P.map (algebraMap ℤ ℚ)) :
    ∃ S T : ℤ[X], S.Monic ∧ T.Monic ∧
      S.map (algebraMap ℤ ℚ) = Q ∧ P = S * T := by
  obtain ⟨U, hUeq⟩ := hd
  have hU : U.Monic := hQ.of_mul_monic_left (hUeq ▸ hP.map (algebraMap ℤ ℚ))
  have hUd : U ∣ P.map (algebraMap ℤ ℚ) := ⟨Q, by simpa [mul_comm] using hUeq⟩
  obtain ⟨S, hS, hSQ⟩ := rat_monic_factor hP hQ ⟨U, hUeq⟩
  obtain ⟨T, hT, hTU⟩ := rat_monic_factor hP hU hUd
  refine ⟨S, T, hS, hT, hSQ, ?_⟩
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (IsFractionRing.injective ℤ ℚ)
  rw [Polynomial.map_mul, hSQ, hTU]
  exact hUeq

end PR55014
#print axioms PR55014.int_lifts_of_rat_monic_factor
#print axioms PR55014.rat_monic_factorization
