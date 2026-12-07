import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.GaussLemma

open Polynomial
namespace GeneralMonicFactorResearch

variable {R K E : Type*} [CommRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] [IsIntegrallyClosed R]

/-- Integrally closed bases need no UFD or principal-ideal assumption for monic factor descent. -/
theorem monic_factor_lift {P : R[X]} {Q : K[X]}
    (hP : P.Monic) (hQ : Q.Monic) (hd : Q ∣ P.map (algebraMap R K)) :
    ∃ S : R[X], S.Monic ∧ S.map (algebraMap R K) = Q := by
  obtain ⟨S, hS⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K hP hd
  have hSQ : S.map (algebraMap R K) = Q := by
    simpa only [hQ.leadingCoeff, C_1, mul_one] using hS
  refine ⟨S, ?_, hSQ⟩
  exact monic_of_injective (IsFractionRing.injective R K) (hSQ.symm ▸ hQ)

variable [Field E] [Algebra K E] [Algebra R E] [IsScalarTower R K E]

theorem extension_monic_factor_lift {P : R[X]} {D : E[X]}
    (hP : P.Monic) (hD : D.Monic)
    (hfield : D ∈ lifts (algebraMap K E))
    (hd : D ∣ P.map (algebraMap R E)) : D ∈ lifts (algebraMap R E) := by
  obtain ⟨Q, rfl⟩ := (mem_lifts _).mp hfield
  have hQ : Q.Monic := monic_of_injective (algebraMap K E).injective hD
  have hdiv : Q ∣ P.map (algebraMap R K) := by
    apply (map_dvd_map' (algebraMap K E)).mp
    simpa only [map_map, ← IsScalarTower.algebraMap_eq R K E] using hd
  obtain ⟨S, _, hSQ⟩ := monic_factor_lift hP hQ hdiv
  refine (mem_lifts _).mpr ⟨S, ?_⟩
  rw [IsScalarTower.algebraMap_eq R K E, ← map_map, hSQ]

#print axioms monic_factor_lift
#print axioms extension_monic_factor_lift
end GeneralMonicFactorResearch
