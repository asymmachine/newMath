```lean
module

public import TauCeti.NumberTheory.GaloisRepresentation.Purity.Integral
import TauCeti.LinearAlgebra.Charpoly.Quotient
import TauCeti.RepresentationTheory.Intertwining

public section

open Polynomial

namespace Representation

variable {E G V U W κ : Type*} [Field E] [Algebra ℚ E] [Group G]
  [AddCommGroup V] [Module E V] [FiniteDimensional E V]
  [AddCommGroup U] [Module E U] [FiniteDimensional E U]
  [AddCommGroup W] [Module E W] [FiniteDimensional E W]
  {ρ : Representation E G V} {τ : Representation E G U} {σ : Representation E G W}
  {I : κ → Subgroup G} {F : κ → G} {T : Set κ}

/-- A quotient `σ` of a subrepresentation `τ` of `ρ` inherits integral Frobenius
polynomials if the polynomials of `σ` are rational. No rationality is required of `τ`. -/
theorem HasIntegralCharpolyOutside.of_subquotient (hρ : ρ.HasIntegralCharpolyOutside I F T)
    (i : IntertwiningMap τ ρ) (hi : Function.Injective i)
    (π : IntertwiningMap τ σ) (hπ : Function.Surjective π)
    (hrat : ∀ v ∉ T, (σ (F v)).charpoly ∈ lifts (algebraMap ℚ E)) :
    σ.HasIntegralCharpolyOutside I F T := by
  have hτ : τ.IsUnramifiedOutside I T := hρ.isUnramifiedOutside.of_injective i hi
  refine hρ.of_charpoly_dvd (hτ.of_surjective π hπ) hrat ?_
  intro v _
  have hquot : (σ (F v)).charpoly ∣ (τ (F v)).charpoly :=
    LinearMap.charpoly_dvd_of_surjective_of_comp_eq_comp _ _ π.toLinearMap hπ
      (π.isIntertwining' (F v))
  have hsub : (τ (F v)).charpoly ∣ (ρ (F v)).charpoly :=
    LinearMap.charpoly_dvd_of_injective_of_comp_eq_comp _ _ i.toLinearMap hi
      (i.isIntertwining' (F v))
  exact dvd_trans hquot hsub

end Representation
```

The two divisibilities compose **in `E[X]`**. Thus `Representation.HasIntegralCharpolyOutside.of_charpoly_dvd` from `pr55014.diff` is applied just once, to `σ` and `ρ`. The `LinearMap` calls follow the argument order in that diff; the inertia steps use `Representation.IsUnramifiedOutside.of_injective` and `Representation.IsUnramifiedOutside.of_surjective` from `PurityOperations.lean`. This is a downstream candidate, not a claim of Lean elaboration.

**Example preventing iteration of the integrality wrappers.** Add a trivial real line to the \(\sqrt2,-\sqrt2\) example at the end of `PurityOperations.lean`. Take one place, \(T=\varnothing\), trivial inertia, and Frobenius the generator of `Multiplicative ℤ`. Let the generator act on \(\mathbb R^3\) by \(\operatorname{diag}(1,\sqrt2,-\sqrt2)\); this defines a group action since the matrix is invertible. Take \(U=\langle e_1,e_2\rangle\) and \(W=U/\langle e_2\rangle\). Both subspaces are stable under the matrix and its inverse, so inclusion and quotient give the required intertwiners. The inclusion is proper and the quotient has nonzero kernel.

The generator polynomials are
\[
\chi_V=(X-1)(X^2-2),\qquad
\chi_U=(X-1)(X-\sqrt2),\qquad
\chi_W=X-1.
\]
The ambient polynomial is integral and inertia is trivial. But the constant coefficient of \(\chi_U\) is \(\sqrt2\), so \(\chi_U\) cannot be the image of a rational polynomial. Along this presentation, the integrality wrapper `.of_injective` therefore fails at its rationality hypothesis. The two-stage lemma instead uses the rational lift \(X-1\) for \(W\), without asking for a lift for \(U\).