The integral split-test polynomial in the supplied `HasSplitMultiplicativeReduction` definition is **\(16T^2-38\)**. It is only *after reduction* that it becomes \(5(T-1)(T+1)\). The two roots agree with the tangent slopes at \((8,5)\).

Minimality need not be assumed. For any integral variable change **result** \(W'=S\mathbin{\bullet}W\) (the change \(S\) itself need not be integral), the weight formulas give
\[
\Delta(W')c_4(W)^3=\Delta(W)c_4(W')^3.
\]
Here \(c_4(W)\) is a unit. In Mathlib's **multiplicative** valuation convention, \(v(c_4(W'))\le 1\), so \(v(\Delta(W'))\le v(\Delta(W))\). This proves the maximality required by `IsMinimal`, without a uniformizer calculation.

Below is an append-only Lean artifact for the **first** `ElevenModel` file. It targets the supplied Reduction API, including its chosen `integralModel` rather than silently identifying that choice with the displayed equation. **Verification status:** I have no Lean runner, external API tool, or parallel workers in this session. This is no-`sorry` proof source, not a claim of a new successful compilation.

```lean
namespace ElevenModel

open WeierstrassCurve Polynomial

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-! The special fibre, independently of the DVR packaging. -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem unique_singular11 :
    ∀ x y : ZMod 11,
      ((model (ZMod 11)).toAffine.Equation x y ∧
        ¬ (model (ZMod 11)).toAffine.Nonsingular x y) ↔
      x = 8 ∧ y = 5 := by
  simp only [WeierstrassCurve.Affine.nonsingular_iff,
    WeierstrassCurve.Affine.equation_iff]
  first
  | decide
  | intro x y
    fin_cases x <;> fin_cases y <;> decide

/-- Expansion along `(x,y) = (8+t*u,5+t*v)`. Taking `A` to be a
polynomial ring makes this a formal expansion, not just a test of
polynomial functions on the eleven-element field. -/
theorem expansion11 {A : Type*} [CommRing A] (h11 : (11 : A) = 0)
    (t u v : A) :
    (t*v + 5)^2 + (t*v + 5) - ((t*u + 8)^3 - (t*u + 8)^2) =
      t^2 * ((v-u)*(v+u)) - t^3 * u^3 := by
  linear_combination (t*v - 2*(t*u)^2 - 16*(t*u) - 38) * h11

theorem tangent_lines11 :
    (∀ u v : ZMod 11, (v-u)*(v+u) = 0 ↔ v = u ∨ v = -u) ∧
      (1 : ZMod 11) ≠ -1 := by
  constructor
  · intro u v
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · right
        linear_combination h
    · rintro (h | h) <;> rw [h] <;> ring
  · decide

/-! The literal polynomial from the Reduction API. -/

def splitTest {A : Type*} [CommRing A] (I : WeierstrassCurve A) :
    Polynomial A :=
  C I.c₄ * X^2 + C (I.a₁ * I.c₄) * X -
    C (54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄)

theorem splitTest_model (A : Type*) [CommRing A] :
    splitTest (model A) = C (16 : A) * X^2 - C 38 := by
  have hc :
      54 * (model A).b₆ - 3 * (model A).b₂ * (model A).b₄ +
        (model A).a₂ * (model A).c₄ = (38 : A) := by
    rw [model_c₄]
    simp [WeierstrassCurve.b₆, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, model] <;> ring
  rw [splitTest, hc, model_c₄]
  simp [model]

theorem splitTest_factor {A k : Type*} [CommRing A] [Field k]
    (f : A →+* k) (h11 : (11 : k) = 0) :
    (splitTest (model A)).map f =
      C (16 : k) * (X - C 1) * (X - C (-1)) := by
  have h38 : (38 : k) = 16 := by linear_combination 2 * h11
  calc
    _ = C (16 : k) * X^2 - C 38 := by simp [splitTest_model]
    _ = _ := by
      rw [h38]
      simp only [map_one, map_neg]
      ring

theorem splitTest_splits {A k : Type*} [CommRing A] [Field k]
    (f : A →+* k) (h11 : (11 : k) = 0) :
    ((splitTest (model A)).map f).Splits := by
  rw [splitTest_factor f h11]
  have hc : (C (16 : k)).Splits := by exact?
  have hp : ((X : Polynomial k) - C 1).Splits := by exact?
  have hm : ((X : Polynomial k) - C (-1)).Splits := by exact?
  have hcp : (C (16 : k) * (X - C 1)).Splits := by
    first | exact hc.mul hp | exact?
  first | exact hcp.mul hm | exact?

/-! Minimality and the actual reduction predicate. -/

section DVR

open IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

local notation "ν" => valuation K (maximalIdeal R)

private theorem displayed_integral : IsIntegral R (model K) := by
  refine ⟨⟨model R, ?_⟩⟩
  change model K = (model R).map (algebraMap R K)
  ext <;> simp [WeierstrassCurve.map, model]

/-- The choice in `integralModel` is harmless because the coefficient
map is injective. This does not use definitional equality of choices. -/
private theorem chosen_eq_displayed [IsIntegral R (model K)] :
    integralModel R (model K) = model R := by
  ext
  all_goals apply IsFractionRing.injective R K
  · simpa [model] using integralModel_a₁_eq R (model K)
  · simpa [model] using integralModel_a₂_eq R (model K)
  · simpa [model] using integralModel_a₃_eq R (model K)
  · simpa [model] using integralModel_a₄_eq R (model K)
  · simpa [model] using integralModel_a₆_eq R (model K)

set_option maxHeartbeats 2000000 in
private theorem weight_identity (S : VariableChange K) (W : WeierstrassCurve K) :
    (S • W).Δ * W.c₄^3 = W.Δ * (S • W).c₄^3 := by
  first
  | simp only [variableChange_Δ, variableChange_c₄] <;> ring <;> done
  | simp <;> ring <;> done
  | have hd : (S • W).Δ = (↑(S.u⁻¹) : K)^12 * W.Δ := by
      simp [variableChange_def, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;> ring
    have hc : (S • W).c₄ = (↑(S.u⁻¹) : K)^4 * W.c₄ := by
      simp [variableChange_def, WeierstrassCurve.c₄,
        WeierstrassCurve.b₂, WeierstrassCurve.b₄] <;> ring
    rw [hd, hc]
    ring

/-- A unit `c₄` proves minimality of an integral equation. -/
theorem minimal_of_vc4_one (W : WeierstrassCurve K) [IsIntegral R W]
    (h4 : ν W.c₄ = 1) : IsMinimal R W := by
  have bound (S : VariableChange K) [IsIntegral R (S • W)] :
      valuation_Δ_aux R (S • W) ≤ valuation_Δ_aux R W := by
    have hs : ν (S • W).c₄ ≤ 1 := by
      rw [← integralModel_c₄_eq R (S • W)]
      exact valuation_le_one _ _
    change (valuation_Δ_aux R (S • W)).val ≤ (valuation_Δ_aux R W).val
    rw [valuation_Δ_aux_eq_of_isIntegral R (S • W),
      valuation_Δ_aux_eq_of_isIntegral R W]
    calc
      _ = ν W.Δ * (ν (S • W).c₄)^3 := by
        simpa only [map_mul, map_pow, h4, one_pow, mul_one] using
          congrArg (fun z : K => ν z) (weight_identity K S W)
      _ ≤ ν W.Δ * 1^3 := by
        gcongr <;> first | exact hs | exact zero_le
      _ = _ := by simp
  refine ⟨⟨?_, ?_⟩⟩
  · simpa only [one_smul] using (inferInstance : IsIntegral R W)
  · intro S hS
    letI : IsIntegral R (S • W) := hS
    have hb := bound S
    simp only [one_smul]
    first | exact fun _ => hb | exact hb | order

theorem split_at_residue_eleven (h11 : (11 : ResidueField R) = 0) :
    HasSplitMultiplicativeReduction R (model K) := by
  letI : IsIntegral R (model K) := displayed_integral R K
  have hd : ν (model K).Δ < 1 := by
    have hz : residue R (-(11 : R)) = 0 := by simp [h11]
    have hm : -(11 : R) ∈ IsLocalRing.maximalIdeal R := by
      simpa only [residue_eq_zero_iff] using hz
    have hv : ν (algebraMap R K (-(11 : R))) < 1 :=
      (valuation_lt_one_iff_mem _ _).2 hm
    simpa only [model_Δ, map_neg, map_ofNat] using hv
  have hc : ν (model K).c₄ = 1 := by
    have h16 : (16 : ResidueField R) ≠ 0 := by
      intro hz
      apply (one_ne_zero : (1 : ResidueField R) ≠ 0)
      linear_combination 3 * h11 - 2 * hz
    have hr : residue R (16 : R) ≠ 0 := by
      simpa only [map_ofNat] using h16
    have hn : (16 : R) ∉ IsLocalRing.maximalIdeal R := by
      simpa only [ne_eq, residue_eq_zero_iff] using hr
    have hle : ν (algebraMap R K (16 : R)) ≤ 1 := valuation_le_one _ _
    have hnl : ¬ ν (algebraMap R K (16 : R)) < 1 :=
      fun h => hn ((valuation_lt_one_iff_mem _ _).1 h)
    simpa only [model_c₄, map_ofNat] using
      (le_antisymm hle (le_of_not_gt hnl))
  letI : IsMinimal R (model K) := minimal_of_vc4_one R K (model K) hc
  letI : HasMultiplicativeReduction R (model K) :=
    { toIsMinimal := inferInstance
      badReduction := hd
      multiplicativeReduction := hc }
  refine { toHasMultiplicativeReduction := inferInstance
           splitMultiplicativeReduction := ?_ }
  change ((splitTest (integralModel R (model K))).map
    (algebraMap R (ResidueField R))).Splits
  rw [chosen_eq_displayed R K]
  exact splitTest_splits _ h11

end DVR

/-! Concrete DVR. Use its `FractionRing` so no identification between
two implementations of the 11-adic field is required. -/

theorem split11 :
    HasSplitMultiplicativeReduction (PadicInt 11)
      (model (FractionRing (PadicInt 11))) := by
  apply split_at_residue_eleven
  have f : PadicInt 11 →+* ZMod 11 := by
    first | exact PadicInt.toZMod | exact PadicInt.toZMod 11 | exact?
  have hf : f (11 : PadicInt 11) = 0 := by
    calc
      _ = (11 : ZMod 11) := by simp only [map_ofNat]
      _ = 0 := by decide
  have hm : (11 : PadicInt 11) ∈ IsLocalRing.maximalIdeal (PadicInt 11) := by
    change ¬ IsUnit (11 : PadicInt 11)
    intro hu
    exact (isUnit_iff_ne_zero.mp (hu.map f)) hf
  have hr : IsLocalRing.residue (PadicInt 11) (11 : PadicInt 11) = 0 := by
    simpa only [IsLocalRing.residue_eq_zero_iff] using hm
  simpa only [map_ofNat] using hr

end ElevenModel

#print axioms ElevenModel.unique_singular11
#print axioms ElevenModel.split_at_residue_eleven
#print axioms ElevenModel.split11
```

**Boundaries.** `unique_singular11` concerns affine rational solutions, not Mathlib's group of nonsingular points. `expansion11` identifies the actual degree-two term, so the tangent-line assertion is not inferred from a point count. The packaged target is over `FractionRing (PadicInt 11)`; there is no transport here to a separately constructed localization of \(\mathbb Z\) or identification of field implementations. No conductor, Kodaira symbol, Tamagawa number, or global minimality claim is made.