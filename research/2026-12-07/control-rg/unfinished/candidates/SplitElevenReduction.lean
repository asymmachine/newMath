import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import Mathlib.Tactic

namespace ElevenModel

def model (R : Type*) [CommRing R] : WeierstrassCurve R where
  a₁ := 0
  a₂ := -1
  a₃ := 1
  a₄ := 0
  a₆ := 0

/-- In particular, `model (ZMod p)` is the reduction of the integral model. -/
theorem integral_baseChange (R : Type*) [CommRing R] :
    (model ℤ).baseChange R = model R := by
  change (model ℤ).map (algebraMap ℤ R) = model R
  ext <;> simp [WeierstrassCurve.map, model]

theorem model_c₄ (R : Type*) [CommRing R] :
    (model R).c₄ = (16 : R) := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, model] <;> ring

theorem model_Δ (R : Type*) [CommRing R] :
    (model R).Δ = -(11 : R) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, model] <;> ring

theorem model_equation {R : Type*} [CommRing R] (x y : R) :
    (model R).toAffine.Equation x y ↔ y ^ 2 + y = x ^ 3 - x ^ 2 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [WeierstrassCurve.toAffine, model, sub_eq_add_neg]

theorem model_Δ_ne_zero {K : Type*} [Field K] (h11 : (11 : K) ≠ 0) :
    (model K).Δ ≠ 0 := by
  rw [model_Δ]
  exact neg_ne_zero.mpr h11

theorem isElliptic_of_eleven_ne_zero {K : Type*} [Field K]
    (h11 : (11 : K) ≠ 0) : (model K).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (model_Δ_ne_zero h11)⟩

theorem model_nonsingular {K : Type*} [Field K] (h11 : (11 : K) ≠ 0)
    (x y : K) :
    (model K).toAffine.Nonsingular x y ↔ y ^ 2 + y = x ^ 3 - x ^ 2 := by
  letI : (model K).IsElliptic := isElliptic_of_eleven_ne_zero h11
  exact (WeierstrassCurve.Affine.equation_iff_nonsingular
    (W := (model K).toAffine) (x := x) (y := y)).symm.trans
      (model_equation x y)

abbrev E : WeierstrassCurve ℚ := model ℚ

instance instIsEllipticE : E.IsElliptic :=
  isElliptic_of_eleven_ne_zero (K := ℚ) (by norm_num)

example : AddCommGroup E.toAffine.Point := inferInstance

/-- Coordinate pairs as they occur in an affine point count. -/
abbrev Solution (K : Type*) [Field K] :=
  {xy : K × K // xy.2 ^ 2 + xy.2 = xy.1 ^ 3 - xy.1 ^ 2}

/-- Add infinity to the raw affine solutions to obtain Mathlib's points. -/
def pointsEquiv {K : Type*} [Field K] (h11 : (11 : K) ≠ 0) :
    Option (Solution K) ≃ (model K).toAffine.Point where
  toFun
    | none => .zero
    | some s => .some s.val.1 s.val.2 ((model_nonsingular h11 s.val.1 s.val.2).mpr s.property)
  invFun P := by
    cases P with
    | zero => exact none
    | some x y h => exact some ⟨(x, y), (model_nonsingular h11 x y).mp h⟩
  left_inv s := by cases s <;> rfl
  right_inv P := by cases P <;> rfl

theorem eleven_ne_zero_mod {p : ℕ} [Fact p.Prime] (hp : p ≠ 11) :
    (11 : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ 11 := (CharP.cast_eq_zero_iff (ZMod p) p 11).mp h
  rcases (Nat.dvd_prime (by decide : Nat.Prime 11)).mp hd with h1 | heq
  · exact (Fact.out : Nat.Prime p).ne_one h1
  · exact hp heq

def goodPrimePoints {p : ℕ} [Fact p.Prime] (hp : p ≠ 11) :
    Option (Solution (ZMod p)) ≃ (model (ZMod p)).toAffine.Point :=
  pointsEquiv (eleven_ne_zero_mod hp)

end ElevenModel

#print axioms ElevenModel.goodPrimePoints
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