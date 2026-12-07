The rational curve is \( [0,-1,1,0,0] \), Cremona **11a3** (not 11a1). In the file below, `ElevenModel.E : WeierstrassCurve ℚ` is the curve, `ElevenModel.instIsEllipticE : ElevenModel.E.IsElliptic` is its ellipticity instance, and `ElevenModel.E.toAffine.Point` is its point type.

The counting bridge is `goodPrimePoints`: for prime \(p\ne11\), it gives an equivalence from `Option` of the affine solutions over `ZMod p` to Mathlib’s point type. Thus `none` accounts for the one point at infinity; no conductor theorem is needed.

```lean
import Mathlib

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
    | some s => .some ((model_nonsingular h11 s.val.1 s.val.2).mpr s.property)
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
```

The invariant computation uses no division: \(b_2=-4,\ b_4=0,\ b_6=1,\ b_8=-1\), so \(c_4=16\) and \(\Delta=16-27=-11\). In particular the nonsingularity argument includes characteristics \(2\) and \(3\).

The file contains no `sorry`. I could not run Lean in this interface; the compilation check against your Mathlib checkout is `lake env lean ElevenModel.lean`.