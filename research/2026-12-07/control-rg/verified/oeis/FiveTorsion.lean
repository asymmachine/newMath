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
namespace ElevenModel.FiveTorsion

open WeierstrassCurve.Affine

variable {K : Type*} [Field K]

def P (h : (11 : K) ≠ 0) : (model K).toAffine.Point :=
  .some 0 0 ((model_nonsingular h 0 0).2 (by ring))

def P1m1 (h : (11 : K) ≠ 0) : (model K).toAffine.Point :=
  .some 1 (-1) ((model_nonsingular h 1 (-1)).2 (by ring))

def P10 (h : (11 : K) ≠ 0) : (model K).toAffine.Point :=
  .some 1 0 ((model_nonsingular h 1 0).2 (by ring))

def P0m1 (h : (11 : K) ≠ 0) : (model K).toAffine.Point :=
  .some 0 (-1) ((model_nonsingular h 0 (-1)).2 (by ring))

theorem P_ne_zero (h : (11 : K) ≠ 0) : P h ≠ 0 := by
  unfold P
  intro he
  cases he

private theorem negY00 : (model K).toAffine.negY 0 0 = (-1 : K) := by
  simp [negY, WeierstrassCurve.toAffine, model]

section GroupLaw

variable [DecidableEq K]

/-- Tangent at `(0,0)`: slope `0`, sum `(1,-1)`. -/
theorem P_add_P (h : (11 : K) ≠ 0) : P h + P h = P1m1 h := by
  have hy : (0 : K) ≠ (model K).toAffine.negY 0 0 := by
    simpa only [negY00] using
      (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0)).symm
  have hs : (model K).toAffine.slope 0 0 0 0 = 0 := by
    rw [slope_of_Y_ne (W := (model K).toAffine) rfl hy] <;>
      simp [negY, WeierstrassCurve.toAffine, model]
  unfold P P1m1
  -- Eliminate the nonsingularity proofs before rewriting the slope.
  rw [Point.add_self_of_Y_ne hy, Point.some.injEq, hs]
  constructor <;>
    simp only [addY, negAddY, addX, negY, WeierstrassCurve.toAffine, model] <;>
    ring

/-- Secant from `(1,-1)` to `(0,0)`: slope `-1`, sum `(1,0)`. -/
theorem P1m1_add_P (h : (11 : K) ≠ 0) : P1m1 h + P h = P10 h := by
  have hx : (1 : K) ≠ 0 := one_ne_zero
  have hs : (model K).toAffine.slope 1 0 (-1) 0 = -1 := by
    rw [slope_of_X_ne (W := (model K).toAffine) hx] <;> simp
  unfold P1m1 P P10
  rw [Point.add_of_X_ne (W := (model K).toAffine) hx, Point.some.injEq, hs]
  constructor <;>
    simp only [addY, negAddY, addX, negY, WeierstrassCurve.toAffine, model] <;>
    ring

/-- Secant from `(1,0)` to `(0,0)`: slope `0`, sum `(0,-1)`. -/
theorem P10_add_P (h : (11 : K) ≠ 0) : P10 h + P h = P0m1 h := by
  have hx : (1 : K) ≠ 0 := one_ne_zero
  have hs : (model K).toAffine.slope 1 0 0 0 = 0 := by
    rw [slope_of_X_ne (W := (model K).toAffine) hx] <;> simp
  unfold P10 P P0m1
  rw [Point.add_of_X_ne (W := (model K).toAffine) hx, Point.some.injEq, hs]
  constructor <;>
    simp only [addY, negAddY, addX, negY, WeierstrassCurve.toAffine, model] <;>
    ring

/-- Vertical line: `(0,-1) + (0,0)` is the point at infinity. -/
theorem P0m1_add_P (h : (11 : K) ≠ 0) : P0m1 h + P h = 0 := by
  unfold P0m1 P
  exact Point.add_of_Y_eq (W := (model K).toAffine) rfl (negY00 (K := K)).symm

theorem two_nsmul_P (h : (11 : K) ≠ 0) : (2 : ℕ) • P h = P1m1 h := by
  simpa only [two_nsmul] using P_add_P h

theorem three_nsmul_P (h : (11 : K) ≠ 0) : (3 : ℕ) • P h = P10 h := by
  calc
    (3 : ℕ) • P h = (2 : ℕ) • P h + P h := succ_nsmul _ _
    _ = P10 h := by rw [two_nsmul_P, P1m1_add_P]

theorem four_nsmul_P (h : (11 : K) ≠ 0) : (4 : ℕ) • P h = P0m1 h := by
  calc
    (4 : ℕ) • P h = (3 : ℕ) • P h + P h := succ_nsmul _ _
    _ = P0m1 h := by rw [three_nsmul_P, P10_add_P]

theorem five_nsmul_P (h : (11 : K) ≠ 0) : (5 : ℕ) • P h = 0 := by
  calc
    (5 : ℕ) • P h = (4 : ℕ) • P h + P h := succ_nsmul _ _
    _ = 0 := by rw [four_nsmul_P, P0m1_add_P]

theorem addOrderOf_P (h : (11 : K) ≠ 0) : addOrderOf (P h) = 5 := by
  have crit (n : ℕ) : addOrderOf (P h) ∣ n ↔ n • P h = 0 := by
    apply addOrderOf_dvd_iff_nsmul_eq_zero
  have hd := (crit 5).2 (five_nsmul_P h)
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd with h1 | h5
  · have hz : (1 : ℕ) • P h = 0 := (crit 1).1 (by simp [h1])
    exact (P_ne_zero h (by simpa only [one_nsmul] using hz)).elim
  · exact h5

end GroupLaw

/-- The affine solution count plus the point at infinity is divisible by five. -/
theorem five_dvd_solution_count [Finite K] (h : (11 : K) ≠ 0) :
    5 ∣ Nat.card (Solution K) + 1 := by
  classical
  let e := pointsEquiv h
  letI : Fintype (Solution K) := Fintype.ofFinite _
  letI : Fintype (model K).toAffine.Point := Fintype.ofEquiv _ e
  have hd : addOrderOf (P h) ∣ Nat.card (model K).toAffine.Point := by
    first
    | exact addOrderOf_dvd_natCard (P h)
    | simpa only [Nat.card_eq_fintype_card] using (addOrderOf_dvd_card (P h))
  rw [addOrderOf_P h, ← Nat.card_congr e] at hd
  simpa only [Nat.card_eq_fintype_card, Fintype.card_option, Nat.add_comm] using hd

theorem five_dvd_goodPrime_count {p : ℕ} [Fact p.Prime] (hp : p ≠ 11) :
    5 ∣ Nat.card (Solution (ZMod p)) + 1 := by
  letI : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  exact five_dvd_solution_count (K := ZMod p) (eleven_ne_zero_mod hp)

end ElevenModel.FiveTorsion

#print axioms ElevenModel.FiveTorsion.addOrderOf_P
#print axioms ElevenModel.FiveTorsion.five_dvd_goodPrime_count