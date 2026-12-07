The scalar core holds over `[CommRing K] [LinearOrder K] [IsStrictOrderedRing K]`, without division. Its two conclusions have **different sharpness**: the sign equality does not need \(x\ne0\), and with \(r<1\) and \(x\ne0\) the hypothesis \(0<t\) can be weakened to \(0\le t\). In particular, there is **no** geometric counterexample at \(t=0\) with all the other hypotheses intact.

In the supplied diff, the relevant step is `hbalance` in the private theorem `TauCeti.triangle_cap_linearForm_mul_neg`. In `TauCeti.triangle_cap_det_mul_neg`, take \(w=F-E\), \(L(v)=\det(v,w,d)\), \(x=L(C-A)\), and \(y=L(B-C)\). The chord from the first cap point to the second is \((1-r)(C-A)+t(B-C)\). The two height equations put that chord in the span of \(w,d\), both killed by \(L\). Thus the scalar coefficients are exactly \(a=1-r,\ b=t\), with no condition on the order of the external parameters. The public `TauCeti.triangle_cap_projAlong_det_mul_neg` is stated over a field, but its projection-to-height step uses `Polygon.projAlong_eq_projAlong_iff`, stated under `[Ring R]` in `RegularProjection.lean`. Neither that step nor the determinant argument mathematically requires a field.

Here is a standalone test module targeting Mathlib v4.33.1. It imports no Tau Ceti code. The product proof splits on the order of \(x\) rather than multiplying the balance by \(x\). The geometric tests use `AffineMap.lineMap` and `Matrix.det`, not postulated scalar balances. I have no compilation log for the module.

```lean
import Mathlib

namespace PR55006Test

section Scalar

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
variable {a b x y r t : K}

/-- Even the zero solution satisfies the sign equality. -/
theorem balance_sign (ha : 0 < a) (hb : 0 < b)
    (h : a * x + b * y = 0) :
    SignType.sign y = -SignType.sign x := by
  have e : b * y = -(a * x) := by linear_combination h
  simpa only [Left.sign_neg, sign_mul, sign_pos ha, sign_pos hb, one_mul]
    using congrArg SignType.sign e

theorem scalar_core (ha : 0 < a) (hb : 0 < b) (hx : x ≠ 0)
    (h : a * x + b * y = 0) :
    x * y < 0 ∧ SignType.sign y = -SignType.sign x := by
  refine ⟨?_, balance_sign ha hb h⟩
  rcases lt_trichotomy x 0 with hn | he | hp
  · have hy : 0 < y := by
      by_contra! hle
      exact (ne_of_lt (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha hn)
        (mul_nonpos_of_nonneg_of_nonpos hb.le hle))) h
    exact mul_neg_of_neg_of_pos hn hy
  · exact (hx he).elim
  · have hy : y < 0 := by
      by_contra! hle
      exact (ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos ha hp)
        (mul_nonneg hb.le hle))) h
    exact mul_neg_of_pos_of_neg hp hy

/-- Closing the t endpoint is sound: the balance itself excludes t = 0. -/
theorem cap_core (hr : r < 1) (ht : 0 ≤ t) (hx : x ≠ 0)
    (h : (1 - r) * x + t * y = 0) :
    x * y < 0 ∧ SignType.sign y = -SignType.sign x := by
  have ha : 0 < 1 - r := sub_pos.mpr hr
  have hn : t ≠ 0 := by
    intro he
    exact (mul_ne_zero ha.ne' hx) (by simpa [he] using h)
  exact scalar_core ha (lt_of_le_of_ne ht hn.symm) hx h

end Scalar

example : (3 : ℤ) * (-2) < 0 ∧
    SignType.sign (-2 : ℤ) = -SignType.sign (3 : ℤ) :=
  scalar_core (a := 2) (b := 3) (by decide) (by decide) (by decide) (by decide)

section Geometry

abbrev V3 := Fin 3 → ℚ

-- Standard coordinates: E = 0, F = e₂, d = e₃.
def side (P Q : V3) : ℚ :=
  Matrix.det (![Q - P, ![0, 1, 0], ![0, 0, 1]] : Matrix (Fin 3) (Fin 3) ℚ)

theorem side_eq (P Q : V3) : side P Q = Q 0 - P 0 := by
  simp [side, Matrix.det_fin_three]

-- The external point at s is (0,s,0); adding h • d gives (0,s,h).
def Cert (A C B : V3) (r t s₀ s₁ h₀ h₁ x y : ℚ) : Prop :=
  AffineMap.lineMap A C r = ![0, s₀, h₀] ∧
  AffineMap.lineMap C B t = ![0, s₁, h₁] ∧
  side A C = x ∧ side C B = y

private theorem certify {A C B : V3} {r t s₀ s₁ h₀ h₁ x y : ℚ}
    (hu : ∀ i : Fin 3, r * (C i - A i) + A i = ![0, s₀, h₀] i)
    (hv : ∀ i : Fin 3, t * (B i - C i) + C i = ![0, s₁, h₁] i)
    (hx : C 0 - A 0 = x) (hy : B 0 - C 0 = y) :
    Cert A C B r t s₀ s₁ h₀ h₁ x y := by
  refine ⟨?_, ?_, (side_eq A C).trans hx, (side_eq C B).trans hy⟩
  · rw [AffineMap.lineMap_apply]
    exact funext hu
  · rw [AffineMap.lineMap_apply]
    exact funext hv

-- r = 1 alone: determinants (1,0).
example : Cert ![-1,0,1] ![0,1/4,1] ![0,3/4,1]
    1 (1/2) (1/4) (1/2) 1 1 1 0 := by
  apply certify <;> decide

-- Drop only first-determinant nonvanishing: determinants (0,0).
example : Cert ![0,0,1] ![0,1/2,1] ![0,1,2]
    (1/2) (1/2) (1/4) (3/4) 1 (3/2) 0 0 := by
  apply certify <;> decide

-- t = 0 with r < 1: necessarily x = 0, but y need not vanish.
example : Cert ![0,0,1] ![0,1/2,1] ![1,1/2,1]
    (1/2) 0 (1/4) (1/2) 1 1 0 1 := by
  apply certify <;> decide

-- Allow t < 0, keeping r < 1 and x ≠ 0: both determinants positive.
example : Cert ![-1,0,1] ![1,1/2,1] ![2,1/4,1]
    (1/2) (-1) (1/4) (3/4) 1 1 2 1 := by
  apply certify <;> decide

end Geometry
end PR55006Test
```

The first witness refutes **both** conclusions at \(r=1\): \(xy=0\) and \(\operatorname{sign}y=0\ne-1\). In the second, the triangle is noncollinear in the plane of first coordinate zero. Both determinants vanish, so **only** strict negativity fails. Indeed, with positive coefficients, \(x=0\) forces \(by=0\), hence \(y=0\); a failure of the sign equality from dropping nonvanishing alone is impossible. The third witness shows precisely what else must give way at \(t=0\) if \(r<1\) is retained. The fourth shows why, despite the sound closed endpoint, one cannot delete the lower bound on \(t\).

Finally, **linear** order matters in the ring audit. If one means merely a partial order with strictly positive products of positive elements, take \(\mathbb Z[u]\) ordered coefficientwise. Nonzero polynomials with nonnegative coefficients have nonzero product with nonnegative coefficients. But \(a=b=1,\ x=u-1,\ y=1-u\) satisfy the balance and \(x\ne0\), while \(xy=-u^2+2u-1\) is not below zero. This distinguishes the linear-order assumption actually used in the module from the field assumption that is not needed.