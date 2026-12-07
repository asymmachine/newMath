Let \(g=3x^2-2x\) and \(h=-2y-1\). Completing the square eliminates \(y\) without division:
\[
p:=4f+h^2=4x^3-4x^2+1.
\]
To find a multiplier \(A\) with \(Ap\equiv 11\pmod g\), interpolate at the two roots of \(g\) over \(\mathbb Q\). Since \(p(0)=1\) and \(p(2/3)=11/27\), take \(A=11+24x\). Direct multiplication gives
\[
Ap-11=(32x^2+4x-12)g.
\]
Thus the **integral Bézout certificate** is
\[
\boxed{11=4A f+(12-4x-32x^2)g+(Ah)h.}
\]
Only the discovery used \(\mathbb Q\); the identity holds in every commutative ring, including in characteristics \(2\) and \(3\). The constant is sharp: at \((x,y)=(-3,5)\), the generators evaluate to \((-66,33,-11)\), so every integer constant in the ideal is divisible by \(11\).

The Lean file gives both the `Ideal.span` statement and a direct `linear_combination` proof. The API bridge accounts for mathlib’s opposite sign convention: its affine equation is \(-f=0\), and its discriminant is \(-11\). The API names are from the supplied source; I could not run Lean or query a live checkout here.

```lean
import Mathlib

namespace Cubic11

variable {R : Type*} [CommRing R]

def f (x y : R) : R := x ^ 3 - x ^ 2 - y ^ 2 - y
def fx (x : R) : R := 3 * x ^ 2 - 2 * x
def fy (y : R) : R := -2 * y - 1

theorem bezout (x y : R) :
    (11 : R) =
      (4 * (11 + 24 * x)) * f x y +
      (12 - 4 * x - 32 * x ^ 2) * fx x +
      ((11 + 24 * x) * fy y) * fy y := by
  unfold f fx fy
  ring

/-- In particular, take `R = MvPolynomial (Fin 2) ℤ` and its two variables. -/
theorem eleven_mem_span (x y : R) :
    (11 : R) ∈ Ideal.span ({f x y, fx x, fy y} : Set R) := by
  let I : Ideal R := Ideal.span ({f x y, fx x, fy y} : Set R)
  change (11 : R) ∈ I
  have hf : f x y ∈ I := Ideal.subset_span (by simp)
  have hx : fx x ∈ I := Ideal.subset_span (by simp)
  have hy : fy y ∈ I := Ideal.subset_span (by simp)
  rw [bezout x y]
  exact I.add_mem
    (I.add_mem (I.mul_mem_left _ hf) (I.mul_mem_left _ hx))
    (I.mul_mem_left _ hy)

/-- Stronger than the field statement: `11` need not even be a unit. -/
theorem no_common_zero (h11 : (11 : R) ≠ 0) :
    ¬ ∃ x y : R,
      x ^ 3 - x ^ 2 - y ^ 2 - y = 0 ∧
      3 * x ^ 2 - 2 * x = 0 ∧
      -2 * y - 1 = 0 := by
  rintro ⟨x, y, hf, hx, hy⟩
  apply h11
  linear_combination
    (4 * (11 + 24 * x)) * hf +
      (12 - 4 * x - 32 * x ^ 2) * hx +
      ((11 + 24 * x) * (-2 * y - 1)) * hy

/-- Coefficient order: a₁, a₂, a₃, a₄, a₆. -/
def curve (S : Type*) [CommRing S] : WeierstrassCurve.Affine S :=
  ⟨0, -1, 1, 0, 0⟩

theorem equation_iff_f_zero (x y : R) :
    (curve R).Equation x y ↔ f x y = 0 := by
  rw [WeierstrassCurve.Affine.equation_iff']
  dsimp only [curve, f]
  constructor <;> intro h <;> linear_combination -h

theorem curve_delta : (curve R).Δ = -(11 : R) := by
  simp only [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;> ring

theorem nonsingular_iff_f_zero (h11 : (11 : R) ≠ 0) (x y : R) :
    (curve R).Nonsingular x y ↔ f x y = 0 := by
  have hΔ : (curve R).Δ ≠ 0 := by
    rw [curve_delta]
    exact neg_ne_zero.mpr h11
  have h : (curve R).Equation x y ↔ (curve R).Nonsingular x y :=
    WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ
  exact h.symm.trans (equation_iff_f_zero x y)

end Cubic11
```