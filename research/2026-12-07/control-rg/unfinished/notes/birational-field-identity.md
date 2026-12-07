The cubic identity is correct. On the rational \((r,s,t)\)-chart, **the only nonzero hypothesis needed in the forward direction is \(s-1\ne0\)**. In particular, \(x\ne0\) and \(r-1\ne0\) are consequences, not hypotheses. No characteristic restriction is needed for the algebra.

Put \(u=s-1\), and write the source and target residuals as
\[
A=t(r-1)-ru^2,\qquad F=y^2+y-(x^3-x^2).
\]
Clearing the denominator of \(t\) gives \(tu=r-s\), hence \(xu=(t+1)u=r-1\). Substituting \(r=1+xu,\ t=x-1,\ y=xu\) gives the two factorizations
\[
A=uQ,\qquad F=-xQ,\qquad Q=x(x-1)-(1+xu)u.
\]
Thus \(A=0\) implies \(Q=0\) by cancellation of \(u\), and then \(F=0\) **without cancellation of \(x\)**. Moreover, \(x=0\) would give \(Q=-u\ne0\). Hence \(x\ne0\) and \(y=xu=r-1\ne0\).

**Independent elimination check.** Eliminate \(t\) first, obtaining \(G=uA=(r-s)(r-1)-ru^3\). Substituting \(x=(r-1)/u,\ y=r-1\) directly into the cubic gives
\[
u^3F
=r(r-1)u^3-(r-1)^3+(r-1)^2u
=-(r-1)G.
\]
The extra factor is \(r-1\): on \(u\ne0\), the entire line \(r=1\) maps to \((0,0)\) and satisfies the pulled-back cubic, but there \(G=-u^3\ne0\). There is also an **earlier** cancellation in the supplied route: the table gives \(bm_5-x_5^2=rs^2 A\), so replacing that equation by \(A=0\) by cancellation requires \(r,s\ne0\).

**Inverse and exceptional loci.**
- To *evaluate* \(t=x-1,\ s=1+y/x,\ r=1+y,\ c=s(r-1),\ b=rc\), only \(x\ne0\) is needed. Then \(x^2 A=-yF\), so the inverse satisfies the polynomial source equation even if \(y=0\).
- To recover the rational quotient \(t=(r-s)/(s-1)\) as well, one needs \(y\ne0\), since \(s-1=y/x\). Thus the reversible reduced chart on the cubic is exactly \(xy\ne0\). The excluded affine points are \((0,0),(0,-1),(1,0)\).
- To also recover \(r=b/c,\ s=c/(r-1)\), the denominators are \(c\) and \(r-1\). On \(xy\ne0\), \(r-1=y\) is already nonzero, and \(c=y(x+y)/x\). The additional condition is exactly \(x+y\ne0\); it removes \((1,-1)\), where \(r=s=b=c=0\). None of these algebraic assertions requires smoothness.
- A cleared equation and Lean's totalized division behave differently at \(u=0\). The cleared equation allows \(r=s=1\) with arbitrary \(t\), so the cubic need not follow. The literal Lean hypothesis `t = (r-s)/(s-1)` instead forces \(t=0\) there, giving \((x,y)=(1,0)\). Thus the **bare cubic equality** with Lean division needs no nonzero hypothesis, but this does not extend the rational chart.

**Lean artifact.** No live API or Lean runner is available here; this is a no-`sorry` candidate, not a claimed successful build.

```lean
import Mathlib

namespace Tate11Change

variable {K : Type*} [Field K]

private theorem clear_div {a b d : K} (hd : d ≠ 0) :
    a = b / d ↔ a * d = b := by
  constructor
  · intro h
    rw [h] <;> field_simp [hd] <;> ring
  · intro h
    rw [← h] <;> field_simp [hd] <;> ring

-- Independent certificate, with no source-curve hypothesis.
theorem eliminant (r s : K) (hu : s - 1 ≠ 0) :
    (s - 1)^3 * ((r - 1)^2 + (r - 1) -
      (((r - 1) / (s - 1))^3 - ((r - 1) / (s - 1))^2)) =
    -(r - 1) * ((r - s) * (r - 1) - r * (s - 1)^3) := by
  field_simp [hu] <;> ring

-- Includes the inverse-after-forward identities.
theorem forward {r s t x y : K} (hu : s - 1 ≠ 0)
    (ht : t = (r - s) / (s - 1))
    (hA : t * (r - 1) = r * (s - 1)^2)
    (hx : x = t + 1) (hy : y = x * (s - 1)) :
    y^2 + y = x^3 - x^2 ∧ x ≠ 0 ∧ y ≠ 0 ∧
    r = 1 + y ∧ s = 1 + y / x ∧ t = x - 1 := by
  have hd := (clear_div hu).mp ht
  have hr : r = 1 + x * (s - 1) := by
    rw [hx]
    linear_combination -hd
  have ht' : t = x - 1 := by rw [hx] <;> ring
  have hz :
      (x * (x - 1) - (1 + x * (s - 1)) * (s - 1)) * (s - 1) = 0 := by
    rw [ht', hr] at hA
    linear_combination hA
  have hQ := (mul_eq_zero.mp hz).resolve_right hu
  have hxn : x ≠ 0 := by
    intro e
    apply hu
    rw [e] at hQ
    linear_combination -hQ
  refine ⟨?_, hxn, ?_, ?_, ?_, ht'⟩
  · rw [hy]
    linear_combination (-x) * hQ
  · rw [hy]
    exact mul_ne_zero hxn hu
  · simpa only [hy] using hr
  · rw [hy]
    field_simp [hxn] <;> ring

-- Bare equality only, including Lean's division-by-zero case.
theorem forward_total {r s t x y : K}
    (ht : t = (r - s) / (s - 1))
    (hA : t * (r - 1) = r * (s - 1)^2)
    (hx : x = t + 1) (hy : y = x * (s - 1)) :
    y^2 + y = x^3 - x^2 := by
  by_cases hu : s - 1 = 0
  · have ht0 : t = 0 := by simpa [hu] using ht
    simp [hy, hx, ht0, hu]
  · exact (forward hu ht hA hx hy).1

-- The polynomial part of the inverse does not require y ≠ 0.
theorem inverse_relation {x y : K} (hx : x ≠ 0)
    (hE : y^2 + y = x^3 - x^2) :
    (x - 1) * (1 + y - 1) = (1 + y) * (1 + y / x - 1)^2 := by
  calc
    (x - 1) * (1 + y - 1) = (x^3 - x^2) * y / x^2 := by
      field_simp [hx] <;> ring
    _ = (y^2 + y) * y / x^2 := by rw [hE]
    _ = (1 + y) * (1 + y / x - 1)^2 := by
      field_simp [hx] <;> ring

-- Includes the forward-after-inverse identities.
theorem inverse {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hE : y^2 + y = x^3 - x^2) :
    let r := 1 + y
    let s := 1 + y / x
    let t := x - 1
    s - 1 ≠ 0 ∧ t = (r - s) / (s - 1) ∧
    t * (r - 1) = r * (s - 1)^2 ∧
    t + 1 = x ∧ (t + 1) * (s - 1) = y := by
  dsimp only
  have hs : 1 + y / x - 1 = y / x := by ring
  have hu : 1 + y / x - 1 ≠ 0 := by
    rw [hs]
    exact div_ne_zero hy hx
  refine ⟨hu, (clear_div hu).mpr ?_, inverse_relation hx hE, ?_, ?_⟩
  · field_simp [hx] <;> ring
  · ring
  · field_simp [hx] <;> ring

-- Both directions for the original Tate parameters.
theorem parameters_iff {b c r s : K} (hc : c ≠ 0) (hr : r - 1 ≠ 0) :
    (r = b / c ∧ s = c / (r - 1)) ↔
    (b = r * c ∧ c = s * (r - 1)) := by
  rw [clear_div hc, clear_div hr]
  constructor <;> rintro ⟨h, k⟩ <;> exact ⟨h.symm, k.symm⟩

end Tate11Change
```