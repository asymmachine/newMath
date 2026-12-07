**The tensor factor satisfies the parameter 2-cocycle identity as a meromorphic germ, but not at every point under Lean’s totalized division.** At a fixed point, failure is controlled by just two intermediate characters once the four endpoint characters are nonzero. There is a nondegenerate example with \(q=1/8\) where the two sides are exactly \(0\) and \(1\).

I use the attached `TauCeti/Analysis/SpecialFunctions/MultiplicativeTheta.lean` at the review head `2cd7bf2fb0f7173f38d5f0a8c12eab27f06353f1`. The relevant existing result, `TauCeti.qChar_tensorFactor_zpow_mul`, varies **\(z\)** with the parameters fixed; the theorem below fixes **\(z\)** and compares two products in the parameters. It does not re-prove either shift law flagged in the generality review. I chose the tensor result rather than the bare residue formula, since `TauCeti.exists_analyticAt_qLog_add_div` already gives the principal part of `qLog`.

### Exact pointwise theorem

Fix \(q,z\). Use exactly the quotient in `TauCeti.qChar_def`, and exactly the ratio appearing in `TauCeti.qChar_tensorFactor_mul_left`:
\[
 E_x=\operatorname{qChar}(q,x,z),\qquad
 T(x,y)=\frac{E_xE_y}{E_{xy}},\qquad
 P=\frac{E_aE_bE_c}{E_{abc}}.
\]
With \(u/0=0\), the theorem is
\[
\boxed{\quad
 T(a,b)T(ab,c)=T(b,c)T(a,bc)
 \quad\Longleftrightarrow\quad
 P=0\ \lor\ (E_{ab}=0\ \longleftrightarrow\ E_{bc}=0).
 \quad} \tag{1}
\]
No hypothesis on \(q,z,a,b,c\) is needed for (1). In particular, requiring every character in the formula to be nonzero is sufficient but not exact.

**Proof.** Put \(m(u)=u\,u^{-1}\), equal to \(0\) at zero and \(1\) elsewhere. Expanding division as multiplication by inverse and only *reordering* factors gives
\[
 T(a,b)T(ab,c)=P\,m(E_{ab}),\qquad
 T(b,c)T(a,bc)=P\,m(E_{bc}).
\]
These equalities did not cancel anything, including \(E_{abc}\). If \(P=0\), both products vanish. Otherwise the products agree exactly when the masks agree, which is exactly when the two intermediate characters have the same zero status. This proves both directions. In particular, **both sides equal the cancelled expression \(P\)** exactly when \(P=0\) or both intermediates are nonzero. When both intermediates vanish and \(P\ne0\), the cocycle equality holds but cancellation gives the wrong value on *both* sides.

### Exact theta-lattice domain and meromorphic interpretation

In the setting of `TauCeti.multTheta_eq_zero_iff`, assume a complete normed field, \(\|q\|<1\), and \(q,z,a,b,c\ne0\). Put \(D=-q^{\mathbb Z}\). Then the pointwise cocycle equality **fails if and only if**
\[
 z,az,bz,cz,abcz\ \notin D
 \qquad\text{and exactly one of }abz,\ bcz\text{ belongs to }D. \tag{2}
\]
Indeed, `TauCeti.qChar_def` and totalized division give \(E_x\ne0\) iff both \(\Theta_q(z)\ne0\) and \(\Theta_q(xz)\ne0\). For nonzero \(x\), `TauCeti.multTheta_eq_zero_iff` turns these into \(z,xz\notin D\). Now \(P\ne0\) requires precisely the four characters \(E_a,E_b,E_c,E_{abc}\) to be nonzero; this gives the five exclusions in (2). With \(z\notin D\) already established, the intermediate zero tests reduce to membership of \(abz,bcz\) in \(D\). Negating (1) gives (2).

Over \(\mathbb C^\times\) under the same hypotheses, the germ calculation is different. `TauCeti.meromorphicOn_qChar` gives meromorphicity, and `TauCeti.meromorphicOrderAt_qChar` gives **finite** order at each point, so each \(E_x\) used here is a nonzero meromorphic germ, even when its totalized point value is zero. In the field of meromorphic germs one can therefore cancel both intermediates: both products equal the germ of \(P\) everywhere. Equivalently, on a sufficiently small deleted neighborhood avoiding the finitely many relevant characters’ zeros and poles, both masks are \(1\). This explains why (2) is not an exception to the meromorphic identity. `TauCeti.meromorphicOn_qChar_tensorFactor` does not assert that a totalized value at the center equals a removable continuation value.

### Exact examples in the source function

Work over \(\mathbb C\) with \(q=1/8,\ z=-2,\ a=b=1/4\). Then \(az=bz=-1/2\), while \(abz=-1/8\in D\). Neither \(-2\) nor \(-1/2\) is in \(D\), since neither \(1\) nor \(-1\) is a multiple of \(3\) in the exponents of \(2\). By `TauCeti.multTheta_inv`,
\(\Theta_q(-1/2)=(-1/2)\Theta_q(-2)\), so **\(E_a=E_b=-2\)**.

* **One missing intermediate: \(c=-2\).** Here \(cz=4,\ bcz=1,\ abcz=1/4\), all outside \(D\). Thus \(E_{ab}=0\) but \(E_{bc}\ne0\). Applying `TauCeti.multTheta_inv` at \(4\) gives
  \[
  P=4\,\frac{\Theta_q(1/4)}{\Theta_q(4)}=1.
  \]
  The left product is **\(0\)** and the right product is **\(1\)**. In this example \(P\) itself is analytic near \(-2\) by `TauCeti.analyticAt_qChar` and nonvanishing of \(E_{abc}\) there. Thus \(1\) is also the removable continuation value of the left product. Exchanging \(a,c\) reverses the two point values.
* **Both intermediates missing: \(c=1/4\).** Now \(E_{ab}=E_{bc}=0\), and \(abcz=-1/32=q^2z\). By `TauCeti.multTheta_zpow_mul` with \(k=2\), \(\Theta_q(q^2z)=q^{-1}z^{-2}\Theta_q(z)=2\Theta_q(z)\). Hence \(E_{abc}=1/2\) and \(P=(-2)^3/(1/2)=-16\). The pointwise equality is **\(0=0\)**, not an evaluation of the common germ at its continuation value \(-16\).
* **Why the \(P=0\) branch is needed: \(c=1\).** Here \(E_{abc}=E_{ab}=0\) but \(E_{bc}=E_b=-2\). The masks differ, yet the products both vanish because \(P=0\).

### Standalone Lean algebra core

The following file targets Lean 4.33.1 with Mathlib. The parameter multiplication need only be associative; the values need only form a commutative group with zero. The nonzero hypotheses for mask cancellation are introduced in `mask_iff`, not silently imposed on the endpoint denominator. No compilation log was supplied, and I do not claim compilation.

```lean
-- TensorCocycleCore.lean
import Mathlib

namespace TensorCocycleCore

def factor {M K : Type*} [Mul M] [CommGroupWithZero K]
    (e : M → K) (a b : M) : K :=
  e a * e b / e (a * b)

private theorem mask_iff {K : Type*} [CommGroupWithZero K] (p u v : K) :
    p * (u * u⁻¹) = p * (v * v⁻¹) ↔
      p = 0 ∨ (u = 0 ↔ v = 0) := by
  classical
  by_cases hu : u = 0 <;> by_cases hv : v = 0 <;>
    simp [hu, hv, mul_inv_cancel₀] <;> exact eq_comm

theorem factor_cocycle_iff {M K : Type*} [Semigroup M] [CommGroupWithZero K]
    (e : M → K) (a b c : M) :
    factor e a b * factor e (a * b) c =
        factor e b c * factor e a (b * c) ↔
      e a * e b * e c / e (a * (b * c)) = 0 ∨
        (e (a * b) = 0 ↔ e (b * c) = 0) := by
  let p : K := e a * e b * e c / e (a * (b * c))
  have hL : factor e a b * factor e (a * b) c =
      p * (e (a * b) * (e (a * b))⁻¹) := by
    simp only [factor, p, mul_assoc a b c, div_eq_mul_inv] <;> ac_rfl
  have hR : factor e b c * factor e a (b * c) =
      p * (e (b * c) * (e (b * c))⁻¹) := by
    simp only [factor, p, div_eq_mul_inv] <;> ac_rfl
  rw [hL, hR]
  exact mask_iff p (e (a * b)) (e (b * c))

-- Independent rational example: only the intermediate at 2 * 3 vanishes.
example :
    let e : ℚ → ℚ := fun x => if x = 6 then 0 else 1
    factor e 2 3 * factor e (2 * 3) 5 = 0 ∧
      factor e 3 5 * factor e 2 (3 * 5) = 1 := by
  norm_num [factor]

end TensorCocycleCore
```

Here is the exact source specialization, as a second file with the core on the import path. The local `T` is the expression from the diff, not an assumed tensor-factor definition in the PR.

```lean
import TensorCocycleCore
import TauCeti.Analysis.SpecialFunctions.MultiplicativeTheta

namespace TauCeti

theorem qChar_tensorFactor_cocycle_iff
    {𝕜 : Type*} [NormedField 𝕜] (q z a b c : 𝕜) :
    let e := fun x : 𝕜 => qChar q x z
    let T := fun x y : 𝕜 => e x * e y / e (x * y)
    T a b * T (a * b) c = T b c * T a (b * c) ↔
      e a * e b * e c / e (a * (b * c)) = 0 ∨
        (e (a * b) = 0 ↔ e (b * c) = 0) := by
  exact TensorCocycleCore.factor_cocycle_iff (fun x : 𝕜 => qChar q x z) a b c

end TauCeti
```