Fix \(q\in\mathbb C\) with \(0<|q|<1\), and fix a center \(z\in\mathbb C^\times\). Write
\[
I(u)=\mathbf 1_{\{u\in -q^{\mathbb Z}\}}\in\mathbb Z,\qquad
E_a(w)=\operatorname{qChar}(q,a,w),\qquad
T_{a,b}(w)=\frac{E_a(w)E_b(w)}{E_{ab}(w)}
\]
for \(a,b\in\mathbb C^\times\). Here \(T\) is notation for the expression in `TauCeti.meromorphicOn_qChar_tensorFactor`, not a presumed definition in the PR.

### Exact valuation theorem

Let \(v_z(a)=\operatorname{ord}_z E_a\) and \(t_z(a,b)=\operatorname{ord}_z T_{a,b}\). These are **finite integers**, and
\[
\boxed{\displaystyle
t_z(a,b)=v_z(a)+v_z(b)-v_z(ab)
        =I(z)+I(abz)-I(az)-I(bz).}
\tag{1}
\]
In particular, with **no theta-lattice exclusions on the center or its translates**,
\[
\boxed{\displaystyle
t_z(a,b)+t_z(ab,c)
=t_z(b,c)+t_z(a,bc)
=v_z(a)+v_z(b)+v_z(c)-v_z(abc).}
\tag{2}
\]
Thus the order cocycle is an integer coboundary. It is normalized since \(v_z(1)=0\). The order is taken *in the variable \(w\) at \(z\)*, not of the number obtained by evaluating the totalized quotient at \(z\).

**Proof.** In the supplied `TauCeti/Analysis/SpecialFunctions/MultiplicativeTheta.lean`, `TauCeti.meromorphicOrderAt_qChar` gives exactly \(v_z(x)=I(z)-I(xz)\), with the integer on the right coerced to `WithTop ℤ`. To justify the tensor-factor calculation, including cancellation at singular centers, one can work directly on a disc; no Lean germ-field API is needed.

Write \(\Theta=\operatorname{multTheta}(q,\cdot)\). For \(x\in\{1,a,b,ab\}\), Taylor factorization gives
\[
\Theta(xw)=(w-z)^{I(xz)}U_x(w),
\qquad
U_x(z)=
\begin{cases}
\Theta(xz),& I(xz)=0,\\
x\Theta'(xz),& I(xz)=1.
\end{cases}
\tag{3}
\]
Indeed, `TauCeti.analyticOnNhd_multTheta` gives analyticity, `TauCeti.multTheta_eq_zero_iff` identifies the zeros, and `TauCeti.deriv_multTheta_ne_zero_of_eq_zero` makes the linear coefficient in the second case nonzero. Thus all four \(U_x\) are analytic and nonvanishing on a common sufficiently small disc. On its **deleted** disc all four theta factors are nonzero. By `TauCeti.qChar_def`, ordinary quotient cancellation there gives
\[
T_{a,b}(w)
=\frac{\Theta(w)\Theta(abw)}{\Theta(aw)\Theta(bw)}
=(w-z)^{I(z)+I(abz)-I(az)-I(bz)}
  \frac{U_1(w)U_{ab}(w)}{U_a(w)U_b(w)} .
\tag{4}
\]
The last factor is an analytic unit. This proves the indicator formula and finiteness. Substituting \(v_z(x)=I(z)-I(xz)\) proves the first equality in (1). For (2), expansion on the left cancels \(-v_z(ab)+v_z(ab)\); expansion on the right cancels \(-v_z(bc)+v_z(bc)\). The remaining endpoint terms agree by associativity. No evaluation or division at the center occurs in this proof. ∎

### Classification at the center

Count numerator and denominator hits **with multiplicity**:
\[
N=I(z)+I(abz),\qquad D=I(az)+I(bz).
\]
The deleted-disc function extends holomorphically iff \(N\ge D\), and its extension is nonzero at the center iff \(N=D\). More precisely, these are all the possibilities:

| \((N,D)\) | Behavior at \(z\) |
|---|---|
| \((0,0)\) | Analytic and nonzero as given |
| \((1,1),(2,2)\) | Nonzero removable continuation; the raw tensor value is \(0\) |
| \((1,0),(2,0)\) | Simple zero, double zero, respectively |
| \((0,1),(0,2)\) | Simple pole, double pole, respectively |

To see why \((2,1)\) and \((1,2)\) are absent, put \(H=q^{\mathbb Z}\). If both \(N,D>0\), some member of \(\{z,abz\}\) and some member of \(\{az,bz\}\) belong to the same coset \(-H\). Taking their ratio shows that \(a\in H\) or \(b\in H\). If \(a\in H\), then \(I(z)=I(az)\) and \(I(bz)=I(abz)\); if \(b\in H\), the pairings are reversed. Either way \(N=D\). In an overlap case at least one of \(\Theta(az),\Theta(bz)\) vanishes, so at least one raw numerator character in \(T_{a,b}(z)\) is zero under totalized division. This explains the raw value in the second row without identifying it with the continuation.

Equation (4) also gives the **leading coefficient** in every row:
\[
\lim_{w\to z}(w-z)^{-t_z(a,b)}T_{a,b}(w)
=\frac{U_1(z)U_{ab}(z)}{U_a(z)U_b(z)}\ne0.
\]
In particular this is the continuation value in the order-zero case and the residue in the simple-pole case. In the overlap case there is a simpler exact value: if \(a=q^k\), then `TauCeti.multTheta_zpow_mul` applied at \(w\) and \(bw\) in (4) gives \(T_{q^k,b}=b^{-k}\) on the deleted disc. Thus overlap cancellation gives a **constant** continuation, not merely an unspecified unit. The symmetric formula holds if \(b=q^k\).

### Exact theta examples

1. **Cancellation to a nonzero value.** Take \(q=a=1/4,\ b=3,\ z=-1\). The four arguments \(z,abz,az,bz\) are \(-1,-3/4,-1/4,-3\). Exactly the first and third are in \(-4^{\mathbb Z}\), so \(N=D=1\). In character orders this is \(v_z(a)=0,\ v_z(b)=1,\ v_z(ab)=1\), hence \(t_z(a,b)=0+1-1=0\). The raw value is \(0\); the continuation is exactly \(1/3\) by the \(k=1\) formula above.

2. **Simple and double orders really occur.** Keep \(q=1/4\). For \((a,b)=(2,3)\), at \(z=-1\) the only hit is \(z\), and at \(z=-1/2\) the only hit is \(az=-1\). The orders are \(+1,-1\), respectively. For \((a,b)=(2,2)\) at the same centers, the first center has the two numerator hits \(-1,-4\) and no denominator hits. The second has \(az=bz=-1\) and neither \(-1/2\) nor \(-2\) is a hit. The orders are \(+2,-2\). In particular, simplicity of the individual theta zeros does **not** imply simplicity of tensor-factor poles.

3. **An order identity at an actual failure of the raw identity.** Take
   \[
   q=1/27,\qquad z=-3,\qquad a=b=1/9,\qquad c=-1/9 .
   \]
   Among \(z,az,bz,cz,abz,bcz,abcz\), the only lattice hit is \(abz=-1/27\): the first three are \(-3,-1/3,-1/3\), and \(cz,bcz,abcz\) are positive. Thus \(v_z(ab)=-1\) and the orders of \(E_a,E_b,E_c,E_{bc},E_{abc}\) are all zero. Equation (2) reads
   \[
   \underbrace{(+1)}_{t_z(a,b)}+\underbrace{(-1)}_{t_z(ab,c)}
   =\underbrace{0}_{t_z(b,c)}+\underbrace{0}_{t_z(a,bc)}.
   \]
   The cancellation on the left is a simple zero times a simple pole. Its raw product is \(0\), since \(E_{ab}(z)=0\) under totalized division. The right product has no vanishing divisors and its value is exactly **\(81\)**. Indeed `TauCeti.multTheta_inv` gives \(E_a(z)=E_b(z)=-3\). Also \(cz=1/3\) and \(abcz=1/243=q^2\cdot 3\), so `TauCeti.multTheta_zpow_mul` and `TauCeti.multTheta_inv` give
   \[
   \Theta(1/243)=q^{-1}3^{-2}\Theta(3)=3\Theta(3)=9\Theta(1/3).
   \]
   Consequently \(E_a(z)E_b(z)E_c(z)/E_{abc}(z)=9\cdot9=81\). On the deleted disc the left product cancels to that same endpoint quotient, which is analytic at the center; hence \(81\) is also its removable continuation value.

### Standalone Lean integer theorem

This file targets Lean 4.33.1 with Mathlib and has no TauCeti imports. It proves the integer coboundary identity, transfers it to any order function satisfying (1), and specializes it to the actual four theta-lattice indicators. The analytic identification of that integer with meromorphic order is the proof (3)–(4) above, not a hypothesis about a Lean field of germs. No compilation log is supplied or claimed.

```lean
import Mathlib

namespace TensorOrder

def defect {S : Type*} [Mul S] (v : S → ℤ) (a b : S) : ℤ :=
  v a + v b - v (a * b)

theorem defect_cocycle {S : Type*} [Semigroup S]
    (v : S → ℤ) (a b c : S) :
    defect v a b + defect v (a * b) c =
      defect v b c + defect v a (b * c) := by
  simp only [defect, mul_assoc] <;> omega

theorem cocycle_of_order_formula {S : Type*} [Semigroup S]
    (v : S → ℤ) (t : S → S → ℤ)
    (ht : ∀ a b, t a b = defect v a b) (a b c : S) :
    t a b + t (a * b) c = t b c + t a (b * c) := by
  simpa only [ht] using (defect_cocycle v a b c)

def fourTerm {S : Type*} [Mul S] (I : S → ℤ) (z a b : S) : ℤ :=
  I z + I ((a * b) * z) - I (a * z) - I (b * z)

theorem fourTerm_eq_defect {S : Type*} [Mul S]
    (I : S → ℤ) (z a b : S) :
    fourTerm I z a b = defect (fun x : S => I z - I (x * z)) a b := by
  unfold fourTerm defect
  omega

theorem fourTerm_cocycle {S : Type*} [Semigroup S]
    (I : S → ℤ) (z a b c : S) :
    fourTerm I z a b + fourTerm I z (a * b) c =
      fourTerm I z b c + fourTerm I z a (b * c) :=
  cocycle_of_order_formula (fun x : S => I z - I (x * z))
    (fourTerm I z) (fourTerm_eq_defect I z) a b c

noncomputable def thetaHit (q w : ℂ) : ℤ := by
  classical
  exact if ∃ k : ℤ, w = -(q ^ k) then 1 else 0

theorem theta_integer_order_cocycle (q z a b c : ℂ) :
    fourTerm (thetaHit q) z a b + fourTerm (thetaHit q) z (a * b) c =
      fourTerm (thetaHit q) z b c + fourTerm (thetaHit q) z a (b * c) :=
  fourTerm_cocycle (thetaHit q) z a b c

end TensorOrder
```

The last theorem needs no norm or nonzero hypotheses because it is an identity of integers for *any* indicator. Those hypotheses enter precisely when interpreting the integers as orders of the PR’s analytic functions.