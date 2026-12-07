There is a peripheral correction that makes the integral witness **trace-minimal among all hyperbolic elements of its principal congruence subgroup**, without changing its deformed projective matrix. The correction is left multiplication by \(L^{-p}\), with the **signed** level \(p\), not by \(L^{-|p|}\). It also gives an exact finite-level trace polynomial for each of the two deformed words.

### 1. Integral multiplication and the sharp boundary

Use \(s\in\mathbb Z\) for the parameter of `TauCeti.ModularGroup.systolicWitness`, \(x\in\{1,2\}\), and \(p=3s+x\). Write \(L(a)=\left(\begin{smallmatrix}1&0\\a&1\end{smallmatrix}\right)\), \(U(a)=\left(\begin{smallmatrix}1&a\\0&1\end{smallmatrix}\right)\). The words in `TauCeti.ModularGroup.systolicWitness_one_eq` and `TauCeti.ModularGroup.systolicWitness_two_eq` are, respectively,
\[
 -L(2s)U(3)L(-s-1)U(3),\qquad
 L(2s+1)U(-3)L(-s-1)U(1)L(1)U(1).
\]
In particular the last block in the second word is \(\left(\begin{smallmatrix}2&3\\1&2\end{smallmatrix}\right)\), **not** \(U(3)\).

Let \(M\) denote the corresponding word. For every signed integer \(k\), multiplication gives
\[
 L(kp)M=
 \begin{pmatrix}
  1+xp & 3p\\
  p\big[x(2s+1)+k(1+xp)\big] & 1+(2+3k)p^2-xp
 \end{pmatrix}.
\]
The Lean proof below multiplies each word from its factors; it does not take the entries of \(M\) as a hypothesis. Thus the twist trace polynomial is \(2+(2+3k)p^2\). Taking \(k=-1\) gives
\[
 C=L(-p)M\in\Gamma(|p|),\qquad \operatorname{tr}C=2-p^2.
\]

**Optimality.** Every \(N\in\Gamma(|p|)\) can be written \(I+pD\) with \(D\) integral, also for \(p<0\). In dimension two,
\[
 1=\det N=1+p\operatorname{tr}D+p^2\det D,\qquad
 \operatorname{tr}N=2-p^2\det D.
\]
For hyperbolic \(N\), \(\det D\ne0\), so \(|\operatorname{tr}N|\ge p^2-2\). When \(|p|\ge3\), \(C\) is hyperbolic and attains this bound. This minimizes absolute trace in the **whole subgroup**, not just among the displayed twists.

The sharp signed-index criterion is
\[
 2<|\operatorname{tr}C|
 \quad\Longleftrightarrow\quad |3s+x|\ge3
 \quad\Longleftrightarrow\quad s\le-2\ \text{or}\ s\ge1 .
\]
Indeed \(s=-1\) gives traces \((-2,1)\) for \(x=(1,2)\); \(s=0\) gives \((1,-2)\). Thus \(1\) is the least nonnegative integral index from which the minimizing representative is hyperbolic, in **both** branches. This boundary is for \(C\): the original integral \(M\) has trace \(2+2p^2>2\) even at the excluded indices.

### 2. Exact trace polynomial at the actual deformation

Now use the indexing of `TauCeti.TriangleDeformation.systolicWitness_def`: \(r\in\mathbb N,\ s=r+2,\ x=\varepsilon.\mathrm{val}+1,\ p=3s+x,\ n=s+1\). In this paragraph \(U,L\) are the **actual** `slU`, `slL` at angle \(\pi/p\), not the integral transvections. Both first exponents are \(p-n\), and both last exponents are \(-n\).

By `Matrix.SpecialLinearGroup.coe_zpow_eq_cos_smul_one_add`, applied exactly as in `TauCeti.TriangleDeformation.tendsto_scaled_slL_zpow` but at exponent \(p\), \(L^p=-I\): the cosine is \(-1\), the sine numerator is zero, and \(\sin(\pi/p)\ne0\). Consequently the correction \(L^{-p}\) only negates the deformed matrix. Put \(B=L^{-n}\). Before correction, the two deformed matrices are exactly
\[
 (BU^3)^2,\qquad -BU^{-3}B(ULU).
\]
The opposite signs here come from the original outer minus in branch one and \(L^{p-n}=-B\) in both branches.

Set \(t=\operatorname{tr}U,\ v=\operatorname{tr}L,\ w=\operatorname{tr}(LU),\
b=\operatorname{tr}B,\ d=\operatorname{tr}(BU),\ c=\operatorname{tr}(BL^{-1})\).
The respective **signed** traces are
\[
\begin{aligned}
 T_1 &= \big((t^2-1)d-tb\big)^2-2,\\
 T_2 &= (t^4-3t^2+1)w-(t^3-2t)v\\
     &\hspace{1.4em}-\big((t^3-2t)b-(t^2-1)d\big)(wd-c).
\end{aligned}
\]
To see the second identity, the \(2\times2\) adjugate formula gives
\[
 \operatorname{tr}(BXBY)
 =\operatorname{tr}(BX)\operatorname{tr}(BY)
   -\det B\,\operatorname{tr}(X\operatorname{adj}Y).
\]
Indeed, insert \(\operatorname{adj}(BY)=\operatorname{tr}(BY)I-BY\) and cycle the trace to put \(\operatorname{adj}(B)B\) together. For \(X=U^{-3}, Y=ULU\), the last trace is \(\operatorname{tr}(LU^5)\), by inversion in determinant one and cyclicity. Also \(ULU=wU-L^{-1}\). Expanding \(U^3,U^{-3},U^5\) by \(U^2=tU-I\) gives the polynomials above.

If only generator traces are available, these are polynomials in \(t,v,w\) alone for fixed \(n\): put \(S_{-1}=0,\ S_0=1,\ S_{j+1}=vS_j-S_{j-1}\). Then \(L^{-n}=S_n I-S_{n-1}L\), by the same quadratic identity, so
\[
 b=2S_n-vS_{n-1},\qquad d=tS_n-wS_{n-1},\qquad c=2S_{n+1}-vS_n.
\]
No equality between the upper and lower generator traces is needed.

A length consequence uses precisely `TauCeti.TriangleDeformation.tendsto_trace_systolicWitness`. For either branch, put \(a=27/(4\pi^2)\). Its deformed hyperbolic-plane translation length satisfies
\[
 \ell_{\rm def}=4\log p+2\log a+o(1),\qquad
 \ell_{\rm def}-\ell_{\rm int,min}\longrightarrow 2\log a .
\]
In fact \(T/p^2\to a>0\), and for \(T>2\) the length is \(2\log((T+\sqrt{T^2-4})/2)=2\log T+o(1)\). On the integral side the exact minimizing length is \(4\operatorname{arcosh}(|p|/2)\), by the double-angle formula and the trace \(2-p^2\). This compares **matrix** translation lengths. It neither identifies the compact uniformization nor asserts a least hyperbolic index for the deformed matrices from an asymptotic limit.

### 3. Standalone Lean file

Target: Lean 4.33.1 with matching Mathlib; no Tau Ceti imports. The algebraic theorem `deformedPolynomials` uses an explicit adjugate, so in determinant one its negative-power factor is the inverse cubed. The signed boundary and the global inequality are `sharpIndex` and `minimalTrace`. I have no compilation log for this file and do not claim a checked build.

```lean
import Mathlib

open Matrix
open scoped BigOperators

namespace Witness55019

abbrev M (R : Type*) := Matrix (Fin 2) (Fin 2) R

variable {R : Type*} [CommRing R]

private theorem tr_two (A : M R) : A.trace = A 0 0 + A 1 1 := by
  change (∑ i : Fin 2, A i i) = _
  rw [Fin.sum_univ_two]

def adj2 (A : M R) : M R :=
  !![A 1 1, -(A 0 1); -(A 1 0), A 0 0]

local macro "entry_ring" : tactic =>
  `(tactic|
    (simp [tr_two, adj2, Matrix.det_fin_two, pow_succ,
      Matrix.mul_apply, Fin.sum_univ_two] <;> ring))

set_option maxHeartbeats 4000000

theorem pairTrace (B X Y : M R) :
    (B * X * B * Y).trace =
      (B * X).trace * (B * Y).trace - B.det * (X * adj2 Y).trace := by
  entry_ring

private theorem squareTrace (B X : M R) :
    (B * X * B * X).trace = (B * X).trace ^ 2 - 2 * B.det * X.det := by
  entry_ring

private theorem thirdTrace (B U : M R) :
    (B * U ^ 3).trace =
      (U.trace ^ 2 - U.det) * (B * U).trace -
        U.trace * U.det * B.trace := by
  entry_ring

private theorem adjThirdTrace (B U : M R) :
    (B * (adj2 U) ^ 3).trace =
      (U.trace ^ 3 - 2 * U.det * U.trace) * B.trace -
        (U.trace ^ 2 - U.det) * (B * U).trace := by
  entry_ring

private theorem middleTrace (B U L : M R) :
    (B * (U * L * U)).trace =
      (L * U).trace * (B * U).trace - U.det * (B * adj2 L).trace := by
  entry_ring

private theorem capTrace (U L : M R) :
    ((adj2 U) ^ 3 * adj2 (U * L * U)).trace =
      (U.trace ^ 4 - 3 * U.det * U.trace ^ 2 + U.det ^ 2) * (L * U).trace -
        U.det * (U.trace ^ 3 - 2 * U.det * U.trace) * L.trace := by
  entry_ring

theorem deformedPolynomials (B U L : M R) (hB : B.det = 1) (hU : U.det = 1) :
    (B * U ^ 3 * B * U ^ 3).trace =
        ((U.trace ^ 2 - 1) * (B * U).trace - U.trace * B.trace) ^ 2 - 2 ∧
    (-(B * (adj2 U) ^ 3 * B * (U * L * U))).trace =
        (U.trace ^ 4 - 3 * U.trace ^ 2 + 1) * (L * U).trace -
        (U.trace ^ 3 - 2 * U.trace) * L.trace -
        ((U.trace ^ 3 - 2 * U.trace) * B.trace -
          (U.trace ^ 2 - 1) * (B * U).trace) *
        ((L * U).trace * (B * U).trace - (B * adj2 L).trace) := by
  have h3 : (U ^ (3 : ℕ)).det = 1 := by
    simp [pow_succ, Matrix.det_mul, hU]
  constructor
  · rw [squareTrace B (U ^ 3), thirdTrace B U, hB, h3, hU] <;> ring
  · rw [Matrix.trace_neg, pairTrace B ((adj2 U) ^ 3) (U * L * U),
        adjThirdTrace B U, middleTrace B U L, capTrace U L, hB, hU] <;> ring

def lo (a : R) : M R := !![1, 0; a, 1]
def up (a : R) : M R := !![1, a; 0, 1]

def twist (s x k : R) : M R :=
  let p := 3 * s + x
  !![1 + x * p, 3 * p;
     p * (x * (2 * s + 1) + k * (1 + x * p)),
     1 + (2 + 3 * k) * p ^ 2 - x * p]

theorem mulWordOne (s k : R) :
    lo (k * (3 * s + 1)) *
        (-(lo (2 * s) * up 3 * lo (-s - 1) * up 3)) =
      twist s 1 k := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lo, up, twist, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem mulWordTwo (s k : R) :
    lo (k * (3 * s + 2)) *
        (lo (2 * s + 1) * up (-3) * lo (-s - 1) * up 1 * lo 1 * up 1) =
      twist s 2 k := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lo, up, twist, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem twistDet (s x k : R) (hx : x = 1 ∨ x = 2) :
    (twist s x k).det = 1 := by
  rcases hx with rfl | rfl <;> simp [twist, Matrix.det_fin_two] <;> ring

theorem twistTrace (s x k : R) :
    (twist s x k).trace = 2 + (2 + 3 * k) * (3 * s + x) ^ 2 := by
  simp [tr_two, twist] <;> ring

theorem shortTrace (s x : R) :
    (twist s x (-1)).trace = 2 - (3 * s + x) ^ 2 := by
  rw [twistTrace] <;> ring

-- Entry form of I + pD. Over ℤ this uses signed p without a cast from ℕ.
def liftAt (p : R) (D : M R) : M R :=
  !![1 + p * D 0 0, p * D 0 1; p * D 1 0, 1 + p * D 1 1]

theorem twistAsLift (s x k : R) :
    twist s x k = liftAt (3 * s + x)
      !![x, 3; x * (2 * s + 1) + k * (1 + x * (3 * s + x)),
               (2 + 3 * k) * (3 * s + x) - x] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [liftAt, twist] <;> ring

private theorem liftDet (p : R) (D : M R) :
    (liftAt p D).det = 1 + p * D.trace + p ^ 2 * D.det := by
  simp [liftAt, tr_two, Matrix.det_fin_two] <;> ring

private theorem liftTrace (p : R) (D : M R) :
    (liftAt p D).trace = 2 + p * D.trace := by
  simp [liftAt, tr_two] <;> ring

theorem congruenceTrace (p : R) (D : M R) (h : (liftAt p D).det = 1) :
    (liftAt p D).trace = 2 - p ^ 2 * D.det := by
  rw [liftDet] at h
  rw [liftTrace]
  linear_combination h

theorem signedLower (p d : ℤ) (hd : d ≠ 0) :
    p ^ 2 - 2 ≤ |2 - p ^ 2 * d| := by
  by_cases h : 0 < d
  · have ha : 0 ≤ d - 1 := by omega
    calc
      p ^ 2 - 2 ≤ -(2 - p ^ 2 * d) := by
        nlinarith only [mul_nonneg ha (sq_nonneg p)]
      _ ≤ _ := neg_le_abs _
  · have ha : 0 ≤ -d - 1 := by omega
    calc
      p ^ 2 - 2 ≤ 2 - p ^ 2 * d := by
        nlinarith only [mul_nonneg ha (sq_nonneg p)]
      _ ≤ _ := le_abs_self _

theorem subgroupLower (p : ℤ) (D : M ℤ) (h : (liftAt p D).det = 1)
    (hh : 2 < |(liftAt p D).trace|) :
    p ^ 2 - 2 ≤ |(liftAt p D).trace| := by
  rw [congruenceTrace p D h] at hh ⊢
  apply signedLower
  intro hz
  norm_num [hz] at hh

theorem levelBoundary (p : ℤ) :
    2 < |2 - p ^ 2| ↔ p ≤ -3 ∨ 3 ≤ p := by
  constructor
  · intro h
    by_contra hn
    have ha : -2 ≤ p := by omega
    have hb : p ≤ 2 := by omega
    interval_cases p <;> norm_num at h
  · intro h
    have hq : 9 ≤ p ^ 2 := by
      rcases h with h | h
      · have ha : 0 ≤ -p - 3 := by omega
        have hb : 0 ≤ -p + 3 := by omega
        nlinarith only [mul_nonneg ha hb]
      · have ha : 0 ≤ p - 3 := by omega
        have hb : 0 ≤ p + 3 := by omega
        nlinarith only [mul_nonneg ha hb]
    calc
      2 < -(2 - p ^ 2) := by omega
      _ ≤ _ := neg_le_abs _

theorem sharpIndex (s x : ℤ) (hx : x = 1 ∨ x = 2) :
    2 < |(twist s x (-1)).trace| ↔ s ≤ -2 ∨ 1 ≤ s := by
  rw [shortTrace, levelBoundary]
  rcases hx with rfl | rfl <;> omega

theorem minimalTrace (s x : ℤ) (hx : x = 1 ∨ x = 2)
    (hs : s ≤ -2 ∨ 1 ≤ s) (D : M ℤ)
    (hD : (liftAt (3 * s + x) D).det = 1)
    (hh : 2 < |(liftAt (3 * s + x) D).trace|) :
    |(twist s x (-1)).trace| ≤ |(liftAt (3 * s + x) D).trace| := by
  have ht := (sharpIndex s x hx).2 hs
  rw [shortTrace] at ht ⊢
  have hn : 2 - (3 * s + x) ^ 2 < 0 := by
    by_contra! h
    rw [abs_of_nonneg h] at ht
    nlinarith only [ht, sq_nonneg (3 * s + x)]
  calc
    |2 - (3 * s + x) ^ 2| = (3 * s + x) ^ 2 - 2 := by
      rw [abs_of_neg hn] <;> ring
    _ ≤ _ := subgroupLower _ D hD hh

end Witness55019
```

### 4. Exact small-integer checks

This Python check starts from the two distinct words and tests both signs of the twist and of the level. The last assertions include the \(p=7,11\) levels mentioned in the supplied review and a negative-level sign check.

```python
from functools import reduce

def mul(A, B):
    a,b,c,d = A
    e,f,g,h = B
    return (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h)

def L(n): return (1,0,n,1)
def U(n): return (1,n,0,1)

def word(s, x):
    if x == 1:
        P = reduce(mul, (L(2*s), U(3), L(-s-1), U(3)))
        return tuple(-a for a in P)
    assert x == 2
    return reduce(mul, (L(2*s+1), U(-3), L(-s-1), U(1), L(1), U(1)))

def corrected(s, x):
    return mul(L(-(3*s+x)), word(s,x))

for s in range(-5, 6):
    for x in (1, 2):
        p = 3*s+x
        W = word(s,x)
        assert W == (1+x*p, 3*p, p*x*(2*s+1), 1+2*p*p-x*p)
        for k in (-3, -1, 0, 1, 2):
            a,b,c,d = mul(L(k*p), W)
            assert a*d-b*c == 1
            assert a+d == 2+(2+3*k)*p*p
        a,b,c,d = corrected(s,x)
        assert (abs(a+d) > 2) == (s <= -2 or s >= 1)

assert corrected(2,1)  == (8,21,-21,-55)    # p = 7
assert corrected(3,2)  == (23,33,-99,-142)   # p = 11
assert corrected(-3,2) == (-13,-21,-21,-34)  # p = -7
```