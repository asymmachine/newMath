Write \(E_t=\texttt{TauCeti.qChar}\ q\ t\ z\) at fixed \(z\), and \(F_z(s,t)=E_sE_t/E_{st}\), exactly the ratio in `TauCeti.qChar_tensorFactor_mul_left`, with totalized division. **The pointwise cocycle fails precisely when exactly one of \(cdz,dez\) hits the theta divisor and none of \(z,cz,dz,ez,cdez\) hits it.** There is a rational-parameter example over \(\mathbb C\) in which the two sides are exactly \(0\) and \(-1\).

### Fixed-point criterion and minimal exclusion

In `TotalizedCocycle.sharp_cocycle`, substitute, **in declaration order**,
\[
(a,b,c,ab,bc,abc)=(E_c,E_d,E_e,E_{cd},E_{de},E_{cde}).
\]
In particular `ab` is the *independent scalar* \(E_{cd}\), not \(E_cE_d\). Up to associativity of parameter multiplication, the theorem gives
\[
\begin{aligned}
 F_z(c,d)F_z(cd,e)=F_z(d,e)F_z(c,de)
 \quad\Longleftrightarrow\quad
 E_{cde}=0\ \lor\ E_cE_dE_e=0\ \lor\
 (E_{cd}\ne0\ \leftrightarrow\ E_{de}\ne0).
\end{aligned}
\]
This step needs no norm bound or nonvanishing assumptions.

For the divisor form, assume a complete normed field, \(\|q\|<1\), and \(q,c,d,e,z\ne0\). Write
\[
 D=-q^{\mathbb Z},\qquad D_t=\{w\ne0:tw\in D\},\qquad
 H=D_1\cup D_c\cup D_d\cup D_e\cup D_{cde}.
\]
By `TauCeti.qChar_def` and `TauCeti.multTheta_eq_zero_iff`,
\[
 E_t=0\quad\Longleftrightarrow\quad z\in D_1\ \lor\ z\in D_t
 \qquad(t\ne0).
\]
Indeed a totalized quotient is zero if either input is zero, and nonzero if both are nonzero. On \(H\) both cocycle products are zero. Off \(H\), the first two disjuncts of the scalar criterion are false, and the last says precisely \(z\in D_{cd}\leftrightarrow z\in D_{de}\). Thus the **minimal set to delete** from the punctured domain is
\[
 \boxed{\ (D_{cd}\mathbin{\triangle}D_{de})\setminus H\ }.
\]
This describes the maximal *equality* domain, not just the domain of nonzero factors. For instance, if both intermediate arguments hit \(D\), equality holds with both sides zero. Each \(D_t=-t^{-1}q^{\mathbb Z}\) is a coset, so if \(c/e\in q^{\mathbb Z}\), the two intermediate divisors coincide and there is nothing to delete. If they are distinct, they are disjoint, and only those intermediate cosets not already covered by \(H\) must be deleted.

### An exact \(0\ne-1\) example

Work over \(\mathbb C\), with the rational reals
\[
 q=\tfrac12,\qquad z=3,\qquad c=-3,\qquad d=e=\tfrac19 .
\]
All required scalars are nonzero and \(\|q\|=1/2<1\). The divisor is \(D=-2^{\mathbb Z}\). The placements are
\[
\begin{array}{c|rrrrrrr}
 t&1&c&d&e&cd&de&cde\\ \hline
 tz&3&-9&1/3&1/3&-1&1/27&-1/9\\
 tz\in D&\mathrm{no}&\mathrm{no}&\mathrm{no}&\mathrm{no}&
 \mathrm{yes}&\mathrm{no}&\mathrm{no}.
\end{array}
\]
Positive reals miss \(D\); \(8<9<16\) excludes \(9\) from \(2^{\mathbb Z}\), hence also its reciprocal; and \(-1=-q^0\). In particular \(E_{cd}=0\) by totalized division, whereas \(E_{de}\) and \(E_c\) are nonzero.

To compute the surviving side, put \(\Theta=\texttt{multTheta}\ q\). `TauCeti.multTheta_inv` at \(3\) and at \(-9\) gives
\[
 \Theta(1/3)=\Theta(3)/3,\qquad \Theta(-1/9)=-\Theta(-9)/9.
\]
The table licenses division by all three of \(\Theta(3),\Theta(1/3),\Theta(-9)\). Hence \(E_d=E_e=3\) and \(E_{cde}=-9E_c\). The actual source expressions now evaluate to
\[
 \underbrace{F_z(c,d)F_z(cd,e)}_{(E_cE_d/0)(0E_e/E_{cde})}=0,
 \qquad
 F_z(d,e)F_z(c,de)=\frac{9}{E_{de}}\frac{E_c E_{de}}{-9E_c}=-1 .
\]

**Why the meromorphic cocycle still holds.** On \(\mathbb C^\times\), `TauCeti.meromorphicOn_qChar` and `TauCeti.meromorphicOn_qChar_tensorFactor` give meromorphicity. More specifically, `TauCeti.meromorphicOrderAt_multTheta` gives order one on \(D\) and zero off it, and `TauCeti.meromorphicOrderAt_qChar` gives the finite order
\[
 \operatorname{ord}_z E_t=\mathbf 1_{D_1}(z)-\mathbf 1_{D_t}(z)
\]
where here \(E_t\) denotes the function of the variable. Thus each \(E_t\) for \(t\ne0\) is a **nonzero meromorphic germ**, even where its totalized value is zero. In the field of meromorphic germs both products therefore cancel to \(E_cE_dE_e/E_{cde}\). This proves the germ identity; meromorphicity alone would not prove it. At the example, \(E_{cd}\) has order \(-1\) and all five other character germs in the substitution have order zero. The left tensor factors have orders \(+1\) and \(-1\); their product extends with value \(-1\), as computed from the regular right side. Multiplying their totalized point values instead gives zero.

### Lean wrapper candidate

The following declarations are new wrappers, assuming the two supplied files are imported. The first proof uses the parent theorem directly; the second wrapper converts its conclusion to divisor placement. No compilation log is supplied or claimed.

```lean
namespace TauCeti
noncomputable section

variable {K : Type*} [NormedField K]

abbrev tcTensorAt (q z s t : K) : K :=
  qChar q s z * qChar q t z / qChar q (s * t) z

theorem tcTensorAt_cocycle_iff (q c d e z : K) :
    tcTensorAt q z c d * tcTensorAt q z (c * d) e =
        tcTensorAt q z d e * tcTensorAt q z c (d * e) ↔
      qChar q (c * d * e) z = 0 ∨
      qChar q c z * qChar q d z * qChar q e z = 0 ∨
      (qChar q (c * d) z ≠ 0 ↔ qChar q (d * e) z ≠ 0) := by
  simpa only [tcTensorAt, mul_assoc c d e] using
    (TotalizedCocycle.sharp_cocycle
      (qChar q c z) (qChar q d z) (qChar q e z)
      (qChar q (c * d) z) (qChar q (d * e) z) (qChar q (c * d * e) z))

def tcHit (q t z : K) : Prop := ∃ k : ℤ, t * z = -(q ^ k)

variable [CompleteSpace K]

private theorem tcChar_zero_iff {q t z : K} (hq : ‖q‖ < 1)
    (hq₀ : q ≠ 0) (ht : t ≠ 0) (hz : z ≠ 0) :
    qChar q t z = 0 ↔ tcHit q 1 z ∨ tcHit q t z := by
  unfold qChar tcHit
  rw [one_mul, ← multTheta_eq_zero_iff hq hq₀ hz,
    ← multTheta_eq_zero_iff hq hq₀ (mul_ne_zero ht hz)]
  by_cases h : multTheta q z = 0
  · simp [h]
  by_cases h' : multTheta q (t * z) = 0
  · simp [h']
  simp [h, h', div_ne_zero h h']

theorem tcTensorAt_cocycle_iff_hit {q c d e z : K} (hq : ‖q‖ < 1)
    (hq₀ : q ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hz : z ≠ 0) :
    tcTensorAt q z c d * tcTensorAt q z (c * d) e =
        tcTensorAt q z d e * tcTensorAt q z c (d * e) ↔
      tcHit q 1 z ∨ tcHit q c z ∨ tcHit q d z ∨ tcHit q e z ∨
      tcHit q (c * d * e) z ∨ (tcHit q (c * d) z ↔ tcHit q (d * e) z) := by
  classical
  rw [tcTensorAt_cocycle_iff]
  simp only [ne_eq, mul_eq_zero,
    tcChar_zero_iff hq hq₀ hc hz, tcChar_zero_iff hq hq₀ hd hz,
    tcChar_zero_iff hq hq₀ he hz,
    tcChar_zero_iff hq hq₀ (mul_ne_zero hc hd) hz,
    tcChar_zero_iff hq hq₀ (mul_ne_zero hd he) hz,
    tcChar_zero_iff hq hq₀ (mul_ne_zero (mul_ne_zero hc hd) he) hz] <;> tauto

end
end TauCeti
```