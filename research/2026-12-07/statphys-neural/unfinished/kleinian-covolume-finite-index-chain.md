I used the supplied `pr55028.diff`. The supplied review list is `[]`; there is no reviewer comment to resolve in it. The ratio API visible in this source is **not** a declaration returning a `ℚ`: it is `Subgroup.Commensurable.relIndex_mul_covolume_eq`, an equality in `ℝ≥0∞` with two natural-number coefficients. The order of those coefficients matters below. I have no independent live-head check or Lean run log.

## A finite-tower commensurator degree formula

Write \(V(U)=\operatorname{covolume}(U,\mathbb H^3,\mathrm{volume})\). Let \(R\) be a cofinite Kleinian group in the sense of `Subgroup.IsCofiniteKleinian`. Take **two** finite-index towers, allowing either tower to have length zero:
\[
 A=A_s\le \cdots\le A_0=R,\qquad B=B_t\le\cdots\le B_0=R.
\]
Put
\[
 P=\prod_{i=1}^s[A_{i-1}:A_i],\qquad
 Q=\prod_{j=1}^t[B_{j-1}:B_j].
\]
Let \(g\) commensurate \(R\), i.e. \(R\) and \(gRg^{-1}\) are commensurable. Define
\[
 L=gBg^{-1},\qquad J=A\cap L,\qquad m=[A:J],\qquad n=[L:J].
\]
Then \(m,n\) are finite positive integers, and
\[
 \boxed{\quad mP=nQ,\qquad
 \frac{V(A)}{V(L)}=\frac{P}{Q}=\frac{n}{m}.\quad}                     \tag{1}
\]
The divisions in (1) can all be taken in `ℝ≥0∞`. In the PR's notation, \(m=\texttt{L.relIndex A}\) and \(n=\texttt{A.relIndex L}\), **not** the other way around.

In particular, the quotient \(n/m\) is independent of the commensurator element used to move **just the second** bottom subgroup. The individual degrees need not be independent of it. More precisely, for \(d=\gcd(P,Q)\) there is a positive integer \(k\) such that
\[
 (m,n)=k(Q/d,P/d),\qquad
 V(J)=k\,\operatorname{lcm}(P,Q)\,V(R).                              \tag{2}
\]
For \(A=B\) this gives equal left and right degrees for every such correspondence on the finite cover, without requiring \(g\) to normalize the cover subgroup. For \(A\ne B\) it prescribes the *reduced pair* of degrees. This is a consequence not stated in the supplied diff; it is not just index multiplication in a nested chain, since \(A,L\) need not be nested and conjugation moves one of them.

**Proof.** Set \(x=V(R)\). The field `Subgroup.IsCofiniteKleinian.discreteTopology` and `TauCeti.UpperHalfSpace.covolume_pos` give \(x\ne0\); the other field `covolume_ne_top` gives \(x\ne\infty\). Discreteness descends at every step (`DiscreteTopology.of_subset` as used in the PR). The instances `TauCeti.UpperHalfSpace.countable_of_discrete` and `TauCeti.UpperHalfSpace.hasFundamentalDomain_of_discrete` thus apply to each parent of a tower edge. Starting with the empty product \(1\), apply `MeasureTheory.covolume_eq_index_mul_covolume` at each edge. This gives
\[
 V(A)=P x,\qquad V(B)=Q x.
\]
All the factors in \(P,Q\) are nonzero because the quotient coset sets are finite and nonempty. `MeasureTheory.covolume_conjAct_smul` gives \(V(L)=Qx\); \(L\) is discrete. In particular all three volumes in these equalities are finite and positive.

For the group step, inclusion of finite index implies commensurability: the intersection is the smaller group, with indices the given index and \(1\). Thus \(A\) is commensurable with \(R\). Conjugation bijects the coset sets at each edge of the \(B\)-tower by \(bB_j\mapsto (gbg^{-1})(gB_jg^{-1})\), with inverse conjugation by \(g^{-1}\). Hence \(L\) is commensurable with \(gRg^{-1}\). By transitivity and the assumption on \(g\), \(A\) is commensurable with \(L\). An alternative used in the code is to detect finite index of \(L\le gRg^{-1}\) by `MeasureTheory.covolume_ne_top_iff_of_le`; this does not require any subgroup-map/relative-index rewrite API.

Now apply `Subgroup.Commensurable.relIndex_mul_covolume_eq` to \(A,L\). Its left side is \(m V(A)\), its right side \(n V(L)\), and its proof identifies both with \(V(J)\). Substitution gives \((mP)x=(nQ)x\). Multiplication by \(x^{-1}\) is legitimate **because of both** inequalities on \(x\). Injectivity of the natural-number cast gives \(mP=nQ\) in \(\mathbb N\). The denominator \(V(L)=Qx\) is also nonzero and not top, proving the two divided forms in (1). Finally write \(P=dp,\ Q=dq\). Then \(mp=nq\) and \(\gcd(p,q)=1\), whence \(q\mid m\); putting \(m=kq\) gives \(n=kp\). Substitution into \(V(J)=mPx\) proves (2).

There is also **simultaneous** subgroup-conjugation invariance: conjugate both towers by \(z\) and replace \(g\) by \(zgz^{-1}\). The new \(L,J\) are exactly \(zLz^{-1},zJz^{-1}\), since conjugation is a bijection preserving intersections. The same coset bijections preserve every factor, now including \(m,n\) individually, and conjugation preserves every covolume. This differs from the one-sided invariance in (1).

## Standalone Lean core

Here is `ChainCovol.lean`, targeting Lean 4.33.1 with Mathlib. The group data are actual `Subgroup`s, `IsFiniteRelIndex` proofs, towers, and a `ConjAct` action, not numbers supplied with a hypothesis \(mP=nQ\). `Rules.edge` is the single-inclusion covolume law. Even the equation for the intersection is *derived* in this version. `detect` is the forward finite-index test from the PR. Its purpose is to obtain commensurability at the bottom from a commensurator hypothesis **at the root**. The two inequalities used in each ENNReal cancellation are explicit.

```lean
import Mathlib

open scoped ENNReal Pointwise
open MeasureTheory

namespace ChainCovol

universe u
variable {G : Type u} [Group G]

inductive Tower {G : Type u} [Group G] (R : Subgroup G) :
    Subgroup G → Type u where
  | root : Tower R R
  | step (A B : Subgroup G) (prev : Tower R B)
      (inc : A ≤ B) (fin : A.IsFiniteRelIndex B) : Tower R A

structure Rules (D : Subgroup G → Prop) (v : Subgroup G → ℝ≥0∞) : Prop where
  lower : ∀ {A B : Subgroup G}, A ≤ B → D B → D A
  edge : ∀ {A B : Subgroup G}, D B → A ≤ B → A.IsFiniteRelIndex B →
    v A = (A.relIndex B : ℝ≥0∞) * v B

private theorem edgeComm {A B : Subgroup G} (i : A ≤ B)
    (f : A.IsFiniteRelIndex B) : A.Commensurable B := by
  have ht : B.subgroupOf A = ⊤ := by
    apply top_unique
    intro x _
    exact i x.property
  refine ⟨f, ⟨?_⟩⟩
  simp [Subgroup.relIndex, ht]

namespace Tower

variable {R A : Subgroup G}

noncomputable def wt (t : Tower R A) : ℕ :=
  match t with
  | .root => 1
  | .step C B prev _ _ => C.relIndex B * wt prev

theorem wt0 (t : Tower R A) : t.wt ≠ 0 := by
  induction t with
  | root => simp [wt]
  | step C B prev i f ih => exact mul_ne_zero f.relIndex_ne_zero ih

theorem leRoot (t : Tower R A) : A ≤ R := by
  induction t with
  | root => exact le_rfl
  | step C B prev i f ih => exact le_trans i ih

theorem lowerComm {S : Subgroup G} (t : Tower R A)
    (h : R.Commensurable S) : A.Commensurable S := by
  induction t with
  | root => exact h
  | step C B prev i f ih => exact (edgeComm i f).trans ih

theorem eval (t : Tower R A) {D : Subgroup G → Prop}
    {v : Subgroup G → ℝ≥0∞} (r : Rules D v) (hR : D R) :
    D A ∧ v A = (t.wt : ℝ≥0∞) * v R := by
  induction t with
  | root => exact ⟨hR, by simp [wt]⟩
  | step C B prev i f ih =>
    refine ⟨r.lower i ih.1, ?_⟩
    calc
      v C = (C.relIndex B : ℝ≥0∞) * v B := r.edge ih.1 i f
      _ = (C.relIndex B : ℝ≥0∞) * ((prev.wt : ℝ≥0∞) * v R) :=
        congrArg (fun y : ℝ≥0∞ => (C.relIndex B : ℝ≥0∞) * y) ih.2
      _ = _ := by simp only [wt, Nat.cast_mul, mul_assoc]

end Tower

theorem Rules.meetEq {D : Subgroup G → Prop} {v : Subgroup G → ℝ≥0∞}
    (r : Rules D v) {A B : Subgroup G} (ha : D A) (hb : D B)
    (c : A.Commensurable B) :
    (B.relIndex A : ℝ≥0∞) * v A = (A.relIndex B : ℝ≥0∞) * v B := by
  have fa : (A ⊓ B).IsFiniteRelIndex A :=
    ⟨by rw [Subgroup.inf_relIndex_left]; exact c.right.relIndex_ne_zero⟩
  have fb : (A ⊓ B).IsFiniteRelIndex B :=
    ⟨by rw [Subgroup.inf_relIndex_right]; exact c.left.relIndex_ne_zero⟩
  have ea := r.edge ha (show A ⊓ B ≤ A from inf_le_left) fa
  have eb := r.edge hb (show A ⊓ B ≤ B from inf_le_right) fb
  simpa only [Subgroup.inf_relIndex_left, Subgroup.inf_relIndex_right]
    using ea.symm.trans eb

private theorem cast0 {n : ℕ} (h : n ≠ 0) : (n : ℝ≥0∞) ≠ 0 := by
  exact_mod_cast h

private theorem cancelR {a b x : ℝ≥0∞} (x0 : x ≠ 0) (xt : x ≠ ⊤)
    (e : a * x = b * x) : a = b := by
  have k := congrArg (fun y : ℝ≥0∞ => y * x⁻¹) e
  simpa only [mul_assoc, ENNReal.mul_inv_cancel x0 xt, mul_one] using k

private theorem fractions {a b c d : ℝ≥0∞}
    (b0 : b ≠ 0) (bt : b ≠ ⊤) (d0 : d ≠ 0) (dt : d ≠ ⊤)
    (e : a * d = c * b) : a / b = c / d := by
  calc
    a / b = (a * b⁻¹) * (d * d⁻¹) := by
      simp only [div_eq_mul_inv, ENNReal.mul_inv_cancel d0 dt, mul_one]
    _ = (a * d) * (b⁻¹ * d⁻¹) := by ac_rfl
    _ = (c * b) * (b⁻¹ * d⁻¹) := by rw [e]
    _ = (c * d⁻¹) * (b * b⁻¹) := by ac_rfl
    _ = c / d := by
      simp only [div_eq_mul_inv, ENNReal.mul_inv_cancel b0 bt, mul_one]

abbrev conjSub (g : G) (A : Subgroup G) : Subgroup G :=
  ConjAct.toConjAct g • A

private theorem conjMono (g : G) {A B : Subgroup G} (i : A ≤ B) :
    conjSub g A ≤ conjSub g B := by
  rintro x ⟨a, ha, rfl⟩
  exact ⟨a, i ha, rfl⟩

structure Report (v : Subgroup G → ℝ≥0∞) (A L : Subgroup G)
    (p q : ℕ) : Prop where
  comm : A.Commensurable L
  degrees : L.relIndex A * p = A.relIndex L * q
  towerRatio : v A / v L = (p : ℝ≥0∞) / (q : ℝ≥0∞)
  meetRatio : v A / v L = (A.relIndex L : ℝ≥0∞) / (L.relIndex A : ℝ≥0∞)

theorem moved {D : Subgroup G → Prop} {v : Subgroup G → ℝ≥0∞}
    (r : Rules D v) (g : G)
    (good : ∀ {Y : Subgroup G}, D Y → D (conjSub g Y))
    (cv : ∀ {Y : Subgroup G}, D Y → v (conjSub g Y) = v Y)
    (detect : ∀ {X Y : Subgroup G}, D Y → X ≤ Y → v Y ≠ 0 →
      v X ≠ ⊤ → X.IsFiniteRelIndex Y)
    {R A B : Subgroup G} (t : Tower R A) (u : Tower R B)
    (c : R.Commensurable (conjSub g R)) (hR : D R)
    (z : v R ≠ 0) (nt : v R ≠ ⊤) :
    Report v A (conjSub g B) t.wt u.wt := by
  let S := conjSub g R
  let L := conjSub g B
  obtain ⟨hA, eA⟩ := t.eval r hR
  obtain ⟨hB, eB⟩ := u.eval r hR
  have eL : v L = (u.wt : ℝ≥0∞) * v R := (cv hB).trans eB
  have eS : v S = v R := cv hR
  have s0 : v S ≠ 0 := fun h => z (eS.symm.trans h)
  have l0 : v L ≠ 0 := by
    rw [eL]
    exact mul_ne_zero (cast0 u.wt0) z
  have lt' : v L ≠ ⊤ := by simp [eL, ENNReal.mul_eq_top, nt]
  have i : L ≤ S := conjMono g u.leRoot
  have f : L.IsFiniteRelIndex S := detect (good hR) i s0 lt'
  have cas : A.Commensurable S := t.lowerComm c
  have cal : A.Commensurable L := cas.trans (edgeComm i f).symm
  have cross := r.meetEq hA (good hB) cal
  have prod :
      ((L.relIndex A * t.wt : ℕ) : ℝ≥0∞) * v R =
      ((A.relIndex L * u.wt : ℕ) : ℝ≥0∞) * v R := by
    simpa only [eA, eL, Nat.cast_mul, mul_assoc] using cross
  refine ⟨cal, ?_, ?_, ?_⟩
  · have h := cancelR z nt prod
    exact_mod_cast h
  · apply fractions l0 lt' (cast0 u.wt0) (by simp)
    rw [eA, eL]
    ac_rfl
  · apply fractions l0 lt' (cast0 cal.right.relIndex_ne_zero) (by simp)
    exact (mul_comm _ _).trans cross

-- This applies to the two evaluations in Tower.eval WITHOUT cancellation.
theorem singularRatio {x : ℝ≥0∞} (p q : ℕ) (hp : p ≠ 0) (hq : q ≠ 0)
    (hx : x = 0 ∨ x = ⊤) :
    ((p : ℝ≥0∞) * x) / ((q : ℝ≥0∞) * x) = 0 := by
  rcases hx with h | h
  · simp [h, div_eq_mul_inv]
  · rw [h, ENNReal.mul_top (cast0 hp), ENNReal.mul_top (cast0 hq)]
    simp [div_eq_mul_inv]

-- The natural-valued index loses the infinite cardinal.
example {A B : Subgroup G} [Infinite (B ⧸ A.subgroupOf B)] :
    A.relIndex B = 0 := by
  change Nat.card (B ⧸ A.subgroupOf B) = 0
  simp

example : (⊥ : Subgroup (Multiplicative ℤ)).index = 0 := by
  calc
    _ = Nat.card (Multiplicative ℤ) := by exact?
    _ = 0 := by simp

example : (⊤ : ℝ≥0∞) * 1 ≠ (0 : ℝ≥0∞) * 1 := by simp

example (H X : Type*) [Group H] [Countable H] [MulAction H X]
    [MeasurableSpace X] [MeasurableConstSMul H X] :
    covolume H X (0 : Measure X) = 0 := by
  classical
  by_cases h : HasFundamentalDomain H X (0 : Measure X) <;>
    simp [covolume, h]

end ChainCovol
```

Here is the PR-facing specialization (separate file, with the preceding file available as `ChainCovol`). In particular the admissibility predicate in `Rules` is **not** an assertion of multiplicativity for all possibly nondiscrete subgroups.

```lean
import ChainCovol
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.Kleinian.Covolume

open MeasureTheory TauCeti
open scoped ENNReal MatrixGroups Pointwise

namespace ChainCovol.Kleinian

noncomputable def V (U : Subgroup PSL(2, ℂ)) : ℝ≥0∞ :=
  covolume U (UpperHalfSpace ℂ)

private theorem rulesK :
    Rules (fun U : Subgroup PSL(2, ℂ) => DiscreteTopology U) V where
  lower := by
    intro A B i hB
    exact DiscreteTopology.of_subset hB i
  edge := by
    intro A B hB i f
    letI : DiscreteTopology B := hB
    letI : DiscreteTopology A := DiscreteTopology.of_subset hB i
    letI : A.IsFiniteRelIndex B := f
    unfold V
    rw [MeasureTheory.covolume_eq_index_mul_covolume i]

theorem moved_cover_degrees {R A B : Subgroup PSL(2, ℂ)}
    (hR : R.IsCofiniteKleinian) (t : Tower R A) (u : Tower R B)
    (g : PSL(2, ℂ)) (hc : R.Commensurable (conjSub g R)) :
    Report V A (conjSub g B) t.wt u.wt := by
  letI : DiscreteTopology R := hR.discreteTopology
  refine moved rulesK g ?_ ?_ ?_ t u hc hR.discreteTopology
    (TauCeti.UpperHalfSpace.covolume_pos R).ne' hR.covolume_ne_top
  · intro Y hY
    letI : DiscreteTopology Y := hY
    change DiscreteTopology (ConjAct.toConjAct g • Y : Subgroup PSL(2, ℂ))
    infer_instance
  · intro Y hY
    letI : DiscreteTopology Y := hY
    unfold V conjSub
    rw [MeasureTheory.covolume_conjAct_smul]
  · intro X Y hY i nz nt
    letI : DiscreteTopology Y := hY
    have fi := ((MeasureTheory.covolume_ne_top_iff_of_le
      (μ := (volume : Measure (UpperHalfSpace ℂ))) i nz).mp nt).2
    obtain ⟨hn⟩ := fi
    exact ⟨hn⟩

end ChainCovol.Kleinian
```

## Singular cases and counterexamples

* **Zero covolume, even with honest fundamental domains.** Let \(\mathbb Z\) translate \(\mathbb Z\), with the zero measure. For \(R=\mathbb Z,\ A=2\mathbb Z,\ B=R,\ g=1\), take domains \(\{0\},\{0,1\}\) for \(R,A\), respectively. Both have measure zero. Thus \(V(A)/V(R)=0/0=0\) in `ℝ≥0∞`, whereas \(P/Q=2\). Moreover the trivial subgroup has domain all of \(\mathbb Z\), of measure zero, but infinite index. This disproves the forward finite-index test without the `covolume Γ α μ ≠ 0` hypothesis, even with the parent's `HasFundamentalDomain` hypothesis.
* **Infinite index, positive finite parent volume.** Use the same translation action with **counting** measure, \(R=\mathbb Z,\ A=\{0\}\). Now \(V(R)=1,\ V(A)=\infty\). The `ENat.card` coefficient in `MeasureTheory.covolume_eq_card_mul_covolume` is \(\top\); the `ℕ` index is \(0\). Consequently the putative natural-index formula gives \(0\cdot1=0\ne\infty\). More generally the infinite-cardinal product gives \(\infty\) for *every* nonzero parent covolume and \(0\) for zero parent covolume.
* **Zero and top can both destroy commensurator balance itself**, not just the divided notation. Let \(G=\mathbb Z[1/2]\rtimes\langle 2\rangle\) be the countable affine group of maps \(y\mapsto 2^j y+b\). Let \(R\) consist of integer translations and \(g(y)=2y\). Then \(gRg^{-1}\) consists of the even translations, so \(g\) commensurates \(R\). Take both towers empty: \(P=Q=1\), but \(m=2,\ n=1\). For a measure-preserving action take left translation on the discrete space \(G\). Each subgroup has a fundamental domain given by one representative per orbit. For counting measure the two covolumes are both \(\infty\): the exponent \(j\) alone distinguishes infinitely many translation orbits. For zero measure the two covolumes are both \(0\). The PR's cross-product equality holds in each case, but cancellation would give the false equality \(2=1\). This is a counterexample in the **generic action** setting, not a claim about a cofinite Kleinian group. In either singular case `singularRatio` gives the exact divided value \(0\), since `ℝ≥0∞` has both \(0/0=0\) and \(\infty/\infty=0\).

For the actual new Kleinian file, `Subgroup.Commensurable.isCofiniteKleinian_iff` transfers a *predicate*. Formula (1) instead computes degrees of the two finite-index inclusions out of the intersection, up to their one common multiplier, and (2) constrains the intersection volume. By `MeasureTheory.IsFundamentalDomain.covolume_eq_volume` these formulas apply directly to volumes of the measurable domains furnished by `TauCeti.UpperHalfSpace.exists_isFundamentalDomain`. If interpreted on quotients, the degrees are coset degrees (orbifold degrees in the presence of torsion); no everywhere-free manifold covering assumption is needed.