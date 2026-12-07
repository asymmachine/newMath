The strengthening is a **torsion-lift obstruction**, not just a finiteness lemma. At every sufficiently high level of the ray tower, restriction preserves the *exact order* of each torsion automorphism. Moreover, given a lift \(a\) of a finite-level automorphism of order \(d\), there is a unique torsion lift if and only if \(a^d\) is a \(d\)-th power **in the restriction kernel**. Being a \(d\)-th power in the whole tower group would be a vacuous test.

### What the supplied PR proves

In the supplied diff, `PowerRayTower/Torsion.lean` proves
`TauCeti.ClassFieldTheory.exists_isMulTorsionFree_ker_restrictNormalHom_rayTowerField`. Its witness is `max N 2`, where `N` comes from `exists_unitsCongruenceSubgroup_rayTowerModulus_eq_bot`. The private `classMap_eq_one_of_pow_eq_one` uses `TauCeti.GlobalNumberFields.ker_classMap_of_infinitePart_eq_empty` to choose a residue representative, removes the integer-unit ambiguity at the deep level, and applies `Ideal.sub_one_mem_span_pow_mul_of_pow_sub_one_mem` to descend one level. The private `eq_one_of_pow_eq_one_of_val_eq_one` applies this to a compatible family. Passing to a prime-order power then rules out nontrivial torsion in the restriction kernel.

It is **this kernel theorem**, not `TauCeti.ClassFieldTheory.finite_torsion_gal_rayTowerField`, that the application below uses. The latter theorem already proves injectivity locally inside a `Finite.of_injective` proof; extracting that argument alone would not give the lift criterion. Consistent with the supplied review at head `c2013f9`, the application does not read `IsOpen` into the statement of the kernel theorem or use the stronger coprime root conclusion mentioned only in a docstring.

### Algebraic result and its commutativity boundary

Let \(f:G\to Q\) be a group homomorphism, \(K=\ker f\), and assume that the only finite-order element of \(K\) is \(1\).

* **No commutativity:** If \(x\) has finite order, then \((fx)^n=1\) iff \(x^n=1\). Indeed \(x^n\) in the forward implication is a finite-order element of \(K\). In particular \(\operatorname{ord}(fx)=\operatorname{ord}(x)\).
* **No commutativity:** \(f\) is injective on any subgroup \(S\) consisting of finite-order elements. More precisely, for \(fx=fy\), one has \(x=y\) **iff** \(xy^{-1}\) has finite order: the quotient belongs to \(K\), and the converse uses \(xy^{-1}=1\). This is the exact pairwise condition. Commuting finite-order \(x,y\) satisfy it, since their orders have a common multiple killing \(xy^{-1}\). There is no requirement that \(Q\) commute.
* **Abelian source:** For \(A\) abelian, take \(S=T(A)\), the subgroup of *all* finite-order elements. For finite \(Q\) this gives
  \[
  T(A)\hookrightarrow Q,\qquad
  \exp T(A)\mid \exp Q\mid |Q|.
  \]
  More generally the first divisibility works with **any** common annihilator of \(f(S)\). For a torsion-free finite-index subgroup \(H\le A\), take \(f:A\to A/H\); the order bound is \([A:H]\). Neither a splitting nor a torsion-free complement to \(T(A)\) is required.

Here is the lift criterion. Take \(a\in A\), \(d>0\), \((fa)^d=1\). Then
\[
 \bigl(\exists!\,t\in T(A),\ ft=fa\bigr)
 \quad\Longleftrightarrow\quad
 \bigl(\exists k\in K,\ k^d=a^d\bigr).
\]
In the forward direction, order detection gives \(t^d=1\); take \(k=a/t\). In the reverse direction take \(t=a/k\); it maps to \(fa\) and \(t^d=1\). Injectivity on \(T(A)\) proves uniqueness. Commutativity enters the power calculation \((a/k)^d=a^d/k^d\), not the detection of powers in a cyclic subgroup.

In particular there is a choice-independent obstruction. For a surjection \(A\to Q\) of abelian groups write \(B[d]=\{b:b^d=1\}\) and \(K^d=\{k^d:k\in K\}\). There is a sequence exact at the first two groups
\[
 1\longrightarrow A[d]\xrightarrow{f} Q[d]
   \xrightarrow{\partial_d} K/K^d,\qquad
 \partial_d(y)=[a^d]\quad(fa=y).
\]
Indeed a change \(a\mapsto ak\) multiplies \(a^d\) by \(k^d\), products of lifts lift products, and the criterion identifies the kernel. No surjectivity of \(\partial_d\) is asserted. For \(d=\exp Q\) with \(Q\) finite, this gives **\(Q/f(T(A))\hookrightarrow K/K^d\)**: it describes what the torsion embedding can miss.

### Standalone Lean algebra file

The two listings are source for the Lean 4.33.1 target, not a compilation report; no build logs were supplied. The first file needs Mathlib only. `AvoidsTorsion` states the elementwise kernel condition so the arbitrary-group results do not depend on identifying a nonabelian torsion-free group with a group having injective power maps. The embedding is represented by a `MonoidHom` and a proof that this very hom is injective.

```lean
-- TauCeti/GroupTheory/TorsionDetection.lean
import Mathlib

namespace TauCeti.TorsionDetection

section Groups

variable {G Q : Type*} [Group G] [Group Q]

def AvoidsTorsion (H : Subgroup G) : Prop :=
  ∀ ⦃x : G⦄, x ∈ H → IsOfFinOrder x → x = 1

private theorem finiteOrder_of_power {x : G} {d : ℕ}
    (hd : 0 < d) (hx : x ^ d = 1) : IsOfFinOrder x :=
  isOfFinOrder_iff_pow_eq_one.mpr ⟨d, by omega, hx⟩

theorem detect_power (f : G →* Q) (h : AvoidsTorsion f.ker)
    {x : G} (hx : IsOfFinOrder x) (n : ℕ) :
    (f x) ^ n = 1 ↔ x ^ n = 1 := by
  constructor
  · intro he
    have hm : x ^ n ∈ f.ker := by
      rw [MonoidHom.mem_ker, map_pow, he]
    apply h hm
    apply finiteOrder_of_power hx.orderOf_pos
    rw [← pow_mul, Nat.mul_comm n (orderOf x), pow_mul,
      pow_orderOf_eq_one, one_pow]
  · intro he
    rw [← map_pow, he, map_one]

theorem detect_order (f : G →* Q) (h : AvoidsTorsion f.ker)
    {x : G} (hx : IsOfFinOrder x) : orderOf (f x) = orderOf x := by
  apply Nat.dvd_antisymm
  · exact orderOf_dvd_of_pow_eq_one
      ((detect_power f h hx _).2 (pow_orderOf_eq_one x))
  · exact orderOf_dvd_of_pow_eq_one
      ((detect_power f h hx _).1 (pow_orderOf_eq_one (f x)))

theorem eq_of_finiteOrder_div (f : G →* Q) (h : AvoidsTorsion f.ker)
    {x y : G} (he : f x = f y) (hd : IsOfFinOrder (x / y)) : x = y := by
  have hm : x / y ∈ f.ker := by
    rw [MonoidHom.mem_ker, map_div, div_eq_one]
    exact he
  exact div_eq_one.mp (h hm hd)

theorem subgroup_injective (f : G →* Q) (h : AvoidsTorsion f.ker)
    (S : Subgroup G) (hS : ∀ s : S, IsOfFinOrder (s : G)) :
    Function.Injective (f.comp S.subtype) := by
  intro x y he
  change f (x : G) = f (y : G) at he
  exact Subtype.ext (eq_of_finiteOrder_div f h he (hS (x / y)))

private theorem exponent_dvd_of_law {e : ℕ} (he : ∀ g : G, g ^ e = 1) :
    Monoid.exponent G ∣ e := by
  exact?

theorem subgroup_exponent_dvd (f : G →* Q) (h : AvoidsTorsion f.ker)
    (S : Subgroup G) (hS : ∀ s : S, IsOfFinOrder (s : G))
    {e : ℕ} (he : ∀ s : S, (f (s : G)) ^ e = 1) :
    Monoid.exponent S ∣ e := by
  apply exponent_dvd_of_law
  intro s
  apply Subtype.ext
  exact (detect_power f h (hS s) e).1 (he s)

end Groups

section AbelianSource

variable {A Q : Type*} [CommGroup A] [Group Q]

theorem avoids_of_free (H : Subgroup A) (hH : IsMulTorsionFree H) :
    AvoidsTorsion H := by
  intro x hx ht
  have ht' : IsOfFinOrder (⟨x, hx⟩ : H) :=
    Submonoid.isOfFinOrder_coe.mp ht
  have he : (⟨x, hx⟩ : H) = 1 := by
    by_contra hn
    exact isMulTorsionFree_iff_not_isOfFinOrder.mp hH hn ht'
  exact Subgroup.mk_eq_one.mp he

def torsionHom (f : A →* Q) : CommGroup.torsion A →* Q :=
  f.comp (CommGroup.torsion A).subtype

theorem torsionHom_injective (f : A →* Q) (h : AvoidsTorsion f.ker) :
    Function.Injective (torsionHom f) :=
  subgroup_injective f h (CommGroup.torsion A)
    (fun s => (CommGroup.mem_torsion _).mp s.property)

theorem exponent_bounds [Finite Q] (f : A →* Q) (h : AvoidsTorsion f.ker) :
    Monoid.exponent (CommGroup.torsion A) ∣ Monoid.exponent Q ∧
      Monoid.exponent Q ∣ Nat.card Q := by
  constructor
  · apply subgroup_exponent_dvd f h (CommGroup.torsion A)
      (fun s => (CommGroup.mem_torsion _).mp s.property)
    intro s
    exact Monoid.pow_exponent_eq_one _
  · apply exponent_dvd_of_law
    classical
    letI := Fintype.ofFinite Q
    intro q
    rw [Nat.card_eq_fintype_card]
    exact pow_card_eq_one q

theorem unique_lift_iff (f : A →* Q) (h : AvoidsTorsion f.ker)
    (a : A) {d : ℕ} (hd : 0 < d) (ha : (f a) ^ d = 1) :
    (∃! t : CommGroup.torsion A, torsionHom f t = f a) ↔
      ∃ k : f.ker, (k : A) ^ d = a ^ d := by
  constructor
  · rintro ⟨t, ht, _⟩
    change f (t : A) = f a at ht
    have htd : (t : A) ^ d = 1 :=
      (detect_power f h ((CommGroup.mem_torsion _).mp t.property) d).1
        (by rw [ht, ha])
    have hm : a / (t : A) ∈ f.ker := by
      rw [MonoidHom.mem_ker, map_div, div_eq_one]
      exact ht.symm
    refine ⟨⟨a / (t : A), hm⟩, ?_⟩
    change (a / (t : A)) ^ d = a ^ d
    rw [div_pow, htd, div_one]
  · rintro ⟨k, hk⟩
    have hp : (a / (k : A)) ^ d = 1 := by
      rw [div_pow, div_eq_one]
      exact hk.symm
    let t : CommGroup.torsion A :=
      ⟨a / (k : A), (CommGroup.mem_torsion _).mpr (finiteOrder_of_power hd hp)⟩
    have ht : torsionHom f t = f a := by
      change f (a / (k : A)) = f a
      rw [map_div, MonoidHom.mem_ker.mp k.property, div_one]
    exact ⟨t, ht, fun u hu => torsionHom_injective f h (hu.trans ht.symm)⟩

theorem avoids_quotient_kernel (H : Subgroup A) (hH : IsMulTorsionFree H) :
    AvoidsTorsion (QuotientGroup.mk' H).ker := by
  have hk : (QuotientGroup.mk' H).ker = H := by exact?
  rw [hk]
  exact avoids_of_free H hH

-- Finiteness of A/H is the finite-index hypothesis; Nat.card (A ⧸ H)
-- is the subgroup index. The hom in the conclusion is the quotient map
-- restricted to torsion, not a noncanonical injection of finite types.
theorem quotient_detection (H : Subgroup A) [Finite (A ⧸ H)]
    (hH : IsMulTorsionFree H) :
    Function.Injective (torsionHom (QuotientGroup.mk' H)) ∧
      Monoid.exponent (CommGroup.torsion A) ∣ Monoid.exponent (A ⧸ H) ∧
      Monoid.exponent (A ⧸ H) ∣ Nat.card (A ⧸ H) := by
  have h := avoids_quotient_kernel H hH
  exact ⟨torsionHom_injective _ h, exponent_bounds _ h⟩

end AbelianSource

end TauCeti.TorsionDetection
```

### Application to the actual restriction homomorphism

Write \(G=\operatorname{Gal}(K(p^\infty\mathfrak f)/K)\), \(\Delta=T(G)\), and \(\rho_n\) for restriction to \(K(p^n\mathfrak f)\). The following client gives a **single threshold valid for all the conclusions**. Via `rayClassArtinEquiv`, its numerical bound is
\[
 \exp\Delta\ \mid\ \exp\mathrm{Cl}_{p^n\mathfrak f}\
              \mid\ |\mathrm{Cl}_{p^n\mathfrak f}|
 \qquad(n\ge n_0).
\]
The last clause tests the fibre of \(\rho_n a\) using its *own order*, not the potentially much larger ray class number.

```lean
import TauCeti.GroupTheory.TorsionDetection
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.PowerRayTower.Torsion

open IntermediateField NumberField TauCeti.GlobalNumberFields
open TauCeti.TorsionDetection
open scoped IsMulCommutative

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] (p : ℕ) [NeZero p] (𝔣 : Modulus K)

theorem exists_torsion_detection_rayTowerField [Finite (𝓞 K)ˣ]
    (hp : p ≠ 1) (h𝔣 : 𝔣.infinitePart = ∅) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      let ρ := (inclusion (rayClassField_le_rayTowerField p 𝔣 n)).restrictNormalHom
      Function.Injective (torsionHom ρ) ∧
        Monoid.exponent (CommGroup.torsion Gal(rayTowerField p 𝔣/K)) ∣
          Monoid.exponent Gal(rayClassField (rayTowerModulus p 𝔣 n)/K) ∧
        Monoid.exponent Gal(rayClassField (rayTowerModulus p 𝔣 n)/K) ∣
          Nat.card Gal(rayClassField (rayTowerModulus p 𝔣 n)/K) ∧
        ∀ a : Gal(rayTowerField p 𝔣/K),
          (∃! t : CommGroup.torsion Gal(rayTowerField p 𝔣/K),
            torsionHom ρ t = ρ a) ↔
          ∃ k : ρ.ker, (k : Gal(rayTowerField p 𝔣/K)) ^ orderOf (ρ a) =
            a ^ orderOf (ρ a) := by
  obtain ⟨n₀, h₀⟩ :=
    exists_isMulTorsionFree_ker_restrictNormalHom_rayTowerField p 𝔣 hp h𝔣
  refine ⟨n₀, ?_⟩
  intro n hn
  let ρ := (inclusion (rayClassField_le_rayTowerField p 𝔣 n)).restrictNormalHom
  have h : AvoidsTorsion ρ.ker := avoids_of_free ρ.ker (h₀ n hn)
  letI : Finite Gal(rayClassField (rayTowerModulus p 𝔣 n)/K) :=
    Finite.of_equiv _ (rayClassArtinEquiv (rayTowerModulus p 𝔣 n)).toEquiv
  obtain ⟨he, hc⟩ := exponent_bounds ρ h
  refine ⟨torsionHom_injective ρ h, he, hc, ?_⟩
  intro a
  have ht : IsOfFinOrder (ρ a) := by exact?
  exact unique_lift_iff ρ h a ht.orderOf_pos (pow_orderOf_eq_one _)

end TauCeti.ClassFieldTheory
```

### Failure and sharpness tests

* **Nonabelian failure even with abelian kernel and quotient.** Take \(G=\mathbb Z\rtimes\{1,-1\}\), with product \((b,s)(c,t)=(b+sc,st)\), and project to the sign. The kernel is infinite cyclic of index two. Every \((b,-1)\) squares to \((0,1)\), so the one nonidentity quotient element has infinitely many torsion lifts. For \(b\ne c\), their product is the nonzero translation \((b-c,1)\), of infinite order. Thus the torsion elements are not a subgroup, and even **setwise** injectivity on all torsion fails. Exact order detection for each individual reflection still holds.
* **Abelian failure of existence.** For \(\mathbb Z\to\mathbb Z/m\), \(m>1\), take \(a=1\), \(d=m\), in additive notation. Then \(ma=m\) belongs to \(K=m\mathbb Z\) but not to \(mK=m^2\mathbb Z\). The generator has no torsion lift. This distinguishes the power-in-the-kernel test from mere membership in the kernel.
* **Sharp bound.** For \(\mathbb Z\times C_m\to C_m\) the torsion restriction is an isomorphism, so both exponent divisibilities can be equalities.

For the ray tower the threshold remains existential, as in the source. The result bounds torsion and tests a proposed fibre; it does not compute the least good level, assert that all finite-level ray classes lift to torsion, or give a splitting of the tower group.