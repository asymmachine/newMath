**Finite-point interpolation gives idempotents in the quotient, not in general in the original algebra.** The representatives can be constructed by products in the original algebra, with no assumption that a *single* function distinguishes all the points.

### The finite-point theorem

Let \(K\) be a field, \(A\subseteq K^X\) a unital \(K\)-subalgebra, and \((x_i)_{i\in D}\) a family of distinct points indexed by a finite set of cardinality \(n\). Assume that for every \(i\ne j\) there is an \(a_{ij}\in A\) with \(a_{ij}(x_i)\ne a_{ij}(x_j)\). Write
\[
p_i(f)=f(x_i),\qquad \mathfrak m_i=\ker p_i,\qquad
J_D=\bigcap_{i\in D}\mathfrak m_i .
\]
Then joint evaluation induces a canonical \(K\)-algebra isomorphism
\[
                  A/J_D \;\xrightarrow{\ \sim\ }\; K^D,
             \qquad [f]\longmapsto (p_i(f))_{i\in D}.
\]
In particular, \(\dim_K(A/J_D)=n\). In fact the proof works for any commutative \(K\)-algebra with a finite family of characters \(p_i:A\to K\) satisfying the same separation hypothesis.

**Construction and proof.** Regard scalars as constants in \(A\). For \(i\ne j\), set
\[
 b_{ij}
   =\big(p_i(a_{ij})-p_j(a_{ij})\big)^{-1}
      \big(a_{ij}-p_j(a_{ij})1_A\big).
\]
Only a nonzero **field scalar** is inverted; no inverse of a function is required. Since characters fix scalars, \(p_i(b_{ij})=1\) and \(p_j(b_{ij})=0\). Put \(b_{ii}=1_A\) and
\[
                         L_i=\prod_{j\in D} b_{ij}.
\]
At \(x_i\) every factor is one. At \(x_k\) with \(k\ne i\), the factor indexed by \(j=k\) is zero. Thus \(p_k(L_i)=\delta_{ik}\). Given \(v\in K^D\), define
\[
                       T(v)=\sum_{i\in D}v_i L_i .
\]
Then \(p_k(T(v))=v_k\) for every \(k\). This is an explicit \(K\)-linear right inverse to the joint evaluation homomorphism \(P=(p_i)_i\), proving surjectivity. Moreover, \(P(f)=0\) iff \(p_i(f)=0\) for every \(i\), so \(\ker P=J_D\). The induced isomorphism on the quotient has inverse \(v\mapsto[T(v)]\); in particular this inverse, unlike the choice of \(L_i\), is independent of all separators.

Explicitly, \([L_i]\) form a basis: evaluating a linear relation at \(x_k\) kills all coefficients but the \(k\)-th, and \(f-\sum_i p_i(f)L_i\in J_D\) proves spanning. Their multiplication and unit relations are
\[
 [L_i]^2=[L_i],\qquad [L_i][L_j]=0\ (i\ne j),\qquad
 \sum_i[L_i]=[1_A],
\]
since the two sides agree in every coordinate. This includes \(n=0\): the intersection is \(A\), the quotient is zero, and there is exactly one tuple to interpolate.

The qualification about idempotents is essential. Take \(A\) to be the polynomial functions on \(\mathbb C\), with points \(0,1\). The polynomial \(z\) represents the indicator of the second point, but \(z^2-z\) is not the zero function. Nor can a better choice give a global idempotent indicator: the polynomial function algebra on \(\mathbb C\) is a domain, so its only idempotents are \(0,1\).

### Consequence for finite-point ideals

One obtains not just the dimension but the entire interval of ideals **above** \(J_D\). They are exactly
\[
                  J_U=\bigcap_{i\in U}\mathfrak m_i
                     \qquad(U\subseteq D),
\]
with \(U\) unique. Indeed, an ideal \(H\) of \(K^D\) contains the \(i\)-th coordinate indicator whenever it contains a vector \(v\) with \(v_i\ne0\): multiply \(v\) by that indicator and scale by \(v_i^{-1}\). Consequently \(H\) is precisely the span of the indicators at the coordinates on which it is not identically zero. Pull back along \(P\), taking \(U\) to be the complementary set of coordinates. Distinct subsets give distinct ideals, witnessed by the \(L_i\). In particular, the only maximal ideals containing \(J_D\) are the \(\mathfrak m_i\), and \(J_D\) itself is not maximal for \(n>1\).

### Application to the supplied PR

In `GlobalMaximalIdeal.lean`, use the namespace `TauCeti.holomorphicStructureSheaf`. For
\[
 A=(\texttt{holomorphicStructureSheaf I X}).\texttt{obj.obj}\,(\texttt{op}\,\top),
\]
the exact kernel identification needed is `mem_globalVanishingIdeal_iff`: the value of a global section \(s\) at \(x\) is written `s ⟨x, trivial⟩`. One can take the character to be the quotient map followed by `quotientGlobalVanishingIdealAlgEquiv I X x`; `quotientGlobalVanishingIdealAlgEquiv_mk` identifies that composite with evaluation. This avoids mistaking the stalk map `eval` for a map with domain \(A\).

Under the hypotheses of `globalVanishingIdeal_injective` (finite-dimensional complex model, boundaryless \(I\), `[IsManifold I 1 X]`, `[IsSteinManifold I X]`, with the charted-space assumptions of that theorem), the characters at distinct points separate in exactly the sense needed above. Indeed, if every global section had equal values at \(x_i,x_j\), then `mem_globalVanishingIdeal_iff` would give equality of their ideals by extensionality, contradicting injectivity. Alternatively, the proof in the diff explicitly obtains a separating function from `IsSteinManifold.exists_mdifferentiable_apply_ne` and bundles a shifted function as a section. Thus the products \(L_i\) are **global holomorphic sections**, and for every injective \(x:\mathrm{Fin}(n)\to X\),
\[
 A\Big/\bigcap_{i:\mathrm{Fin}(n)}
       \texttt{globalVanishingIdeal}\ I\ X\ (x_i)
       \ \cong_{\mathbb C}\ \mathbb C^{\mathrm{Fin}(n)}.
\]
The same argument uses `globalVanishingIdeal_modelSpace_injective` on a complex normed model space. By `vanishingIdeal_single_one_top`, each factor ideal in the intersection is also the global multiplicity-one vanishing ideal of that single point. No jet interpolation or identification involving higher multiplicities is needed.

For \(n=1\) the dimension statement recovers `finrank_quotient_globalVanishingIdeal`. The API in `CodimensionOne.lean`, notably `Ideal.finrank_quotient_eq_one_iff_existsUnique_algHom` and `TauCeti.algHomEquivIdealFinrankQuotientEqOne`, concerns a **single** scalar-valued character. For \(n>1\) the new kernel is instead the kernel of a product-valued map; its quotient has orthogonal nonzero idempotents and is not a field. Nor does the argument classify arbitrary codimension-\(n\) ideals. The supplied reviews JSON has empty `comments` and `reviews`; these comparisons are to the supplied diff, not to an inferred reviewer request.

### Standalone Lean core

The file below targets Lean 4.33.1 with matching Mathlib. It works first with characters so that the same product proof applies to bundled global sections without identifying their type definitionally with a subalgebra of a function type. The last theorem specializes to an actual `Subalgebra K (X → K)`. No TauCeti imports or compilation claim; no compiler log was supplied.

```lean
import Mathlib

open scoped BigOperators

namespace FinitePointInterpolation

noncomputable section

variable {K A ι : Type*} [Field K] [CommRing A] [Algebra K A]

def normalize (p q : A →ₐ[K] K) (a : A) : A :=
  algebraMap K A ((p a - q a)⁻¹) * (a - algebraMap K A (q a))

theorem normalize_left (p q : A →ₐ[K] K) (a : A) (h : p a ≠ q a) :
    p (normalize p q a) = 1 := by
  simp [normalize, AlgHom.commutes, sub_ne_zero.mpr h]

theorem normalize_right (p q : A →ₐ[K] K) (a : A) :
    q (normalize p q a) = 0 := by
  simp [normalize, AlgHom.commutes]

variable (ev : ι → A →ₐ[K] K)

def Separates : Prop :=
  ∀ i j : ι, i ≠ j → ∃ a : A, ev i a ≠ ev j a

def joint : A →ₐ[K] (ι → K) where
  toFun a i := ev i a
  map_zero' := funext fun i => (ev i).map_zero
  map_one' := funext fun i => (ev i).map_one
  map_add' a b := funext fun i => (ev i).map_add a b
  map_mul' a b := funext fun i => (ev i).map_mul a b
  commutes' c := funext fun i => (ev i).commutes c

theorem ker_joint :
    RingHom.ker (joint ev) = ⨅ i, RingHom.ker (ev i) := by
  ext a
  rw [RingHom.mem_ker, Ideal.mem_iInf]
  constructor
  · intro h i
    exact RingHom.mem_ker.mpr (congrFun h i)
  · intro h
    exact funext fun i => RingHom.mem_ker.mp (h i)

section Products

variable [d : DecidableEq ι] (sep : Separates ev)

def factor (i j : ι) : A :=
  if h : i = j then 1
  else normalize (ev i) (ev j) (Classical.choose (sep i j h))

theorem factor_left (i j : ι) : ev i (factor ev sep i j) = 1 := by
  by_cases h : i = j
  · simp [factor, h]
  · rw [factor, dif_neg h]
    exact normalize_left _ _ _ (Classical.choose_spec (sep i j h))

theorem factor_right {i j : ι} (h : i ≠ j) :
    ev j (factor ev sep i j) = 0 := by
  simp only [factor, dif_neg h, normalize_right]

variable [t : Fintype ι]
include d t sep

def lagrange (i : ι) : A :=
  ∏ j : ι, factor ev sep i j

theorem lagrange_apply (i k : ι) :
    ev k (lagrange ev sep i) = if i = k then 1 else 0 := by
  rw [lagrange, map_prod]
  by_cases h : i = k
  · subst k
    simp [factor_left]
  · rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (factor_right ev sep h)

theorem lagrange_idem_mod (i : ι) :
    lagrange ev sep i * lagrange ev sep i - lagrange ev sep i ∈
      (⨅ k, RingHom.ker (ev k)) := by
  apply Ideal.mem_iInf.mpr
  intro k
  change ev k (lagrange ev sep i * lagrange ev sep i - lagrange ev sep i) = 0
  by_cases h : i = k <;> simp [lagrange_apply, h]

def interpolate (v : ι → K) : A :=
  ∑ i : ι, algebraMap K A (v i) * lagrange ev sep i

theorem interpolate_apply (v : ι → K) (k : ι) :
    ev k (interpolate ev sep v) = v k := by
  rw [interpolate, map_sum]
  calc
    _ = ev k (algebraMap K A (v k) * lagrange ev sep k) := by
      apply Finset.sum_eq_single k
      · intro i _ hik
        simp [lagrange_apply, hik]
      · simp
    _ = v k := by simp [lagrange_apply, AlgHom.commutes]

theorem interpolate_rightInverse :
    Function.RightInverse (interpolate ev sep) (joint ev) := by
  intro v
  exact funext (interpolate_apply ev sep v)

theorem joint_surjective : Function.Surjective (joint ev) :=
  (interpolate_rightInverse ev sep).surjective

def quotientEquiv :
    (A ⧸ (⨅ i, RingHom.ker (ev i))) ≃ₐ[K] (ι → K) := by
  rw [← ker_joint ev]
  exact Ideal.quotientKerAlgEquivOfRightInverse
    (interpolate_rightInverse ev sep)

theorem quotient_finrank :
    Module.finrank K (A ⧸ (⨅ i, RingHom.ker (ev i))) = Fintype.card ι := by
  calc
    _ = Module.finrank K (ι → K) :=
      (quotientEquiv ev sep).toLinearEquiv.finrank_eq
    _ = Fintype.card ι := by simp [Module.finrank_pi]

end Products

def point {X : Type*} (B : Subalgebra K (X → K)) (x : X) : B →ₐ[K] K where
  toFun f := (f : X → K) x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem finite_points {X : Type*} [Fintype ι]
    (B : Subalgebra K (X → K)) (x : ι → X) (hx : Function.Injective x)
    (hs : ∀ i j : ι, x i ≠ x j →
      ∃ f : B, (f : X → K) (x i) ≠ (f : X → K) (x j)) :
    Function.Surjective (fun (f : B) (i : ι) => (f : X → K) (x i)) ∧
      Module.finrank K (B ⧸ (⨅ i, RingHom.ker (point B (x i)))) =
        Fintype.card ι := by
  classical
  let e : ι → B →ₐ[K] K := fun i => point B (x i)
  have he : Separates e := by
    intro i j hij
    exact hs i j (fun h => hij (hx h))
  exact ⟨joint_surjective e he, quotient_finrank e he⟩

end

end FinitePointInterpolation
```