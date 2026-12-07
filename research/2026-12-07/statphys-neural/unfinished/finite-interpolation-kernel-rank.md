Let \(K\) be a field, \(A\) a commutative unital \(K\)-algebra, and \(S\) a finite index set of cardinality \(n\). The finite-point analogue of the PR’s codimension-one characterization is **split quotient**, not just codimension \(n\):
\[
 A/J \simeq_{K\text{-alg}} K^S
 \quad\Longleftrightarrow\quad
 J=\bigcap_{i\in S}\ker\chi_i
 \text{ for an injective family }\chi:S\longrightarrow\operatorname{Hom}_{K\text{-alg}}(A,K).
\]
In this statement the *set* of characters on the right is determined by \(J\); its indexing is not. No algebraic closure, infinitude of \(K\), or finite generation of \(A\) is required.

### Separators and the full quotient

Write \(\bar c=1_Ac\) for the image of \(c\in K\). Given \(p\ne q\), take any \(a\) with \(p(a)\ne q(a)\). Set
\[
 b(p,q;a)=\overline{(p(a)-q(a))^{-1}}\,(a-\overline{q(a)}).
\]
Applying \(p\) gives \(1\); applying \(q\) gives \(0\). Thus \(1=(1-b)+b\in\ker p+\ker q\). Each individual kernel is maximal since the character is onto (it retracts \(K\to A\)). This proves pairwise comaximality with actual witnesses.

For \(i\ne j\) choose such an \(a_{ij}\) for \((\chi_i,\chi_j)\), and set
\[
 e_i=\prod_{j\ne i} b(\chi_i,\chi_j;a_{ij}),\qquad
 L(v)=\sum_{i\in S}\overline{v_i}\,e_i .
\]
Every factor of \(e_i\) evaluates to \(1\) at \(i\); at any \(j\ne i\) the factor indexed by \(j\) evaluates to \(0\). Hence \(\chi_j(e_i)=\delta_{ij}\). For \(E(a)=(\chi_i(a))_i\) this proves \(E L=\mathrm{id}\), so evaluation is onto. Conversely, if two indices give the same character, all evaluations agree at those two coordinates, so evaluation is not onto.

Now \(\ker E=J:=\bigcap_i\ker\chi_i\) by coordinatewise equality. On the quotient the two maps are explicitly
\[
 [a]\longmapsto E(a),\qquad v\longmapsto [L(v)].
\]
The first is a well-defined algebra map by the kernel equality. One composite is the identity by interpolation; the other is the identity because \(L(E(a))-a\) evaluates to zero at **every** coordinate. This proves the algebra equivalence and gives the basis \(([e_i])_{i\in S}\), hence quotient dimension \(n\). It does not assert that \(L\) itself is multiplicative or that the \(e_i\) are idempotent in \(A\). The empty family gives \(J=A\) and the zero-dimensional zero-ring quotient.

For the reverse characterization, transport the coordinate projections through a given equivalence \(A/J\simeq K^S\) and precompose with \(A\to A/J\). Surjectivity onto \(K^S\) makes these characters distinct, and their common kernel is \(J\). To see uniqueness as a set, any character killing \(J\) factors through \(K^S\). A character \(K^S\to K\) sends the standard coordinate idempotents to idempotents of the field, hence to \(0\) or \(1\). At most one maps to \(1\) by pairwise orthogonality, and at least one must by their sum being \(1\). Expanding each vector in these idempotents shows the character is that coordinate projection. For \(S=\varnothing\) the sum argument rules out a character altogether.

**Why dimension alone fails:** \(K[T]/(T^2)\) has dimension two, but every character sends \(T\) to zero. There cannot be two distinct characters giving this quotient. Equivalently the nonzero class of \(T\) is nilpotent, impossible in \(K^2\).

### Lean kernel core

This is an additional file targeting Lean 4.33.1 with Mathlib and the supplied PR file on the import path. The singleton maximality proof uses exactly `AlgHom.finrank_quotient_ker` and `Ideal.isMaximal_of_finrank_quotient_eq_one` from `TauCeti/RingTheory/Ideal/CodimensionOne.lean`. The quotient packaging uses `Ideal.quotientKerAlgEquivOfRightInverse`, the same first-isomorphism API used there, **after** constructing the right inverse. `mk_interpolate_eval` also proves the other inverse identity directly as an equality of residue classes. No CRT is assumed. I have no compilation log and do not claim a checked build.

```lean
import Mathlib
import TauCeti.RingTheory.Ideal.CodimensionOne

noncomputable section

open scoped BigOperators

namespace TauCeti.FiniteCharacters

variable {K A ι : Type*} [Field K] [CommRing A] [Algebra K A]

private theorem existsArg {p q : A →ₐ[K] K} (h : p ≠ q) :
    ∃ a : A, p a ≠ q a := by
  classical
  by_contra! hall
  exact h (AlgHom.ext hall)

-- The only choice is an argument on which p and q differ.
def twoPoint {p q : A →ₐ[K] K} (h : p ≠ q) : A :=
  let a := Classical.choose (existsArg h)
  algebraMap K A ((p a - q a)⁻¹) * (a - algebraMap K A (q a))

@[simp] theorem twoPoint_left {p q : A →ₐ[K] K} (h : p ≠ q) :
    p (twoPoint h) = 1 := by
  have hd := sub_ne_zero.mpr (Classical.choose_spec (existsArg h))
  simp [twoPoint, AlgHom.commutes, hd]

@[simp] theorem twoPoint_right {p q : A →ₐ[K] K} (h : p ≠ q) :
    q (twoPoint h) = 0 := by
  simp [twoPoint, AlgHom.commutes]

theorem maximal_ker (p : A →ₐ[K] K) : (RingHom.ker p).IsMaximal :=
  Ideal.isMaximal_of_finrank_quotient_eq_one (AlgHom.finrank_quotient_ker p)

theorem sup_ker_eq_top {p q : A →ₐ[K] K} (h : p ≠ q) :
    RingHom.ker p ⊔ RingHom.ker q = ⊤ := by
  let M : Ideal A := RingHom.ker p ⊔ RingHom.ker q
  have hp : 1 - twoPoint h ∈ RingHom.ker p :=
    RingHom.mem_ker.mpr (by simp)
  have hq : twoPoint h ∈ RingHom.ker q :=
    RingHom.mem_ker.mpr (twoPoint_right h)
  have lp : RingHom.ker p ≤ M := le_sup_left
  have lq : RingHom.ker q ≤ M := le_sup_right
  apply Ideal.eq_top_iff_one.mpr
  simpa using M.add_mem (lp hp) (lq hq)

variable (χ : ι → (A →ₐ[K] K))

def evalFamily : A →ₐ[K] (ι → K) where
  toFun a i := χ i a
  map_one' := by funext i; exact map_one (χ i)
  map_mul' a b := by funext i; exact map_mul (χ i) a b
  map_zero' := by funext i; exact map_zero (χ i)
  map_add' a b := by funext i; exact map_add (χ i) a b
  commutes' c := by funext i; exact (χ i).commutes c

-- Neither finiteness nor separation is necessary for this equality.
theorem ker_evalFamily :
    RingHom.ker (evalFamily χ) = ⨅ i, RingHom.ker (χ i) := by
  apply Ideal.ext
  intro a
  rw [RingHom.mem_ker, Ideal.mem_iInf]
  constructor
  · intro h i
    exact RingHom.mem_ker.mpr (congrFun h i)
  · intro h
    exact funext (fun i => RingHom.mem_ker.mp (h i))

variable (hχ : Function.Injective χ)

theorem pairwise_sup_ker {i j : ι} (h : i ≠ j) :
    RingHom.ker (χ i) ⊔ RingHom.ker (χ j) = ⊤ :=
  sup_ker_eq_top (fun e => h (hχ e))

private def factor (i j : ι) : A := by
  classical
  exact if h : i = j then 1 else
    twoPoint (fun e : χ i = χ j => h (hχ e))

variable [Fintype ι]

def separator (i : ι) : A := ∏ j : ι, factor χ hχ i j

theorem separator_self (i : ι) : χ i (separator χ hχ i) = 1 := by
  classical
  have hf (j : ι) : χ i (factor χ hχ i j) = 1 := by
    by_cases h : i = j <;> simp [factor, h]
  simp [separator, map_prod, hf]

theorem separator_off {i j : ι} (h : i ≠ j) :
    χ j (separator χ hχ i) = 0 := by
  classical
  rw [separator, map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simp [factor, h]

def interpolate (v : ι → K) : A :=
  ∑ i, algebraMap K A (v i) * separator χ hχ i

theorem eval_interpolate (v : ι → K) :
    evalFamily χ (interpolate χ hχ v) = v := by
  classical
  funext j
  change χ j (∑ i, algebraMap K A (v i) * separator χ hχ i) = v j
  rw [map_sum]
  calc
    _ = χ j (algebraMap K A (v j) * separator χ hχ j) := by
      apply Finset.sum_eq_single j
      · intro i _ hij
        simp [map_mul, separator_off χ hχ hij]
      · simp
    _ = v j := by simp [AlgHom.commutes, separator_self]

theorem eval_onto : Function.Surjective (evalFamily χ) :=
  fun v => ⟨interpolate χ hχ v, eval_interpolate χ hχ v⟩

theorem mk_interpolate_eval (a : A) :
    Ideal.Quotient.mk (⨅ i, RingHom.ker (χ i))
        (interpolate χ hχ (evalFamily χ a)) =
      Ideal.Quotient.mk (⨅ i, RingHom.ker (χ i)) a := by
  rw [Ideal.Quotient.eq, Ideal.mem_iInf]
  intro i
  apply RingHom.mem_ker.mpr
  rw [map_sub, sub_eq_zero]
  exact congrFun (eval_interpolate χ hχ (evalFamily χ a)) i

def quotientEval :
    (A ⧸ (⨅ i, RingHom.ker (χ i))) ≃ₐ[K] (ι → K) := by
  rw [← ker_evalFamily χ]
  exact Ideal.quotientKerAlgEquivOfRightInverse
    (show Function.RightInverse (interpolate χ hχ) (evalFamily χ) from
      eval_interpolate χ hχ)

theorem finrank_quotient :
    Module.finrank K (A ⧸ (⨅ i, RingHom.ker (χ i))) = Fintype.card ι := by
  classical
  calc
    _ = Module.finrank K (ι → K) := (quotientEval χ hχ).toLinearEquiv.finrank_eq
    _ = Fintype.card ι := by simp <;> exact?

private def coord (i : ι) : (ι → K) →ₐ[K] K where
  toFun v := v i
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem split_quotient_iff (J : Ideal A) :
    Nonempty ((A ⧸ J) ≃ₐ[K] (ι → K)) ↔
      ∃ ψ : ι → (A →ₐ[K] K), Function.Injective ψ ∧
        (⨅ i, RingHom.ker (ψ i)) = J := by
  classical
  constructor
  · rintro ⟨e⟩
    let f : A →ₐ[K] (ι → K) := e.toAlgHom.comp (Ideal.Quotient.mkₐ K J)
    have hf : Function.Surjective f := by
      intro v
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (e.symm v)
      refine ⟨a, ?_⟩
      change e (Ideal.Quotient.mk J a) = v
      rw [ha, e.apply_symm_apply]
    let ψ : ι → (A →ₐ[K] K) := fun i => (coord i).comp f
    refine ⟨ψ, ?_, ?_⟩
    · intro i j hij
      by_contra hne
      let v : ι → K := fun k => if k = i then 1 else 0
      obtain ⟨a, ha⟩ := hf v
      have he : f a i = f a j :=
        congrArg (fun p : A →ₐ[K] K => p a) hij
      rw [ha] at he
      simpa [v, Ne.symm hne] using he
    · have heval : evalFamily ψ = f :=
        AlgHom.ext (fun _ => funext (fun _ => rfl))
      rw [← ker_evalFamily ψ, heval]
      exact (RingHom.ker_comp_of_injective (Ideal.Quotient.mk J) e.injective).trans
        (Ideal.Quotient.mkₐ_ker K J)
  · rintro ⟨ψ, hψ, rfl⟩
    exact ⟨quotientEval ψ hψ⟩

end TauCeti.FiniteCharacters

end
```

### Specialization to `pr55034.diff`

In namespace `TauCeti.holomorphicStructureSheaf`, the supplied `algHomEquivIdealFinrankQuotientEqOne_symm_globalVanishingIdeal_apply` identifies the character associated to a point ideal with actual point evaluation. `ker_eq_globalVanishingIdeal_iff` identifies its kernel. Thus for an embedding \(x:S\hookrightarrow X\), take \(\chi_i\) to be those evaluation characters. On a complex normed model space, `globalVanishingIdeal_modelSpace_injective` makes their kernels distinct; under the finite-dimensional boundaryless Stein hypotheses, `globalVanishingIdeal_injective` does the same. Distinct kernels imply distinct characters, so the result gives
\[
 \mathcal O_X(\top)\Big/\bigcap_{i\in S}
      \mathrm{globalVanishingIdeal}(I,X,x_i)
 \;\simeq_{\mathbb C\text{-alg}}\; \mathbb C^S
\]
by simultaneous evaluation, with inverse given by the interpolating sections modulo that intersection. The PR’s `iInf_globalVanishingIdeal` alone would not give this conclusion: it describes a kernel over **all** points, not surjectivity onto prescribed finite values.