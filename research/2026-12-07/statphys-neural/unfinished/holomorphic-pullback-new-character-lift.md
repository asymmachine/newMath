**The missing corollary is an iff, and it uses a family of kernels, not just the kernel of the pullback.** For a fixed nonempty source \(X\), global pullback is faithful on analytic maps \(X\to Y\) **if and only if** the global point-vanishing ideals of \(Y\) distinguish its points. For a fixed map \(f\), by contrast, the kernel of \(f^*\) is the **intersection** of the point-vanishing ideals on its image. Passing from the indexed family to the intersection loses information even for biholomorphisms of the complex line.

My source for the PR is the supplied `pr55035.diff`, file `TauCeti/Geometry/Manifold/Complex/StructureSheaf/Precomp.lean`. The supplied review file has both arrays empty. In that diff, `eq_of_precompTopAlgHom_eq_of_forall_ne_exists_apply_ne` gives the sufficient separation condition; `not_injective_precompTopAlgHom_of_compactSpace` uses two constant maps for a particular obstruction. Neither states the iff above or the image-kernel formula. I make no claim about declarations outside the supplied source.

### Evaluation-ideal reconstruction theorem

Let \(A\) and \(B\) be unital \(k\)-algebras of \(k\)-valued functions on \(Y\) and \(X\), respectively, for a commutative ring \(k\). Write
\[
\chi_y(a)=a(y),\qquad M^A_y=\ker\chi_y,\qquad
I_A(T)=\{a\in A:\forall y\in T,\ a(y)=0\}.
\]
Use the analogous notation for \(B\). A **uniqueness set** for \(B\) is a set \(S\subseteq X\) such that \(I_B(S)=0\). No topological density is implicit in this definition.

Suppose \(f,g:X\to Y\) admit pullbacks \(P=f^*, Q=g^*:A\to B\). For **any** uniqueness set \(S\) for \(B\):
\[
\begin{aligned}
 P^{-1}(M^B_x)&=M^A_{f(x)} &&(x\in X),\\
 P=Q &\iff \forall x\in S,\ M^A_{f(x)}\subseteq M^A_{g(x)},\\
 \ker P &= I_A(f(S))=\bigcap_{x\in S} M^A_{f(x)},\\
 P\text{ is injective} &\iff f(S)\text{ is a uniqueness set for }A .
\end{aligned}
\]
In particular \(S=X\) always works. There is no target point-separation assumption in any of these four assertions.

**Proof.** The algebraic step is that for any two \(k\)-algebra characters \(\chi,\psi:A\to k\), even the one-sided inclusion \(\ker\chi\subseteq\ker\psi\) implies \(\chi=\psi\). Indeed, for each \(a\), apply the inclusion to \(a-\chi(a)1_A\). Its image under \(\psi\) is \(\psi(a)-\chi(a)\), since both characters fix scalars. This argument needs neither a field nor a classification of maximal ideals.

The identity \(\chi_x\circ P=\chi_{f(x)}\) gives the first formula by taking kernels. It also proves the forward direction of the second. Conversely, the inclusions give equality of the two target characters at \(f(x),g(x)\) for each \(x\in S\). Thus, for every \(a\), \(Pa-Qa\) vanishes on \(S\), hence is zero. For the third formula, \(Pa=0\) iff \(Pa\) vanishes on \(S\), iff \(a\) vanishes on \(f(S)\). Finally a ring homomorphism is injective iff its kernel is zero: in the nontrivial direction apply the zero-kernel condition to the difference of two elements with the same image. ∎

**Minimal separation for faithfulness.** Put \(m(y)=M^A_y\). Taking \(S=X\) gives \(f^*=g^*\) iff \(m\circ f=m\circ g\). Thus for a restricted class of maps the exact condition is that every distinct pair in the class have **at least one** input at which the point ideals differ. It is not necessary to distinguish unrelated target points. But if the class contains every constant map and \(X\) is nonempty, faithfulness is equivalent to injectivity of \(m\) on all of \(Y\): if \(m(y)=m(z)\), the two constants have equal pullbacks, and their equality at any \(x_0\in X\) gives \(y=z\). Conversely injectivity of \(m\) cancels it pointwise. By the character argument, injectivity of \(m\) is precisely ordinary separation by functions in \(A\). Nonemptiness is needed only for the necessity argument: all maps from the empty source are equal.

### Standalone Lean proof

This is a generic Lean 4.33.1 file using `Std`, with no Tau Ceti or mathlib imports. It works with the **carriers** of function algebras and ideals: for example `Point o A y` is the predicate for membership in the evaluation kernel. This avoids postulating rings, ideals, or homomorphisms whose laws would go unused. `d` is scalar subtraction; the only scalar law used is `d a b = o ↔ a = b`. `pull` has a section-valued codomain, not just the unrestricted function space. The final theorem allows a prescribed class `C`, so it applies to analytic maps without assuming that every map preserving global sections is analytic. No compilation log is available; I have not verified this file by running Lean.

```lean
import Std

namespace EvaluationKernels

universe u v w t

-- The part of a scalar function algebra needed below.
structure Family (Z : Type u) {K : Type v} (d : K → K → K) where
  mem : (Z → K) → Prop
  constants : ∀ c : K, mem (fun _ => c)
  diff : ∀ {a b : Z → K}, mem a → mem b →
    mem (fun z => d (a z) (b z))

variable {X : Type u} {Y : Type v} {K : Type w} {Z : Type t}
variable {d : K → K → K}

abbrev Sec (A : Family Z d) := {s : Z → K // A.mem s}

def cn (A : Family Z d) (c : K) : Sec A :=
  ⟨fun _ => c, A.constants c⟩

def minus {A : Family Z d} (s t : Sec A) : Sec A :=
  ⟨fun z => d (s.val z) (t.val z), A.diff s.property t.property⟩

def Point (o : K) (A : Family Z d) (z : Z) (s : Sec A) : Prop :=
  s.val z = o

def Van (o : K) (A : Family Z d) (S : Z → Prop) (s : Sec A) : Prop :=
  ∀ z, S z → s.val z = o

def Determines (o : K) (A : Family Z d) (S : Z → Prop) : Prop :=
  ∀ s : Sec A, Van o A S s → ∀ z, s.val z = o

def Inc {α : Type u} (p q : α → Prop) : Prop :=
  ∀ a, p a → q a

def Inj {α : Type u} {β : Type v} (F : α → β) : Prop :=
  ∀ ⦃a b : α⦄, F a = F b → a = b

def imageOf (f : X → Y) (S : X → Prop) (y : Y) : Prop :=
  ∃ x, S x ∧ f x = y

def Legal (A : Family Y d) (B : Family X d) (f : X → Y) : Prop :=
  ∀ s : Sec A, B.mem (fun x => s.val (f x))

def pull (A : Family Y d) (B : Family X d) (f : X → Y)
    (hf : Legal A B f) (s : Sec A) : Sec B :=
  ⟨fun x => s.val (f x), hf s⟩

theorem value_of_inc {o : K} (law : ∀ a b : K, d a b = o ↔ a = b)
    {A : Family Z d} {z z' : Z}
    (h : Inc (Point o A z) (Point o A z')) (s : Sec A) :
    s.val z = s.val z' := by
  let b := minus s (cn A (s.val z))
  have hb : Point o A z b := (law (s.val z) (s.val z)).2 rfl
  have hb' : d (s.val z') (s.val z) = o := h b hb
  exact ((law _ _).1 hb').symm

theorem point_comap (o : K) (A : Family Y d) (B : Family X d)
    (f : X → Y) (hf : Legal A B f) (x : X) :
    (fun s : Sec A => Point o B x (pull A B f hf s)) =
      Point o A (f x) := rfl

theorem pull_eq_iff {o : K} (law : ∀ a b : K, d a b = o ↔ a = b)
    (A : Family Y d) (B : Family X d) (S : X → Prop)
    (hS : Determines o B S) (f g : X → Y)
    (hf : Legal A B f) (hg : Legal A B g) :
    pull A B f hf = pull A B g hg ↔
      ∀ x, S x → Inc (Point o A (f x)) (Point o A (g x)) := by
  constructor
  · intro h x _ s hs
    have e : s.val (f x) = s.val (g x) :=
      congrArg (fun p : Sec A → Sec B => (p s).val x) h
    exact e.symm.trans hs
  · intro h
    funext s
    apply Subtype.ext
    funext x
    let b := minus (pull A B f hf s) (pull A B g hg s)
    have hb : Van o B S b := by
      intro z hz
      exact (law _ _).2 (value_of_inc law (h z hz) s)
    exact (law _ _).1 (hS b hb x)

theorem ker_image (o : K) (A : Family Y d) (B : Family X d)
    (S : X → Prop) (hS : Determines o B S)
    (f : X → Y) (hf : Legal A B f) (s : Sec A) :
    (∀ x, (pull A B f hf s).val x = o) ↔
      Van o A (imageOf f S) s := by
  constructor
  · intro h y hy
    cases hy with
    | intro x hx =>
      exact (congrArg s.val hx.2).symm.trans (h x)
  · intro h
    exact hS (pull A B f hf s)
      (fun x hx => h (f x) ⟨x, hx, rfl⟩)

theorem pull_inj_iff {o : K} (law : ∀ a b : K, d a b = o ↔ a = b)
    (A : Family Y d) (B : Family X d) (S : X → Prop)
    (hS : Determines o B S) (f : X → Y) (hf : Legal A B f) :
    Inj (pull A B f hf) ↔ Determines o A (imageOf f S) := by
  constructor
  · intro hi s hs y
    have hz := (ker_image o A B S hS f hf s).2 hs
    have e : pull A B f hf s = pull A B f hf (cn A o) := by
      apply Subtype.ext
      funext x
      exact hz x
    exact congrArg (fun t : Sec A => t.val y) (hi e)
  · intro ht s t e
    let b := minus s t
    have hb : ∀ x, (pull A B f hf b).val x = o := by
      intro x
      exact (law _ _).2 (congrArg (fun a : Sec B => a.val x) e)
    have hall := ht b ((ker_image o A B S hS f hf b).1 hb)
    apply Subtype.ext
    funext y
    exact (law _ _).1 (hall y)

theorem faithful_iff {o : K} (law : ∀ a b : K, d a b = o ↔ a = b)
    (A : Family Y d) (B : Family X d) (x₀ : X)
    (C : (X → Y) → Prop) (hc : ∀ y : Y, C (fun _ => y))
    (ok : ∀ f, C f → Legal A B f) :
    Inj (fun m : {f : X → Y // C f} =>
      pull A B m.val (ok m.val m.property)) ↔ Inj (Point o A) := by
  let S : X → Prop := fun _ => True
  have hS : Determines o B S := fun s hs x => hs x True.intro
  constructor
  · intro hi y z h
    let c : Y → {f : X → Y // C f} := fun a => ⟨fun _ => a, hc a⟩
    have e :
        pull A B (c y).val (ok _ (c y).property) =
        pull A B (c z).val (ok _ (c z).property) := by
      apply (pull_eq_iff law A B S hS _ _ _ _).2
      intro x _ s hs
      exact Eq.mp (congrFun h s) hs
    have ec : c y = c z := hi (a := c y) (b := c z) e
    exact congrArg (fun m : {f : X → Y // C f} => m.val x₀) ec
  · intro hi f g h
    apply Subtype.ext
    funext x
    apply hi
    funext s
    apply propext
    have e : s.val (f.val x) = s.val (g.val x) :=
      congrArg (fun p : Sec A → Sec B => (p s).val x) h
    exact ⟨fun hs => e.symm.trans hs, fun hs => e.trans hs⟩

end EvaluationKernels
```

### Application to `precompTopAlgHom`

Use the variables of the PR's `Faithfulness` section. Below, PR declaration names without a namespace prefix are in `TauCeti.holomorphicStructureSheaf`. Take
\[
 A=(\texttt{holomorphicStructureSheaf J Y}).\texttt{obj.obj (op ⊤)},\qquad
 B=(\texttt{holomorphicStructureSheaf I X}).\texttt{obj.obj (op ⊤)}.
\]
The character at \(y:Y\) is the algebra homomorphism with function `fun s : A ↦ s ⟨y, trivial⟩`. Its homomorphism laws are the pointwise `one_apply`, `mul_apply`, `zero_apply`, `add_apply`, and `algebraMap_apply` used in the diff. Section `ext` identifies each section algebra with its image in the function space on underlying points: every point of the top open has the form `⟨y, trivial⟩`. Thus equality of section-valued functions in the generic proof translates back to equality of bundled pullbacks by `AlgHom.ext` and section `ext`.

Specifically, put \(P=\texttt{precompTopAlgHom I X f hf}\). The character identity needed in the proof is exactly `precompTopAlgHom_apply I X f hf s ⟨x, trivial⟩`. Consequently the new corollary in the PR's types, writing \(M^Y_y=\ker(\chi_y)\) as an ideal of \(A\), is
\[
\begin{split}
&\texttt{Function.Injective}\\[-2pt]
&\quad\texttt{(fun f : \{f : X → Y // ContMDiff I J ω f\} ↦}\\[-2pt]
&\qquad\texttt{precompTopAlgHom I X f.val f.property)}\\
&\hspace{35mm}\iff\quad \texttt{Function.Injective}\ (y\mapsto M^Y_y)
\qquad [\texttt{Nonempty X}].
\end{split}
\]
Indeed `contMDiff_const` supplies exactly `hc` in `faithful_iff`. There is no Stein, boundaryless, finite-dimensional, or connectedness hypothesis here. With the hypotheses of `exists_apply_ne_of_isSteinManifold`, that theorem verifies the right side, recovering the PR's sufficient result as a specialization.

There is also a geometric use of the **fixed-map** part beyond the punctured-line example. Suppose `[J.Boundaryless] [IsManifold J ω Y]`, \(Y\) is preconnected, and \(\operatorname{range} f\) **contains** a nonempty open \(V\) of \(Y\). Then `precompTopAlgHom I X f hf` is injective, without assuming \(f\) is an inclusion or has dense image. In fact, a section in its kernel vanishes on \(\operatorname{range} f\), so `restrictAlgHom_apply` and section `ext` show that its restriction to \(V\) equals the restriction of zero. Apply `restrictAlgHom_injective_of_isPreconnected` with \(U=\top\), \(V\le\top\), `isPreconnected_univ`, and the given nonemptiness of \(V\). The section itself is zero. This proves injectivity and makes no assertion of surjectivity.

### Sharp boundary: the total kernel does not recover the map

Take \(X=Y=\mathbb C\), \(f(z)=z\), \(g(z)=-z\). Both maps are analytic involutions, so both pullbacks are isomorphisms; in particular **both total kernels are zero**. Even the *unindexed sets* of pulled-back point ideals coincide, since both maps are onto. Nevertheless, for the global coordinate section \(a(z)=z\), \(f^*a(1)=1\) and \(g^*a(1)=-1\). The indexed ideals detect exactly what was lost: at input \(1\) they are \(M_1\) and \(M_{-1}\), distinguished by \(z-1\). At input \(0\) they agree, so sampling just \(\{0\}\) also fails; it is not a uniqueness set, as the nonzero coordinate section vanishes there. Thus neither a common zero kernel nor comparison on an arbitrary nonempty sample can replace comparison of point ideals on a uniqueness set.