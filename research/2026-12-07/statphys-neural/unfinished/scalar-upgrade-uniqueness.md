The sharp objectwise statement is an **if and only if**. Fix the additive equivalence \(e\), a source family \(s\) known to act by scalars, and a target family \(t\) with commuting squares. Then
\[
 \bigl(\exists!\ L:M\simeq_R N,\ L_{\rm add}=e\bigr)
 \quad\Longleftrightarrow\quad
 \forall r\,y,\ t(r)y=r\cdot y .
\]
In fact, at \(y=e(x)\), the square identifies \(t(r)y\) with \(e(r\cdot x)\). Thus the target test on the image is *exactly* the missing linearity condition, and \(e\) is surjective. Uniqueness here is over a **specified additive equivalence**, not uniqueness up to a module automorphism.

Below are Lean blocks intended to be appended, in order, to `ScalarNaturality.lean` with its existing import and definition. They target Lean 4.33.1; I have no compilation log for the extensions.

### The square calculus and the image test

```lean
namespace PR55024Extraction

def scalarEnd (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M]
    (r : R) : M →+ M where
  toFun x := r • x
  map_zero' := smul_zero r
  map_add' x y := smul_add r x y

def IsScalar {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (s : R → (M →+ M)) : Prop :=
  ∀ r x, (s r) x = r • x

-- The index does not have to be a semiring for the square calculus.
def EndSquare {I M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (e : M ≃+ N) (s : I → (M →+ M)) (t : I → (N →+ N)) : Prop :=
  ∀ i x, e ((s i) x) = (t i) (e x)

namespace EndSquare

variable {I M N P : Type*}
variable [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
variable {e : M ≃+ N} {d : N ≃+ P}
variable {s : I → (M →+ M)} {t : I → (N →+ N)} {u : I → (P →+ P)}

theorem inverse (q : EndSquare e s t) : EndSquare e.symm t s := by
  intro i y
  apply e.injective
  simpa only [AddEquiv.apply_symm_apply] using (q i (e.symm y)).symm

theorem chain (q : EndSquare e s t) (p : EndSquare d t u) :
    EndSquare (e.trans d) s u := by
  intro i x
  exact (congrArg (fun y : N => d y) (q i x)).trans (p i (e x))

end EndSquare

-- No additivity, scalar laws, injectivity, or surjectivity used here.
theorem smul_iff_target_on_image
    {A X Y : Type*} [SMul A X] [SMul A Y]
    (f : X → Y) (s : A → X → X) (t : A → Y → Y)
    (hs : ∀ r x, s r x = r • x)
    (q : ∀ r x, f (s r x) = t r (f x)) :
    (∀ (r : A) (x : X), f (r • x) = r • f x) ↔
    (∀ (r : A) (x : X), t r (f x) = r • f x) := by
  have h (r : A) (x : X) : f (r • x) = t r (f x) :=
    (congrArg f (hs r x).symm).trans (q r x)
  constructor
  · intro l r x
    exact (h r x).symm.trans (l r x)
  · intro k r x
    exact (h r x).trans (k r x)

-- In particular the non-isomorphism version needs no off-image target test.
def linearMapOfImageSquares
    {R M N : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (f : M →+ N) (s : R → M → M) (t : R → N → N)
    (hs : ∀ r x, s r x = r • x)
    (ht : ∀ r x, t r (f x) = r • f x)
    (q : ∀ r x, f (s r x) = t r (f x)) : M →ₗ[R] N where
  __ := f
  map_smul' r x :=
    ((smul_iff_target_on_image (fun z => f z) s t hs q).2 ht) r x

end PR55024Extraction
```

### Uniqueness, two exact criteria, and compatibility

```lean
namespace PR55024Extraction

section
variable {R M N P : Type*} [Semiring R]
variable [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
variable [AddCommMonoid P] [Module R P]

theorem smul_of_forget_eq {L : M ≃ₗ[R] N} {e : M ≃+ N}
    (h : L.toAddEquiv = e) (r : R) (x : M) : e (r • x) = r • e x := by
  subst e
  exact L.map_smul' r x

variable (e : M ≃+ N) (s : R → (M →+ M)) (t : R → (N →+ N))

@[simp] theorem scalarLift_forget
    (hs : IsScalar s) (ht : IsScalar t) (q : EndSquare e s t) :
    (linearEquivOfScalarSquares e s t hs ht q).toAddEquiv = e := by
  ext x <;> rfl

theorem scalarLift_unique
    (hs : IsScalar s) (ht : IsScalar t) (q : EndSquare e s t)
    (L : M ≃ₗ[R] N) (h : L.toAddEquiv = e) :
    L = linearEquivOfScalarSquares e s t hs ht q := by
  apply LinearEquiv.ext
  intro x
  exact congrArg (fun k : M ≃+ N => k x) h

-- With both scalar identifications, the square is necessary and sufficient.
theorem unique_lift_iff_square (hs : IsScalar s) (ht : IsScalar t) :
    (∃! L : M ≃ₗ[R] N, L.toAddEquiv = e) ↔ EndSquare e s t := by
  constructor
  · rintro ⟨L, he, _⟩
    intro r x
    calc
      e ((s r) x) = e (r • x) := congrArg (fun z : M => e z) (hs r x)
      _ = r • e x := smul_of_forget_eq he r x
      _ = (t r) (e x) := (ht r (e x)).symm
  · intro q
    exact ⟨linearEquivOfScalarSquares e s t hs ht q,
      scalarLift_forget e s t hs ht q, scalarLift_unique e s t hs ht q⟩

-- Intrinsic criterion with no chosen representatives for scalar maps.
theorem unique_lift_iff_intertwines :
    (∃! L : M ≃ₗ[R] N, L.toAddEquiv = e) ↔
      EndSquare e (scalarEnd R M) (scalarEnd R N) :=
  unique_lift_iff_square e (scalarEnd R M) (scalarEnd R N)
    (fun _ _ => rfl) (fun _ _ => rfl)

-- With the source identification and the square, it is instead the
-- target identification that is necessary and sufficient.
theorem unique_lift_iff_target (hs : IsScalar s) (q : EndSquare e s t) :
    (∃! L : M ≃ₗ[R] N, L.toAddEquiv = e) ↔ IsScalar t := by
  constructor
  · rintro ⟨L, he, _⟩
    intro r y
    obtain ⟨x, rfl⟩ := e.surjective y
    calc
      (t r) (e x) = e ((s r) x) := (q r x).symm
      _ = e (r • x) := congrArg (fun z : M => e z) (hs r x)
      _ = r • e x := smul_of_forget_eq he r x
  · intro ht
    exact (unique_lift_iff_square e s t hs ht).2 q

theorem scalarLift_symm
    (hs : IsScalar s) (ht : IsScalar t) (q : EndSquare e s t) :
    (linearEquivOfScalarSquares e s t hs ht q).symm =
      linearEquivOfScalarSquares e.symm t s ht hs (EndSquare.inverse q) := by
  apply LinearEquiv.ext
  intro y
  rfl

theorem scalarLift_trans
    (d : N ≃+ P) (u : R → (P →+ P))
    (hs : IsScalar s) (ht : IsScalar t) (hu : IsScalar u)
    (q : EndSquare e s t) (p : EndSquare d t u) :
    (linearEquivOfScalarSquares e s t hs ht q).trans
        (linearEquivOfScalarSquares d t u ht hu p) =
      linearEquivOfScalarSquares (e.trans d) s u hs hu
        (EndSquare.chain q p) := by
  apply LinearEquiv.ext
  intro x
  rfl

end
end PR55024Extraction
```

The compatibility statements are equalities **of linear equivalences**. Neither needs a separate naturality hypothesis for the inverse or composite. Also, if different scalar representatives or square proofs are used to construct a lift of the same `e`, `scalarLift_forget` for one construction and `scalarLift_unique` for the other identify the results.

There are two useful boundaries on the hypotheses:

* **Which scalars to check.** In `unique_lift_iff_intertwines`, checking a semiring generating set suffices. Indeed the good scalars for an additive \(e\) contain \(0,1\); closure under sums follows by distributivity and additivity. For two good scalars \(a,b\),
  \[
  e((ab)x)=e(a(bx))=a\,e(bx)=a(b\,e(x))=(ab)e(x).
  \]
  Thus they form a subsemiring. This reduction applies to the *actual scalar actions*; it does not assert that arbitrary supplied families \(s,t\) preserve operations in their indices.
* **Why `→+`, not `→ₗ[R]`.** Left multiplication by \(r\) is additive, but is linear on a given left module precisely if \((ra)x=(ar)x\) for every \(a,x\). On the regular module, \(x=1\) tests centrality. No such equation occurs in `EndSquare.chain` or the lift. The image test shows that even the bundling as additive endomorphisms is for convenience, not needed for the scalar calculation itself.

### A finite-field failure with the source identity and all squares intact

Let \(k=\mathbf F_2[w]/(w^2+w+1)\); the polynomial has no root in \(\mathbf F_2\), hence is irreducible. On the regular module take
\[
 e(x)=x^2,\qquad s(r)x=rx,\qquad t(r)y=r^2y .
\]
Frobenius is additive, interchanges \(w,w+1\), and fixes \(0,1\). The square is \((rx)^2=r^2x^2\). But \(t(w)1=w+1\ne w\), and **no** linear equivalence inducing \(e\) exists: a linear map taking \(1\) to \(1\) must take \(w\) to \(w\).

Here is a concrete Lean version, including the field arithmetic so it needs no choice of a root from a finite-field library. Only a `CommSemiring` instance is needed by the lift criterion; `self_add`, `unit_test`, and `nontriv_test` below certify the remaining field properties.

```lean
namespace PR55024Extraction.FourExample

inductive K where
  | z | u | a | b
  deriving DecidableEq

open K

-- z = 0, u = 1, a = w, b = w+1
def plus : K → K → K
  | .z, y => y
  | x, .z => x
  | .u, .u => .z
  | .u, .a => .b
  | .u, .b => .a
  | .a, .u => .b
  | .a, .a => .z
  | .a, .b => .u
  | .b, .u => .a
  | .b, .a => .u
  | .b, .b => .z

def times : K → K → K
  | .z, _ => .z
  | _, .z => .z
  | .u, y => y
  | x, .u => x
  | .a, .a => .b
  | .b, .b => .a
  | .a, .b => .u
  | .b, .a => .u

instance : Zero K := ⟨z⟩
instance : One K := ⟨u⟩
instance : Add K := ⟨plus⟩
instance : Mul K := ⟨times⟩

instance : CommSemiring K where
  zero := z
  one := u
  add := plus
  mul := times
  nsmul := nsmulRec
  npow := npowRec
  zero_add := by intro x; cases x <;> rfl
  add_zero := by intro x; cases x <;> rfl
  add_comm := by intro x y; cases x <;> cases y <;> rfl
  add_assoc := by intro x y v; cases x <;> cases y <;> cases v <;> rfl
  one_mul := by intro x; cases x <;> rfl
  mul_one := by intro x; cases x <;> rfl
  zero_mul := by intro x; cases x <;> rfl
  mul_zero := by intro x; cases x <;> rfl
  mul_comm := by intro x y; cases x <;> cases y <;> rfl
  mul_assoc := by intro x y v; cases x <;> cases y <;> cases v <;> rfl
  left_distrib := by intro x y v; cases x <;> cases y <;> cases v <;> rfl
  right_distrib := by intro x y v; cases x <;> cases y <;> cases v <;> rfl

theorem self_add (x : K) : x + x = 0 := by cases x <;> rfl

def fr : K ≃+ K where
  toFun x := x * x
  invFun x := x * x
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro x; cases x <;> rfl
  map_add' := by intro x y; cases x <;> cases y <;> rfl

theorem unit_test (x : K) (hx : x ≠ 0) : x * fr x = 1 := by
  cases x with
  | z => exact (hx rfl).elim
  | u => rfl
  | a => rfl
  | b => rfl

theorem nontriv_test : (1 : K) ≠ 0 := by decide

def src (r : K) : K →+ K := scalarEnd K K r
def dst (r : K) : K →+ K := src (fr r)

theorem src_ok : IsScalar src := fun _ _ => rfl

theorem squares_ok : EndSquare fr src dst := by
  intro r x
  cases r <;> cases x <;> rfl

theorem dst_bad : ¬ IsScalar dst := by
  intro h
  have bad : b = a := h a u
  cases bad

theorem no_lift : ¬ ∃ L : K ≃ₗ[K] K, L.toAddEquiv = fr := by
  rintro ⟨L, hL⟩
  have bad : b = a := smul_of_forget_eq hL a u
  cases bad

end PR55024Extraction.FourExample
```

This model is the one-object calculation of the functor twist in `auslander-scalar-naturality-lemma.md`, in ordinary regular-module coordinates. In twisted coordinates the target action is \(r\star y=r^2y\), the additive comparison is the identity, and every old linear arrow \(g\) is still an arrow between twisted modules because \(g(r^2y)=r^2g(y)\). Hence the additive comparison there is natural for **all** arrows. At \(V=k\), identifying the twisted target with the regular module by \(y\mapsto y^2\) is linear since \((r^2y)^2=ry^2\). It turns the comparison into `fr` and turns old multiplication by \(r\) on the target into `dst r`. Thus `dst_bad` tests exactly the failed target identity, not a failure of additive naturality.

**Application to the supplied PR specialization.** In `TauCeti/Algebra/Homology/BalancedTor/Transpose.lean`, the square input identified by the source is `stableHomAddEquivBalancedTorTranspose_naturality` at \(r\,1_N\), for `stableHomAddEquivBalancedTorTranspose R hfπ hπ N`. On the source, *postcomposition* acts by \(r\) using `Functor.map_smul`, `CategoryTheory.Functor.map_id`, `Linear.comp_smul`, and `Category.comp_id`. On the target the separate input is the fixed-right-module `.Linear R` instance in `BalancedTor/Basic.lean`. With those identifications, the new uniqueness conclusion is that **any** \(R\)-linear equivalence forgetting to that private additive comparison equals `TauCeti.stableHomLinearEquivBalancedTorTranspose` objectwise. Its inverse needs no new Tor scalar computation. Equalities on ordinary arrows likewise lift by extensionality from the additive naturality equalities; the later public `TauCeti.stableHomLinearEquivBalancedTorTranspose_naturality` is not an input to the scalar test. This uses the PR identifications as reported in the supplied source, not an independent build of the PR.