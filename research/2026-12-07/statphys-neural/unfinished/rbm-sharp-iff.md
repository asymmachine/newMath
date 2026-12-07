For a strictly positive finite joint law, **the hidden-then-visible sweep on pairs is reversible exactly when the two blocks are independent**. In the RBM this is equivalent to vanishing of every `Sum.inl (i, j)` coordinate, not to `θ = 0`. The key is that detailed balance for pairs with the *same first coordinate* already determines the entire conditional law of the first block given the second.

### 1. Finite joint-law theorem

Let \(p\) be a probability mass function on a finite product \(X\times Y\), with \(p(x,y)>0\) for every pair. Write \(m,n\) for its first and second marginals, and \(A,B\) for its conditional probabilities in the two directions. Thus
\[
p(x,y)=m(x)A(x,y)=n(y)B(y,x).
\]
Resample \(Y\) first and \(X\) second. The pair kernel is
\[
K((x,y),(u,t))=A(x,t)B(t,u).
\]
In particular \(B\) is evaluated at the **new** second coordinate \(t\).

**Theorem.** \(K\) is reversible for \(p\) if and only if \(p=m\otimes n\). In this case every row of \(K\) equals \(p\).

**Proof.** Suppose \(K\) is reversible. For any \(x,s,t\), balance between \((x,t)\) and \((x,s)\) reads
\[
p(x,t)A(x,s)B(s,x)=p(x,s)A(x,t)B(t,x).
\]
The coefficients of the two \(B\) terms are equal: both are \(m(x)A(x,t)A(x,s)\). This coefficient is strictly positive, so \(B(s,x)=B(t,x)\). This holds for **every** \(x\); thus all conditional laws \(B(t,\cdot)\) agree. Their common law is \(m\), since
\[
m(x)=\sum_s p(x,s)=\sum_s n(s)B(s,x)=B(t,x)\sum_s n(s)=B(t,x).
\]
Consequently \(p(x,t)=n(t)m(x)\), as required.

Conversely, if \(p=m\otimes n\), strict positivity allows cancellation in both disintegrations, giving \(A(x,t)=n(t)\) and \(B(t,u)=m(u)\). Hence \(K((x,y),(u,t))=p(u,t)\), and the flux is \(p(x,y)p(u,t)\), symmetric under exchange of the pairs. ∎

**Which hypotheses matter.** Independence here is independence *between blocks*, not independence of units within a block. The disintegrations are essential: \(A,B\) must be conditionals of the **same** \(p\). Strict positivity is used for necessity. It cannot just be replaced by positivity of both marginals: take \(p(0,0)=p(1,1)=1/2\) and zero off the diagonal. Both conditionals copy their input. Each positive-mass pair is absorbing, so the sweep satisfies detailed balance, but the joint law is not a product.

For **sufficiency**, not even full support is needed if the conclusion is reversibility rather than a fresh draw from every starting state. There is a division-free flux identity under \(p=m\otimes n\):
\[
\begin{aligned}
p(x,y)A(x,t)B(t,u)
 &= n(y)\,[m(x)A(x,t)]B(t,u)\\
 &= n(y)\,[m(x)n(t)]B(t,u)\\
 &= p(x,y)\,[n(t)B(t,u)]
  = p(x,y)p(u,t).
\end{aligned}
\]
This version does not impose any condition on the choice of a conditional row at a null input beyond the two disintegration identities.

### 2. Generic Lean candidate

The interface below takes a kernel `K` specified on singletons. This avoids defining a second implementation of the sweep: the formula specifying `K` is exactly the conclusion of the patch's `visibleUpdate_comp_hiddenUpdate_singleton`, up to binder order. The independence conclusion is **equality of measures** with the product of the actual projected marginals.

All declarations in `TauCeti.FinitePairGibbs` below are proposed new declarations. The candidate uses the kernel and measure imports of `BlockGibbs.lean`, in particular `TauCeti.Probability.Kernel.Invariance` for the singleton balance interface; it does not use `RestrictedBoltzmannMachine.Basic` or `Laws`.

```lean
open MeasureTheory ProbabilityTheory

namespace TauCeti.FinitePairGibbs

variable {X Y : Type*} [Fintype X] [Fintype Y]
  [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSingletonClass X] [MeasurableSingletonClass Y]

abbrev AlongFst (μ : Measure (X × Y)) (A : Kernel X Y) : Prop :=
  ∀ (x : X) (y : Y), μ {(x, y)} = (μ.map Prod.fst) {x} * A x {y}

abbrev AlongSnd (μ : Measure (X × Y)) (B : Kernel Y X) : Prop :=
  ∀ (x : X) (y : Y), μ {(x, y)} = (μ.map Prod.snd) {y} * B y {x}

abbrev SweepAtoms (A : Kernel X Y) (B : Kernel Y X)
    (K : Kernel (X × Y) (X × Y)) : Prop :=
  ∀ (x : X) (y : Y) (u : X) (t : Y),
    K (x, y) {(u, t)} = A x {t} * B t {u}

variable {μ : Measure (X × Y)} [IsProbabilityMeasure μ]
  {A : Kernel X Y} {B : Kernel Y X}
  [IsMarkovKernel A] [IsMarkovKernel B]
  {K : Kernel (X × Y) (X × Y)} [IsMarkovKernel K]

private theorem fstAtomProd (a : Measure X) (b : Measure Y)
    [IsProbabilityMeasure a] [IsProbabilityMeasure b] (x : X) :
    ((a.prod b).map Prod.fst) {x} = a {x} := by
  have hs : (Prod.fst : X × Y → X) ⁻¹' {x} =
      ({x} : Set X) ×ˢ (Set.univ : Set Y) := by
    ext p
    simp
  rw [Measure.map_apply measurable_fst (measurableSet_singleton x), hs,
    Measure.prod_prod, measure_univ, mul_one]

/-- If the conditional law of the first coordinate is constant in the
second coordinate, the joint law is the product of its own marginals. -/
theorem prod_of_const_back (db : AlongSnd μ B) (hc : ∀ s t, B s = B t) :
    μ = (μ.map Prod.fst).prod (μ.map Prod.snd) := by
  refine Measure.ext_of_singleton fun ⟨x, y⟩ ↦ ?_
  -- Use the y already in the singleton goal: no [Nonempty Y] needed.
  have e : μ = (B y).prod (μ.map Prod.snd) := by
    refine Measure.ext_of_singleton fun ⟨u, t⟩ ↦ ?_
    rw [db u t, ← Set.singleton_prod_singleton, Measure.prod_prod, hc t y,
      mul_comm]
  have ex : (μ.map Prod.fst) {x} = B y {x} := by
    calc
      (μ.map Prod.fst) {x} =
          (((B y).prod (μ.map Prod.snd)).map Prod.fst) {x} :=
        congrArg (fun ρ : Measure (X × Y) ↦ (ρ.map Prod.fst) {x}) e
      _ = B y {x} := fstAtomProd (B y) (μ.map Prod.snd) x
  rw [db x y, ← Set.singleton_prod_singleton, Measure.prod_prod, ex, mul_comm]

/-- Independence implies reversibility, even without the positivity
hypothesis in the iff below. -/
theorem reversible_of_prod (da : AlongFst μ A) (db : AlongSnd μ B)
    (ds : SweepAtoms A B K)
    (ep : μ = (μ.map Prod.fst).prod (μ.map Prod.snd)) :
    K.IsReversible μ := by
  have atom (x : X) (y : Y) :
      μ {(x, y)} = (μ.map Prod.fst) {x} * (μ.map Prod.snd) {y} := by
    calc
      μ {(x, y)} = ((μ.map Prod.fst).prod (μ.map Prod.snd)) {(x, y)} :=
        congrArg (fun ρ : Measure (X × Y) ↦ ρ {(x, y)}) ep
      _ = _ := by rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  have flux (x : X) (y : Y) (u : X) (t : Y) :
      μ {(x, y)} * K (x, y) {(u, t)} = μ {(x, y)} * μ {(u, t)} := by
    calc
      _ = (μ.map Prod.snd) {y} *
            (((μ.map Prod.fst) {x} * A x {t}) * B t {u}) := by
          rw [ds x y u t, atom x y]
          ring
      _ = (μ.map Prod.snd) {y} *
            (((μ.map Prod.fst) {x} * (μ.map Prod.snd) {t}) * B t {u}) := by
          rw [← da x t, atom x t]
      _ = μ {(x, y)} * μ {(u, t)} := by
          rw [atom x y, db u t]
          ring
  refine Kernel.isReversible_iff_singleton.2 fun ⟨x, y⟩ ⟨u, t⟩ ↦ ?_
  rw [flux x y u t, flux u t x y, mul_comm]

theorem reversible_iff_prod (da : AlongFst μ A) (db : AlongSnd μ B)
    (ds : SweepAtoms A B K)
    (hp : ∀ (x : X) (y : Y), 0 < μ {(x, y)}) :
    K.IsReversible μ ↔ μ = (μ.map Prod.fst).prod (μ.map Prod.snd) := by
  constructor
  · intro hr
    apply prod_of_const_back db
    intro s t
    apply Measure.ext_of_singleton
    intro x
    have hs : A x {s} ≠ 0 := by
      intro he
      exact (hp x s).ne' (by rw [da x s, he, mul_zero])
    let c := μ {(x, t)} * A x {s}
    have c0 : c ≠ 0 := mul_ne_zero (hp x t).ne' hs
    have cf : c ≠ ⊤ :=
      ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top (A x) _)
    have cs : c = μ {(x, s)} * A x {t} := by
      change μ {(x, t)} * A x {s} = μ {(x, s)} * A x {t}
      rw [da x t, da x s]
      ring
    have hf := Kernel.isReversible_iff_singleton.1 hr (x, t) (x, s)
    rw [ds x t x s, ds x s x t] at hf
    refine (ENNReal.mul_right_inj c0 cf).1 ?_
    calc
      c * B s {x} = μ {(x, t)} * (A x {s} * B s {x}) := mul_assoc _ _ _
      _ = μ {(x, s)} * (A x {t} * B t {x}) := hf
      _ = c * B t {x} := by rw [cs, mul_assoc]
  · exact reversible_of_prod da db ds

end TauCeti.FinitePairGibbs
```

Two details of the implementation matter. First, `prod_of_const_back` proves that the common conditional is the *correct marginal* by projecting an equality of measures; no normalization of an unknown proportionality constant is left implicit. Second, the cancellation in `reversible_iff_prod` is in `ℝ≥0∞`. Joint positivity gives `c0` using `da`, while finiteness of the joint law and of the conditional row gives `cf`. Nonzeroness alone would not justify `ENNReal.mul_right_inj`.

### 3. RBM specialization and sharp parameter criterion

In `TauCeti.RestrictedBoltzmannMachine`, `Laws.lean` supplies `jointLaw_singleton_eq_mul_hiddenKernel`, `jointLaw_singleton_eq_mul_visibleKernel`, and `jointLaw_singleton_pos`. Its `visibleLaw_def` and `hiddenLaw_def` are `rfl` identifications with the projections, so no marginal-sum conversion should be needed. These declarations give the following specialization:

```lean
namespace TauCeti.RestrictedBoltzmannMachine

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem isReversible_visibleUpdate_comp_hiddenUpdate_iff_prod
    (θ : Params ι κ) :
    (visibleUpdate θ ∘ₖ hiddenUpdate θ).IsReversible (jointLaw θ) ↔
      jointLaw θ = (visibleLaw θ).prod (hiddenLaw θ) := by
  exact TauCeti.FinitePairGibbs.reversible_iff_prod
    (μ := jointLaw θ) (A := hiddenKernel θ) (B := visibleKernel θ)
    (K := visibleUpdate θ ∘ₖ hiddenUpdate θ)
    (jointLaw_singleton_eq_mul_hiddenKernel θ)
    (jointLaw_singleton_eq_mul_visibleKernel θ)
    (fun v h u t ↦ visibleUpdate_comp_hiddenUpdate_singleton θ v u h t)
    (fun v h ↦ jointLaw_singleton_pos θ (v, h))
```

For necessity of zero weights, reuse `BlockGibbs.lean`'s `not_isReversible_visibleUpdate_comp_hiddenUpdate` **at the particular coordinate** \(i,j\). For sufficiency, one constant conditional kernel is enough. If all weights are zero, `visibleField_def` gives `visibleField θ h j = θ (Sum.inr (Sum.inl j))` for every \(h\). By `visibleKernel_apply`, the *whole measure* `visibleKernel θ h` is therefore independent of \(h\). The visible bias need not vanish, and the hidden bias does not enter this calculation. The product lemma and the generic sufficiency direction finish the proof:

```lean
theorem isReversible_visibleUpdate_comp_hiddenUpdate_iff
    (θ : Params ι κ) :
    (visibleUpdate θ ∘ₖ hiddenUpdate θ).IsReversible (jointLaw θ) ↔
      ∀ (i : κ) (j : ι), θ (Sum.inl (i, j)) = 0 := by
  classical
  constructor
  · intro hr i j
    by_contra hn
    exact (not_isReversible_visibleUpdate_comp_hiddenUpdate
      (θ := θ) (i := i) (j := j) hn) hr
  · intro hW
    apply (isReversible_visibleUpdate_comp_hiddenUpdate_iff_prod θ).2
    apply TauCeti.FinitePairGibbs.prod_of_const_back
      (μ := jointLaw θ) (B := visibleKernel θ)
      (jointLaw_singleton_eq_mul_visibleKernel θ)
    intro s t
    simp [visibleKernel_apply, visibleField_def, hW]

end TauCeti.RestrictedBoltzmannMachine
```

If either index type is empty, the weight condition is vacuous and the corresponding **configuration** type has one element. Neither proof chooses a unit from an empty layer. Also, even with one unit per layer, \(W=0,\ b=1,\ c=0\) gives a reversible sweep with \(\theta\ne0\); thus strengthening the right-hand side to `θ = 0` is false. The criterion is only for the **pair** sweep: `isReversible_visibleChain` in the patch has no zero-weight requirement.

**Verification status.** These are proof candidates, not compilation results. The singleton balance, singleton extensionality, product-rectangle, and `ENNReal` cancellation interfaces are used in the orientations exhibited in the supplied diff. The generic elaboration points not tested by that diff are instance inference for measurable singletons on `X × Y` and for `IsProbabilityMeasure (μ.map Prod.snd)` at `fstAtomProd`, and the `simp` normalization of the projection preimage in `hs` (its pointwise goal is `p.1 ∈ {x} ↔ p.1 ∈ {x} ∧ p.2 ∈ Set.univ`). On the RBM side the last `simp` must rewrite `hW` under the finite sum in `visibleField_def`; it needs no simplification theorem about equality of Bernoulli product measures, since after the field rewrite the two `Measure.pi` expressions are identical.