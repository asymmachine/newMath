**Finite-puncture hull theorem.** Let \(S\subset\mathbb C\) be finite, let \(U=\mathbb C\setminus S\) with its open-submanifold structure, and take the holomorphic hull **in \(U\)**. For nonempty compact \(K\subset U\), put
\[
D=\max_{z\in K}|z|,\qquad
r_a=\min_{z\in K}|z-a|,\qquad R_a=\max_{z\in K}|z-a|\quad(a\in S).
\]
Then \(0<r_a\le R_a\), and
\[
\boxed{\quad
\widehat K_U\ \subset\
\overline B(0,D)\ \cap\
\bigcap_{a\in S}\{z\in\mathbb C:r_a\le |z-a|\le R_a\}
\ \subset\ U .
\quad}
\]
All the displayed extrema are unchanged on replacing \(K\) by \(\widehat K_U\). For **every** compact \(K\subset U\), including the empty set, \(\widehat K_U\) is compact in \(U\). Consequently \(U\) is Stein.

This extends, rather than invokes as a black box, `TauCeti.mholomorphicHull_subset_annulus_compl_singleton` from `Punctured.lean` in the supplied diff. The new compactness assertion concerns a single hull on a domain with *all* the points removed; a compact annulus in a singly punctured plane need not remain compact after the other punctures are removed. The novelty claimed here is relative to the supplied source. The supplied review (issue comment `7477697555`) reports a merge conflict, not its resolution or a build result.

### Proof

Use the bounded-test implication `TauCeti.norm_le_of_mem_mholomorphicHull`: if \(w\in\widehat K_U\), \(f:U\to\mathbb C\) is holomorphic, and \(|f|\le B\) on \(K\), then \(|f(w)|\le B\). Use these global tests:
\[
z,\qquad f_a(z)=z-a,\qquad g_a(z)=(z-a)^{-1}\quad(a\in S).
\]
The reciprocal is holomorphic at **every** point of \(U\) since its denominator never vanishes there. Compactness and nonemptiness give attainment of each extremum. In particular \(r_a\) is the distance of an *actual point of \(K\)* from \(a\), so it is positive. The exact test constants are
\[
\max_K |z|=D,\qquad \max_K |f_a|=R_a,\qquad
\max_K |g_a|=r_a^{-1},
\]
the last equality being attained at a minimizer for \(|f_a|\). Thus \(|w|\le D\), \(|w-a|\le R_a\), and \(|w-a|^{-1}\le r_a^{-1}\). Since both \(|w-a|\) and \(r_a\) are positive, the last inequality is equivalent to \(r_a\le |w-a|\). Since \(K\subset\widehat K_U\) (`TauCeti.subset_mholomorphicHull`), the bounds are sharp as extrema, even if their intersection strictly contains the hull.

In fact the right-hand cage is **exactly** the locus in \(U\) passing these particular tests: at any point of the cage, each test norm is at most its maximum on \(K\), hence at most *any* bound valid on \(K\). This does not say that the point passes every holomorphic test.

The cage is an ambient closed subset of a compact disk. For each \(a\in S\), its \(a\)-cut excludes \(a\) because \(r_a>0\). Consequently the image under subtype inclusion of the cage taken in \(U\) is the **whole** ambient cage, not just a possibly noncompact subset of it. Inclusion is an embedding, so the cage is compact in \(U\). Now use `TauCeti.isClosed_mholomorphicHull` **in \(U\)** and take a closed subset of that compact cage. For the other two fields of `TauCeti.IsSteinManifold`, inclusion \(U\hookrightarrow\mathbb C\) separates points and has injective differential at each point: in the open-subset coordinate it is the identity. These are exactly the uses of `contMDiff_subtypeVal.mdifferentiable one_ne_zero` and `Manifold.mfderiv_subtype_val_injective` in `TauCeti.instIsSteinManifoldComplSingletonComplex`.

The edge cases matter:

* If \(K=\varnothing\), use `TauCeti.mholomorphicHull_empty` (the constant \(1\) passes the bound \(0\) on the empty set but nowhere pointwise). No extrema or reciprocal constants are defined in this case.
* If \(S=\varnothing\), the intersection has no cuts; the \(z\)-test still gives the compact disk. There is no choice of a “first puncture.” \(D=0\) is allowed, and for nonempty \(K\) occurs precisely for \(K=\{0\}\), which requires \(0\notin S\).
* The puncture \(a=0\) requires no exception. What is required is \(z-a\ne0\), not \(a\ne0\). More generally an input lower bound \(l\le |z-a|\) transfers without compactness: for \(l\le0\) it holds everywhere, and for \(l>0\) one uses the reciprocal bound \(l^{-1}\). One must not use the reciprocal argument for \(l=0\), or at a zero denominator using Lean's totalized inverse.
* Finiteness ensures \(U\) is open. The compact-cage argument itself does not need a finite-intersection compactness principle: an arbitrary intersection of **closed** cuts inside the one compact disk suffices. Thus the same mathematical proof even works for closed \(S\) with one test pair for each \(a\in S\).

**Two-puncture check.** Take \(S=\{0,1\}\), \(K=\{-1,2\}\). Both punctures have radii \((1,2)\). The first annulus alone, taken in \(U\), contains \(1+1/n\) for \(n\ge1\), and is not compact there: its ambient image is not closed. The simultaneous cage removes that defect. Nevertheless \(i\) belongs to the simultaneous cage (\(|i|=1,\ |i-1|=\sqrt2\)) and not to the hull: \((z+1)(z-2)\) vanishes on \(K\) and not at \(i\). Thus neither single-annulus compactness in the smaller domain nor equality with the simultaneous cage can be substituted for the proof.

### Lean core

Below are the files, with dependencies separated. `PoleKernel.lean` is standalone with `Std` only, targeting Lean 4.33.1. It proves the reciprocal-order step and the compactness transfer through the punctured subtype, parametrically in the ambient closed-set and compactness operations. `PoleComplex.lean` supplies those operations for actual mathlib `ℂ`, proves the norm inequalities, and extracts the cage from an actual `IsCompact K`; it has no Tau Ceti dependency. The last file is the source-specific analytic attachment. **No compilation logs are supplied, and I do not claim a checked build of any of the files.**

`PoleKernel.lean`:

```lean
import Std

namespace PoleKernel

-- On positive arguments, an order-reversing involution reflects reverse order.
theorem reverseIff {R : Type} (le : R → R → Prop) (pos : R → Prop)
    (inv : R → R)
    (ip : ∀ x, pos x → pos (inv x))
    (ii : ∀ x, pos x → inv (inv x) = x)
    (anti : ∀ x y, pos x → pos y → le x y → le (inv y) (inv x))
    {x y : R} (hx : pos x) (hy : pos y) :
    le (inv x) (inv y) ↔ le y x := by
  constructor
  · intro h
    have h' := anti _ _ (ip x hx) (ip y hy) h
    simpa only [ii x hx, ii y hy] using h'
  · exact anti y x hy hx

-- b is the outer disk; c a is the closed cut at puncture a.
-- clip says that clipping the disk by a closed set gives a compact set.
-- liftC is the compact-image criterion for the subtype embedding.
theorem compactTrap {X : Type} {s b : X → Prop}
    {c : Subtype s → X → Prop}
    {cp cl : (X → Prop) → Prop}
    {cu : ({x : X // ¬ s x} → Prop) → Prop}
    (cuts : ∀ a, cl (c a))
    (allClosed : ∀ F : Subtype s → X → Prop,
      (∀ a, cl (F a)) → cl (fun x => ∀ a, F a x))
    (clip : ∀ F : X → Prop, cl F → cp (fun x => b x ∧ F x))
    (miss : ∀ a : Subtype s, ¬ c a a.val)
    (liftC : ∀ T : {x : X // ¬ s x} → Prop,
      cp (fun x => ∃ w : {x : X // ¬ s x}, T w ∧ w.val = x) → cu T) :
    cu (fun w => b w.val ∧ ∀ a, c a w.val) := by
  let A : X → Prop := fun x => b x ∧ ∀ a, c a x
  have hA : cp A := clip _ (allClosed c cuts)
  apply liftC
  change cp (fun x => ∃ w : {x : X // ¬ s x}, A w.val ∧ w.val = x)
  have e : (fun x : X => ∃ w : {x : X // ¬ s x}, A w.val ∧ w.val = x) = A := by
    funext x
    apply propext
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hx
      have hn : ¬ s x := fun h => miss ⟨x, h⟩ (hx.2 ⟨x, h⟩)
      exact ⟨⟨x, hn⟩, hx, rfl⟩
  rw [e]
  exact hA

end PoleKernel
```

`PoleComplex.lean`:

```lean
import Mathlib
import PoleKernel

open Set Metric Topology

namespace PoleComplex

abbrev U (s : Set ℂ) := {z : ℂ // z ∉ s}

def Pass {s : Set ℂ} (K : Set (U s)) (w : U s) (f : U s → ℂ) : Prop :=
  ∀ B : ℝ, (∀ z ∈ K, ‖f z‖ ≤ B) → ‖f w‖ ≤ B

def Tests {s : Set ℂ} (K : Set (U s)) (w : U s) : Prop :=
  Pass K w (fun z => (z : ℂ)) ∧
    ∀ a ∈ s, Pass K w (fun z => (z : ℂ) - a) ∧
      Pass K w (fun z => ((z : ℂ) - a)⁻¹)

theorem avoids {s : Set ℂ} (z : U s) {a : ℂ} (ha : a ∈ s) :
    (z : ℂ) ≠ a := by
  intro h
  exact z.property (by simpa only [h] using ha)

theorem reciprocal_iff {z a : ℂ} {r : ℝ} (hz : z ≠ a) (hr : 0 < r) :
    ‖(z - a)⁻¹‖ ≤ r⁻¹ ↔ r ≤ ‖z - a‖ := by
  have hp : 0 < ‖z - a‖ := by
    simpa only [dist_eq_norm] using (dist_pos.2 hz)
  rw [norm_inv]
  exact PoleKernel.reverseIff (fun x y : ℝ => x ≤ y) (fun x : ℝ => 0 < x)
    (fun x : ℝ => x⁻¹) (fun _ h => inv_pos.2 h) (fun x _ => inv_inv x)
    (fun _ _ h _ hxy => inv_anti₀ h hxy) hp hr

theorem bounds {s : Set ℂ} {K : Set (U s)} {w : U s} (hw : Tests K w)
    {a : ℂ} (ha : a ∈ s) {r R : ℝ}
    (hlo : ∀ z ∈ K, r ≤ ‖(z : ℂ) - a‖)
    (hhi : ∀ z ∈ K, ‖(z : ℂ) - a‖ ≤ R) :
    r ≤ ‖(w : ℂ) - a‖ ∧ ‖(w : ℂ) - a‖ ≤ R := by
  refine ⟨?_, (hw.2 a ha).1 R hhi⟩
  by_cases hr : 0 < r
  · apply (reciprocal_iff (avoids w ha) hr).1
    apply (hw.2 a ha).2 (r⁻¹)
    intro z hz
    exact (reciprocal_iff (avoids z ha) hr).2 (hlo z hz)
  · exact (le_of_not_gt hr).trans (norm_nonneg _)

theorem compactCage (s : Set ℂ) (D : ℝ) (lo hi : s → ℝ)
    (hpos : ∀ a, 0 < lo a) :
    IsCompact {w : U s | (w : ℂ) ∈ closedBall (0 : ℂ) D ∧
      ∀ a : s, lo a ≤ ‖(w : ℂ) - (a : ℂ)‖ ∧
        ‖(w : ℂ) - (a : ℂ)‖ ≤ hi a} := by
  let C (a : s) (z : ℂ) : Prop :=
    lo a ≤ ‖z - (a : ℂ)‖ ∧ ‖z - (a : ℂ)‖ ≤ hi a
  apply PoleKernel.compactTrap (s := fun z : ℂ => z ∈ s)
    (b := fun z : ℂ => z ∈ closedBall (0 : ℂ) D) (c := C)
    (cp := fun A => IsCompact (A : Set ℂ))
    (cl := fun A => IsClosed (A : Set ℂ))
    (cu := fun A => IsCompact (A : Set (U s)))
  · intro a
    have hc : Continuous (fun z : ℂ => ‖z - (a : ℂ)‖) :=
      (continuous_id.sub continuous_const).norm
    have h₁ : IsClosed {z : ℂ | lo a ≤ ‖z - (a : ℂ)‖} :=
      isClosed_le continuous_const hc
    have h₂ : IsClosed {z : ℂ | ‖z - (a : ℂ)‖ ≤ hi a} :=
      isClosed_le hc continuous_const
    exact h₁.inter h₂
  · intro F hF
    have e : {z : ℂ | ∀ a : s, F a z} = ⋂ a : s, (F a : Set ℂ) := by
      ext z
      exact ⟨fun h => mem_iInter.2 h, fun h => mem_iInter.1 h⟩
    change IsClosed {z : ℂ | ∀ a : s, F a z}
    rw [e]
    exact isClosed_iInter hF
  · intro F hF
    exact (isCompact_closedBall (0 : ℂ) D).of_isClosed_subset
      (isClosed_closedBall.inter hF) (fun _ hz => hz.1)
  · intro a h
    have hbad : lo a ≤ 0 := by
      simpa only [sub_self, norm_zero] using h.1
    exact (not_le_of_gt (hpos a)) hbad
  · intro T hT
    exact IsEmbedding.subtypeVal.isCompact_iff.2 hT

-- H need not be specified analytically. Relative closedness and passage
-- of the displayed scalar tests are the only properties used.
theorem compact_of_tests {s : Set ℂ} {K H : Set (U s)}
    (hK : IsCompact K) (hc : IsClosed H) (ht : ∀ w ∈ H, Tests K w) :
    IsCompact H := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hn
  · refine (isCompact_empty : IsCompact (∅ : Set (U s))).of_isClosed_subset hc ?_
    intro w hw
    exfalso
    have hbad : ‖(w : ℂ)‖ ≤ -1 := (ht w hw).1 (-1) (by simp)
    linarith [norm_nonneg (w : ℂ)]
  · have hnorm : Continuous (fun z : U s => ‖(z : ℂ)‖) :=
      continuous_subtypeVal.norm
    obtain ⟨m, _, hm⟩ := hK.exists_isMaxOn hn hnorm.continuousOn
    let D : ℝ := ‖(m : ℂ)‖
    have hD : ∀ z ∈ K, ‖(z : ℂ)‖ ≤ D := fun _ hz => hm hz
    have hext (a : s) : ∃ l u : ℝ, 0 < l ∧
        (∀ z ∈ K, l ≤ ‖(z : ℂ) - (a : ℂ)‖) ∧
        (∀ z ∈ K, ‖(z : ℂ) - (a : ℂ)‖ ≤ u) := by
      have hcont : Continuous (fun z : U s => ‖(z : ℂ) - (a : ℂ)‖) :=
        (continuous_subtypeVal.sub continuous_const).norm
      obtain ⟨x, _, hx⟩ := hK.exists_isMinOn hn hcont.continuousOn
      obtain ⟨y, _, hy⟩ := hK.exists_isMaxOn hn hcont.continuousOn
      refine ⟨‖(x : ℂ) - (a : ℂ)‖, ‖(y : ℂ) - (a : ℂ)‖, ?_,
        fun _ hz => hx hz, fun _ hz => hy hz⟩
      simpa only [dist_eq_norm] using (dist_pos.2 (avoids x a.property))
    choose lo hi hpos hlo hhi using hext
    apply (compactCage s D lo hi hpos).of_isClosed_subset hc
    intro w hw
    exact ⟨mem_closedBall_zero_iff.2 ((ht w hw).1 D hD),
      fun a => bounds (ht w hw) a.property (hlo a) (hhi a)⟩

end PoleComplex
```

Finally, the analytic attachment uses no hull comparison between different manifolds. It changes the source PR's nonvanishing witness from singleton nonmembership to `PoleComplex.avoids`, and applies the core on the resulting open subtype. The declarations in this block are new, not references to declarations already in the PR.

```lean
import PoleComplex
import TauCeti.Geometry.Manifold.Complex.Stein.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

open Set TopologicalSpace Topology
open scoped ContDiff Manifold

namespace TauCeti.FinitePoleExtension

abbrev poleOpen (s : Set ℂ) (hs : s.Finite) : Opens ℂ :=
  ⟨sᶜ, hs.isClosed.isOpen_compl⟩

theorem hullTests {s : Set ℂ} (hs : s.Finite) {K : Set (poleOpen s hs)}
    {w : poleOpen s hs} (hw : w ∈ mholomorphicHull 𝓘(ℂ) K) :
    PoleComplex.Tests (s := s) K w := by
  have hι : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : poleOpen s hs → ℂ) :=
    contMDiff_subtypeVal.mdifferentiable one_ne_zero
  refine ⟨fun B hB => norm_le_of_mem_mholomorphicHull hw hι (B := B) hB, ?_⟩
  intro a ha
  have hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (fun z : poleOpen s hs => (z : ℂ) - a) :=
    (mdifferentiable_iff_differentiable.2 (differentiable_id.sub_const a)).comp hι
  have hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (fun z : poleOpen s hs => ((z : ℂ) - a)⁻¹) := fun z =>
    (mdifferentiableAt_iff_differentiableAt.2
      ((differentiableAt_id.sub_const a).inv
        (sub_ne_zero.2 (PoleComplex.avoids (s := s) z ha)))).comp z (hι z)
  exact ⟨fun B hB => norm_le_of_mem_mholomorphicHull hw hf (B := B) hB,
    fun B hB => norm_le_of_mem_mholomorphicHull hw hg (B := B) hB⟩

theorem hullBounds {s : Set ℂ} (hs : s.Finite) {K : Set (poleOpen s hs)}
    {w : poleOpen s hs} (hw : w ∈ mholomorphicHull 𝓘(ℂ) K)
    {a : ℂ} (ha : a ∈ s) {r R : ℝ}
    (hl : ∀ z ∈ K, r ≤ ‖(z : ℂ) - a‖)
    (hu : ∀ z ∈ K, ‖(z : ℂ) - a‖ ≤ R) :
    r ≤ ‖(w : ℂ) - a‖ ∧ ‖(w : ℂ) - a‖ ≤ R :=
  PoleComplex.bounds (hullTests hs hw) ha hl hu

theorem stein (s : Set ℂ) (hs : s.Finite) :
    IsSteinManifold 𝓘(ℂ) (poleOpen s hs) where
  isCompact_mholomorphicHull {K} hK :=
    PoleComplex.compact_of_tests (s := s) hK isClosed_mholomorphicHull
      (fun _ hw => hullTests hs hw)
  exists_mdifferentiable_apply_ne {x y} hxy :=
    ⟨Subtype.val, contMDiff_subtypeVal.mdifferentiable one_ne_zero,
      Subtype.val_injective.ne hxy⟩
  exists_mdifferentiable_injective_mfderiv x :=
    ⟨Subtype.val, contMDiff_subtypeVal.mdifferentiable one_ne_zero,
      Manifold.mfderiv_subtype_val_injective x⟩

end TauCeti.FinitePoleExtension
```