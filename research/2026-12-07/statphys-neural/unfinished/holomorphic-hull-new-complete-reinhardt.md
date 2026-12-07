The hull of a union of coordinate circles is the **union of the filled coordinate discs**, not their product or their convex hull. There is a common generalization of this calculation and the unequal-radius torus calculation: one can fill the coordinate tori of an arbitrary family of faces *simultaneously*, without introducing any new faces.

### Coordinate-face hull theorem

Let \(I\) be finite, \(a\in\mathbb C^I\), and \(r:I\to\mathbb R\). For \(F\subseteq I\), put
\[
\begin{aligned}
T_F&=\{z:z_j=a_j\ (j\notin F),\quad |z_i-a_i|=r_i\ (i\in F)\},\\
D_F&=\{z:z_j=a_j\ (j\notin F),\quad |z_i-a_i|\le r_i\ (i\in F)\}.
\end{aligned}
\]
For **any** family \(\mathcal F\subseteq 2^I\), with \(K=\bigcup_{F\in\mathcal F}T_F\), one has
\[
\boxed{\quad
\operatorname{mholomorphicHull}(K)
=\widehat K_{\rm poly}
=\bigcup_{F\in\mathcal F}D_F .
\quad}
\]
Here the ambient manifold is the model space \(\mathbb C^I\). Use the all-bounds definition of polynomial hull: every bound \(B\) for \(|p|\) on \(K\) must hold at the test point, for every complex polynomial \(p\). This agrees with the usual supremum test for nonempty compact \(K\) and gives the empty hull for \(K=\varnothing\), by testing \(p=1,\ B=0\).

**Lower inclusion.** Fix \(F\), an entire \(f\), and a bound \(|f|\le B\) on \(K\). If an active radius is negative, \(D_F\) is empty. Otherwise, starting with \(T_F\), replace one active circle at a time by its closed disc. At each step fix *all the other coordinates*, including any coordinates already allowed to range over discs. In the remaining coordinate the slice of \(f\) is entire and is bounded by \(B\) on the circle by the previous step. The one-variable maximum modulus principle gives the same bound throughout the disc. For radius zero there is nothing to extend. Finite induction gives the bound on \(D_F\). This is exactly the bound needed in `TauCeti.mem_mholomorphicHull_iff`. Since polynomials are entire, this proves
\[
\bigcup_F D_F\ \subseteq\ \operatorname{mholomorphicHull}(K)\
\subseteq\ \widehat K_{\rm poly}.
\]

**Upper inclusion, with explicit polynomial tests.** Discard every face containing a negative-radius coordinate: both its sets are empty. Call the remaining family \(\mathcal G\). If it is empty we are done. Otherwise let \(J=\bigcup\mathcal G\), and write \(q_i(z)=z_i-a_i\). On \(K\) one has
\[
 |q_i|\le
 \begin{cases}r_i&i\in J,\\0&i\notin J.\end{cases}
\]
Indeed, on each surviving face \(q_i\) either has modulus \(r_i\) or is identically zero. Thus these bounds hold throughout the polynomial hull.

There is a second, essential test. For each \(S\subseteq I\) not contained in any \(F\in\mathcal G\), the polynomial
\[
p_S=\prod_{i\in S}q_i
\]
vanishes on every face torus in the union. It must vanish throughout the polynomial hull. For \(x\) in that hull take \(S=\{i:x_i\ne a_i\}\). Then \(p_S(x)\ne0\), including for \(S=\varnothing\) by the empty-product convention. Consequently \(S\subseteq F\) for some surviving face \(F\). Outside \(F\), \(x\) is anchored at \(a\); inside \(F\), the coordinate bounds give exactly \(x\in D_F\). This proves the formula. In fact it suffices to test the monomials of the **inclusion-minimal** forbidden sets, since every forbidden set contains one.

Two specializations distinguish the result from the sphere theorem in the diff:

* For \(\mathcal F=\{I\}\), the hull of the distinguished torus is the entire closed polydisc. One negative radius makes both empty; a zero radius freezes that coordinate. For \(I=\varnothing\) both are the singleton empty tuple.
* For \(\mathcal F=\{\{i\}:i\in I\}\), the hull consists of the anchored coordinate discs for indices with \(r_i\ge0\). A zero-radius circle contributes the center, a negative-radius circle contributes **nothing**, and if \(I=\varnothing\) this union and its hull are empty. In the two unit axes at the origin, \((1/2,1/2)\) is even in the real convex hull of the circles, but \(z_1z_2\) excludes it from the polynomial hull. Thus convex separation alone misses part of the upper inclusion.

### Standalone Lean inequality core

This is a Mathlib-only Lean 4.33.1-targeted file, not a claim of a logged compilation. `pi_bound` only needs *separately* entire slices. For a face \(F\), use radius \(r_i\) on \(F\) and radius \(0\) off \(F\); no subspace chart or reindexing of \(F\) is needed.

```lean
import Mathlib

open Metric Set

namespace FaceCircle

theorem disk_bound (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (c : ℂ) (r B : ℝ)
    (hb : ∀ w ∈ sphere c r, ‖g w‖ ≤ B)
    {z : ℂ} (hz : z ∈ closedBall c r) : ‖g z‖ ≤ B := by
  rcases eq_or_ne r 0 with h | h
  · subst r
    apply hb z
    simpa only [Metric.sphere_zero, Metric.closedBall_zero] using hz
  · exact Complex.norm_le_of_forall_mem_frontier_norm_le
      (U := ball c r) isBounded_ball hg.diffContOnCl
      (by rwa [frontier_ball c h]) ((closure_ball c h).symm ▸ hz)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem entire_slice {f : (ι → ℂ) → ℂ} (hf : Differentiable ℂ f)
    (x : ι → ℂ) (i : ι) :
    Differentiable ℂ (fun w : ℂ => f (Function.update x i w)) := by
  have hu : Differentiable ℂ (fun w : ℂ => Function.update x i w) := by
    apply differentiable_pi.2
    intro j
    by_cases h : j = i
    · subst j
      simpa [Function.update] using
        (differentiable_id : Differentiable ℂ (fun w : ℂ => w))
    · simpa [Function.update, h] using
        (differentiable_const (x j) :
          Differentiable ℂ (fun _ : ℂ => x j))
  exact hf.comp hu

theorem pi_bound (a : ι → ℂ) (r : ι → ℝ) (f : (ι → ℂ) → ℂ) (B : ℝ)
    (hsep : ∀ (x : ι → ℂ) (i : ι),
      Differentiable ℂ (fun w : ℂ => f (Function.update x i w)))
    (hT : ∀ x : ι → ℂ,
      (∀ i, x i ∈ sphere (a i) (r i)) → ‖f x‖ ≤ B) :
    ∀ x : ι → ℂ, (∀ i, x i ∈ closedBall (a i) (r i)) → ‖f x‖ ≤ B := by
  -- s indexes the coordinates already extended to closed discs.
  have mixed : ∀ s : Finset ι, ∀ x : ι → ℂ,
      (∀ i ∈ s, x i ∈ closedBall (a i) (r i)) →
      (∀ i, i ∉ s → x i ∈ sphere (a i) (r i)) →
      ‖f x‖ ≤ B := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro x _ hs
        exact hT x (fun i => hs i (by simp))
    | @insert i s his ih =>
        intro x hd hs
        have hb : ∀ w ∈ sphere (a i) (r i),
            ‖f (Function.update x i w)‖ ≤ B := by
          intro w hw
          apply ih (Function.update x i w)
          · intro j hj
            have hji : j ≠ i := by
              intro e
              subst j
              exact his hj
            have hj' : j ∈ insert i s := by simp [hj]
            simpa [Function.update, hji] using hd j hj'
          · intro j hj
            by_cases e : j = i
            · subst j
              simpa [Function.update] using hw
            · have hj' : j ∉ insert i s := by simp [e, hj]
              simpa [Function.update, e] using hs j hj'
        have he : Function.update x i (x i) = x := by
          funext j
          by_cases e : j = i
          · subst j
            simp [Function.update]
          · simp [Function.update, e]
        have hh := disk_bound (fun w : ℂ => f (Function.update x i w))
          (hsep x i) (a i) (r i) B hb (z := x i) (hd i (by simp))
        simpa only [he] using hh
  intro x hx
  exact mixed Finset.univ x (fun i _ => hx i)
    (fun i hi => (hi (Finset.mem_univ i)).elim)

end FaceCircle
```

### The Tau Ceti wrapper and the source boundary

The supplied `TauCeti.mholomorphicHull_pi_closedBall` computes the hull of the **filled** product. It supplies the upper inclusion for the single torus by monotonicity, but not the lower inclusion. The precise analytic bridge for the latter is to turn `MDifferentiable` of a hull test function into differentiability of `w ↦ f (Function.update x i w)`. `mdifferentiable_iff_differentiable.1` is used in the diff itself; `entire_slice` above handles the coordinate insertion. With the core and `TauCeti.Geometry.Manifold.Complex.Stein.Hull` imported, the resulting wrapper is:

```lean
open Metric Set
open scoped Manifold

namespace TauCeti

theorem mholomorphicHull_pi_sphere_complex {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (r : ι → ℝ) :
    mholomorphicHull 𝓘(ℂ, ι → ℂ)
        (Set.pi Set.univ fun i => sphere (a i) (r i)) =
      Set.pi Set.univ fun i => closedBall (a i) (r i) := by
  classical
  refine subset_antisymm ?_ ?_
  · have hsub : (Set.pi Set.univ fun i => sphere (a i) (r i)) ⊆
        (Set.pi Set.univ fun i => closedBall (a i) (r i)) :=
      fun z hz i hi => Metric.sphere_subset_closedBall (hz i hi)
    exact (mholomorphicHull_mono hsub).trans_eq (mholomorphicHull_pi_closedBall a r)
  · intro x hx
    rw [mem_mholomorphicHull_iff]
    intro f hf B hB
    exact FaceCircle.pi_bound a r f B
      (FaceCircle.entire_slice (mdifferentiable_iff_differentiable.1 hf))
      (fun z hz => hB z (fun i _ => hz i))
      x (fun i => hx i (Set.mem_univ i))

end TauCeti
```

This wrapper is for the **holomorphic** hull. The supplied diff exposes no polynomial-hull declaration. The arbitrary-family polynomial result above is a mathematical proof, not a claim that a Tau Ceti polynomial API or a Lean formalization of the forbidden-monomial argument exists.

**Dimension audit.** In the supplied declarations, `TauCeti.mholomorphicHull_subset_closedConvexHull`, `IsClosed.mholomorphicHull_eq_of_convex`, and `TauCeti.mholomorphicHull_closedBall` have no finite-dimensionality or completeness binder. `TauCeti.mholomorphicHull_pi_closedBall` requires `[Fintype ι]`, **not** finite-dimensional fibers. `TauCeti.mholomorphicHull_sphere` adds `[Nontrivial E]`; `TauCeti.mholomorphicHull_singleton` is in the separate Stein-manifold section. The diff gives the call to the imported `Complex.norm_le_of_forall_mem_frontier_norm_le`, not its declaration or an elaboration log. The new inequality core uses it **only with domain \(\mathbb C\)**; it does not rely on inferring properness or finite dimensionality for any abstract fiber.

There is a sharp fiber caveat if extending the torus formula beyond scalar coordinates. With all radii nonnegative, a trivial fiber of **positive** radius makes the product of spheres empty while the product of closed balls contains \(a\). Conversely, if every positive-radius fiber is nontrivial, the filling proof still works mathematically without fiber compactness: for a disc step at \(x_i\), choose a unit vector \(v\) on the line of \(x_i-a_i\) (any unit vector if \(x_i=a_i\)) and restrict to \(\zeta\mapsto a_i+\zeta v\). The scalar circle of radius \(r_i\) maps into the fiber sphere, and the scalar disc reaches \(x_i\). Zero-radius fibers need no step. Thus it is nontriviality at the *positive-radius coordinates*, not finite dimensionality of the fibers, that is essential.