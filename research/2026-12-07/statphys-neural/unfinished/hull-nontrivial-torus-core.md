Let \(I\) be finite, \(a\in\mathbb C^I\), and \(r\in[0,\infty)^I\). Define the closed polydisc and its distinguished boundary by
\[
 D=\{z:\ \forall i,\ |z_i-a_i|\le r_i\},\qquad
 T=\{z:\ \forall i,\ |z_i-a_i|=r_i\}.
\]
Here “distinguished boundary” means the **product of the coordinate circles**, with a radius-zero circle equal to its center; it does not mean the ambient topological frontier. Then
\[
 \boxed{\ \widehat T_{\rm poly}=D,\qquad
         \max_{z\in D}|p(z)|=\max_{z\in T}|p(z)|
         \quad\text{for every complex coordinate polynomial }p.\ }
\]

**Relation to the source.** `TauCeti.mholomorphicHull_pi_closedBall` in `pr55029.diff` has the *filled product* as input and uses holomorphic tests. It is not the assertion above. `TauCeti.mholomorphicHull_sphere` uses `Complex.norm_le_of_forall_mem_frontier_norm_le` on one ball; it is this one-ball analytic step that can be iterated, not the closed-convex-hull inclusion. In particular, the latter would not show that a point of \(D\) passes all the tests on \(T\).

### Proof

Use the bound formulation of the polynomial hull: \(x\in\widehat K_{\rm poly}\) if for every coordinate polynomial \(p\) and real \(B\),
\[
 \bigl(\forall y\in K,\ |p(y)|\le B\bigr)\ \Longrightarrow\ |p(x)|\le B.
\]
For nonempty compact \(K\) this is the usual supremum definition; it also makes sense without a convention for \(\sup\varnothing\).

Let \(J=\{i:r_i>0\}\). Extension by \(a_i\) on \(I\setminus J\) gives an affine map \(e:\mathbb C^J\to\mathbb C^I\) identifying the smaller polydisc and torus with \(D\) and \(T\), respectively. Indeed, both the disc and circle conditions force \(z_i=a_i\) at every discarded index. The restriction \(q=p\circ e\) is still a polynomial, by substitution of constants.

Fix \(z\) in the smaller polydisc and order \(J=\{j_1,\ldots,j_m\}\). Start at \(z^{(0)}=z\). At step \(k\), freeze all coordinates of \(z^{(k-1)}\) except \(j_k\). The restriction of \(q\) is a one-variable polynomial \(g(w)\). On \(|w-a_{j_k}|\le r_{j_k}\), its modulus is bounded by its maximum on the circle, by the one-variable maximum-modulus principle; this includes a constant slice. The circle is nonempty and compact, so choose a maximizing \(w\) there and replace coordinate \(j_k\) by \(w\). Then
\[
 |q(z^{(k-1)})|\le |q(z^{(k)})|.
\]
The replacement keeps all previously treated coordinates on their circles. Thus \(e(z^{(m)})\in T\) dominates \(e(z)\) in \(p\)-modulus. If \(J=\varnothing\), there are no replacements and \(D=T=\{a\}\). This proves \(D\subseteq\widehat T_{\rm poly}\), and gives the maximum identity since \(T\subseteq D\) and \(T\) is nonempty compact.

Conversely, for \(x\notin D\) choose \(j\) with \(|x_j-a_j|>r_j\). The single degree-one test \(p_j(z)=z_j-a_j\) has modulus exactly \(r_j\) everywhere on \(T\). Hence \(x\notin\widehat T_{\rm poly}\). No separation theorem or polynomial approximation of holomorphic functions is needed.

### Affine parameterization and sharp bounds

With \(U=\{u:\forall i,\ |u_i|=1\}\), set \(A(u)_i=a_i+r_i u_i\). Then \(A(U)=T\): a preimage of \(x\in T\) has \(u_i=(x_i-a_i)/r_i\) if \(r_i>0\), and can take \(u_i=1\) otherwise. In the finite-product sup norm, for **every** \(u\in U\),
\[
 \|A(u)-a\|_\infty=\|r\|_\infty,\qquad
 \|A(u)-a\|_\infty\le B
 \ \Longleftrightarrow\ 0\le B\ \land\ \forall i,\ r_i\le B.
\]
This follows from the exact coordinate moduli; the zero-dimensional norm is zero. Thus the centered bound \(\|r\|_\infty\) for \(D\) is attained on all of \(T\), even though membership in the sup-norm ball of that radius need not imply membership in the unequal polydisc. The sharp *uncentered* upper bound on both \(D\) and \(T\) is \(\|(|a_i|+r_i)_i\|_\infty\): the triangle inequality gives the bound, and taking \(u_i=a_i/|a_i|\) when \(a_i\ne0\), \(u_i=1\) otherwise, attains it simultaneously in every coordinate.

### Standalone Lean

The code uses a local predicate for polynomial **functions**: constants and coordinates closed under addition and multiplication. This gives exactly evaluations of coordinate polynomials (expand a polynomial as a finite sum of monomials in one direction, induct on the constructors in the other). `bound_iff` expresses the polynomial sup-norm conclusion as equality of **all upper bounds**; in fact its proof only needs entire coordinate slices. This is standalone code against Mathlib, not a claim of compilation; no build log was supplied.

```lean
import Mathlib

noncomputable section
open Set Metric

namespace PolydiscBoundary

variable {ι : Type*}

def disc (a : ι → ℂ) (r : ι → ℝ) : Set (ι → ℂ) :=
  {x | ∀ i, ‖x i - a i‖ ≤ r i}

def torus (a : ι → ℂ) (r : ι → ℝ) : Set (ι → ℂ) :=
  {x | ∀ i, ‖x i - a i‖ = r i}

def phases (ι : Type*) : Set (ι → ℂ) :=
  {u | ∀ i, ‖u i‖ = 1}

def aff (a : ι → ℂ) (r : ι → ℝ) (u : ι → ℂ) : ι → ℂ :=
  fun i => a i + (r i : ℂ) * u i

variable {r : ι → ℝ} {u : ι → ℂ}

theorem coord (a : ι → ℂ) (hr : ∀ i, 0 ≤ r i) (hu : u ∈ phases ι) (i : ι) :
    ‖aff a r u i - a i‖ = r i := by
  have e : aff a r u i - a i = (r i : ℂ) * u i := by
    unfold aff
    abel
  simp [e, norm_mul, hu i, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr i)]

theorem image_aff (a : ι → ℂ) (hr : ∀ i, 0 ≤ r i) :
    aff a r '' phases ι = torus a r := by
  classical
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩ i
    exact coord a hr hv i
  · intro hx
    change ∀ i, ‖x i - a i‖ = r i at hx
    let v : ι → ℂ := fun i =>
      if r i = 0 then 1 else (x i - a i) / (r i : ℂ)
    refine ⟨v, ?_, ?_⟩
    · intro i
      by_cases hi : r i = 0
      · simp [v, hi]
      · simp [v, hi, norm_div, hx i, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hr i)]
    · funext i
      by_cases hi : r i = 0
      · have hxi : x i = a i :=
          sub_eq_zero.mp (norm_eq_zero.mp ((hx i).trans hi))
        simp [aff, hi, hxi]
      · have hc : (r i : ℂ) ≠ 0 := by exact_mod_cast hi
        simp only [aff, v, if_neg hi]
        field_simp [hc] <;> ring

theorem aff_le_iff [Fintype ι] (a : ι → ℂ) (hr : ∀ i, 0 ≤ r i)
    (hu : u ∈ phases ι) (B : ℝ) :
    ‖aff a r u - a‖ ≤ B ↔ 0 ≤ B ∧ ∀ i, r i ≤ B := by
  constructor
  · intro h
    have h0 : 0 ≤ B := (norm_nonneg _).trans h
    refine ⟨h0, fun i => ?_⟩
    have hi := (pi_norm_le_iff_of_nonneg h0).1 h i
    change ‖aff a r u i - a i‖ ≤ B at hi
    simpa only [coord a hr hu i] using hi
  · rintro ⟨h0, hb⟩
    apply (pi_norm_le_iff_of_nonneg h0).2
    intro i
    change ‖aff a r u i - a i‖ ≤ B
    simpa only [coord a hr hu i] using hb i

theorem aff_norm [Fintype ι] (a : ι → ℂ) (hr : ∀ i, 0 ≤ r i)
    (hu : u ∈ phases ι) : ‖aff a r u - a‖ = ‖r‖ := by
  have hri (i : ι) : ‖r i‖ = r i := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hr i)]
  apply le_antisymm
  · apply (aff_le_iff a hr hu _).2
    have h : ∀ i, ‖r i‖ ≤ ‖r‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg r)).1 (le_refl ‖r‖)
    exact ⟨norm_nonneg _, fun i => by simpa only [hri i] using h i⟩
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    have h := ((aff_le_iff a hr hu _).1 (le_refl ‖aff a r u - a‖)).2 i
    simpa only [hri i] using h

private theorem diskStep {g : ℂ → ℂ} {c z : ℂ} {s B : ℝ}
    (hg : Differentiable ℂ g) (hz : ‖z - c‖ ≤ s)
    (h : ∀ w, ‖w - c‖ = s → ‖g w‖ ≤ B) : ‖g z‖ ≤ B := by
  by_cases hs : s = 0
  · subst s
    exact h z (le_antisymm hz (norm_nonneg _))
  · have hz' : z ∈ closedBall c s := by
      simpa [mem_closedBall, dist_eq_norm] using hz
    have hb : ∀ w ∈ sphere c s, ‖g w‖ ≤ B := by
      intro w hw
      exact h w (by simpa [mem_sphere, dist_eq_norm] using hw)
    exact Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball c s)
      isBounded_ball hg.diffContOnCl (by rwa [frontier_ball c hs])
      ((closure_ball c hs).symm ▸ hz')

theorem bound_iff [Fintype ι] [DecidableEq ι] {a : ι → ℂ}
    {p : (ι → ℂ) → ℂ}
    (hf : ∀ (x : ι → ℂ) (j : ι),
      Differentiable ℂ (fun w : ℂ => p (Function.update x j w))) (B : ℝ) :
    (∀ x ∈ disc a r, ‖p x‖ ≤ B) ↔ (∀ x ∈ torus a r, ‖p x‖ ≤ B) := by
  constructor
  · intro h x hx
    exact h x (fun i => (hx i).le)
  · intro h
    -- Coordinates outside s are already required to be on their circles.
    have aux : ∀ s : Finset ι, ∀ x ∈ disc a r,
        (∀ i, i ∉ s → ‖x i - a i‖ = r i) → ‖p x‖ ≤ B := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          intro x _ he
          exact h x (fun i => he i (by simp))
      | @insert j s hj ih =>
          intro x hx he
          have hg : ‖p (Function.update x j (x j))‖ ≤ B := by
            apply diskStep (g := fun w => p (Function.update x j w))
              (c := a j) (z := x j) (hf x j) (hx j)
            intro w hw
            apply ih (Function.update x j w)
            · intro i
              by_cases hij : i = j
              · subst i
                simpa using hw.le
              · simpa [Function.update_of_ne hij] using hx i
            · intro i hi
              by_cases hij : i = j
              · subst i
                simpa using hw
              · have ho : i ∉ insert j s := by simp [hij, hi]
                simpa [Function.update_of_ne hij] using he i ho
          have e : Function.update x j (x j) = x := by
            funext i
            by_cases hij : i = j
            · subst i
              simp
            · simp [Function.update_of_ne hij]
          simpa only [e] using hg
    intro x hx
    exact aux Finset.univ x hx (fun i hi => False.elim (hi (Finset.mem_univ i)))

inductive PolyFn (ι : Type*) : ((ι → ℂ) → ℂ) → Prop where
  | cn (b : ℂ) : PolyFn ι (fun _ => b)
  | coordFn (i : ι) : PolyFn ι (fun x => x i)
  | add {p q : (ι → ℂ) → ℂ} :
      PolyFn ι p → PolyFn ι q → PolyFn ι (fun x => p x + q x)
  | mul {p q : (ι → ℂ) → ℂ} :
      PolyFn ι p → PolyFn ι q → PolyFn ι (fun x => p x * q x)

private theorem slices [DecidableEq ι] {p : (ι → ℂ) → ℂ} (hp : PolyFn ι p)
    (x : ι → ℂ) (j : ι) :
    Differentiable ℂ (fun w : ℂ => p (Function.update x j w)) := by
  induction hp with
  | cn b => exact differentiable_const b
  | coordFn i =>
      by_cases hij : i = j
      · subst i
        simpa using (differentiable_id : Differentiable ℂ (fun w : ℂ => w))
      · simpa [Function.update_of_ne hij] using
          (differentiable_const (x i) : Differentiable ℂ (fun _ : ℂ => x i))
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik

def pHull (K : Set (ι → ℂ)) : Set (ι → ℂ) :=
  {x | ∀ p : (ι → ℂ) → ℂ, PolyFn ι p → ∀ B : ℝ,
    (∀ y ∈ K, ‖p y‖ ≤ B) → ‖p x‖ ≤ B}

theorem pHull_torus [Fintype ι] (a : ι → ℂ) (r : ι → ℝ) :
    pHull (torus a r) = disc a r := by
  classical
  ext x
  constructor
  · intro hx i
    let p : (ι → ℂ) → ℂ := fun y => y i + (-(a i))
    have hp : PolyFn ι p := PolyFn.add (PolyFn.coordFn i) (PolyFn.cn (-(a i)))
    have hb : ∀ y ∈ torus a r, ‖p y‖ ≤ r i := by
      intro y hy
      simpa only [p, sub_eq_add_neg] using (hy i).le
    simpa only [p, sub_eq_add_neg] using hx p hp (r i) hb
  · intro hx p hp B hb
    exact ((bound_iff (a := a) (r := r) (slices hp) B).2 hb) x hx

end PolydiscBoundary
```

### Where the conventions matter

* **Empty index.** In \(\mathbb C^\varnothing\) there is one point. The empty product of circles contains that point, whereas the frontier of the filled product is empty. Substituting the frontier for \(T\) therefore gives the wrong hull: the constant polynomial \(1\) with bound \(0\) excludes the point from the hull of the empty set. Also, at \(B=-1\), the coordinate assertion \(\forall i,\ r_i\le B\) is vacuous but the norm assertion \(0\le -1\) is false. This is exactly why `aff_le_iff` retains \(0\le B\).
* **Negative coordinate radius.** Already in one coordinate with \(a=0,\ r=-1\), the metric circle and disc are both empty, while the signed affine phase image \(u\mapsto -u\) is the entire unit circle and its hull contains \(0\). In general the affine formula produces coordinate modulus \(|r_i|\), not \(r_i\); thus nonnegativity is sharp for `image_aff`. It is **not** necessary for `pHull_torus` under the metric definitions: a negative entry makes both input and claimed output empty, and \(\widehat\varnothing_{\rm poly}=\varnothing\) by the same constant test.