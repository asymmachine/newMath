Let \(a:\operatorname{Fin}(n)\to\mathbb C\), with no injectivity assumption, and put \(U_a=\mathbb C\setminus\operatorname{range}(a)\). Then
\[
F_a:U_a\longrightarrow \mathbb C\times\mathbb C^n,\qquad
z\longmapsto \bigl(z,((z-a_i)^{-1})_i\bigr)
\]
is a **proper holomorphic embedding**. Its image is the closed affine curve
\[
V_a=\{(s,w):\ \forall i,\ (s-a_i)w_i=1\}.
\]
Moreover, multiplying the reciprocal coordinates gives a polynomial isomorphism of \(V_a\) with a closed affine curve in \(\mathbb C^2\), regardless of the number of punctures.

### Proof

The finite set \(\operatorname{range}(a)\) is closed, so \(U_a\) is open. It is nonempty: the real number \(R=1+\sum_i |a_i|\), viewed in \(\mathbb C\), has modulus greater than that of every puncture. All coordinates of \(F_a\) are holomorphic on \(U_a\).

For \(z\in U_a\), cancellation gives \((z-a_i)(z-a_i)^{-1}=1\) for every \(i\). Conversely, if \((s,w)\in V_a\), then for each \(i\) the equation implies **both** \(s-a_i\ne 0\) and \(w_i=(s-a_i)^{-1}\). Thus \(s\in U_a\) and \(F_a(s)=(s,w)\). In particular the inverse on the image is just first-coordinate projection. It is continuous as a map \(V_a\to U_a\) by the subspace topology, so \(F_a\) is a topological embedding.

Each defining equation is the equalizer of a continuous polynomial and the constant \(1\); hence \(V_a\) is closed **in the full target**. This last qualification matters: applying the PR's `MDifferentiable.isSmoothEmbedding_graph` to the reciprocal tuple treats its graph in \(U_a\times\mathbb C^n\), not in \(\mathbb C\times\mathbb C^n\). For compact \(K\) in the full target, \(K\cap V_a\) is compact, and its image under the continuous inverse \(V_a\to U_a\) is precisely \(F_a^{-1}(K)\). This proves properness.

In the open-set tangent coordinates the complex differential is
\[
dF_a(z)v=\left(v,\left(-\frac{v}{(z-a_i)^2}\right)_i\right).
\]
First-coordinate projection is a linear left inverse, so the differential is injective, including when \(n=0\). One can also see the analytic submanifold directly: the biholomorphic change of coordinates on \(U_a\times\mathbb C^n\) given by
\[
(s,w)\longmapsto (s,w-((s-a_i)^{-1})_i)
\]
takes \(V_a\) to \(U_a\times\{0\}\). Thus the closed image has complex dimension one.

For the **empty list**, \(U_a=\mathbb C\), the equations are vacuous, and \(F_a\) is the identity under \(\mathbb C\times\mathbb C^0\simeq\mathbb C\). For **duplicates**, if \(a_i=a_j\), the two equations force \(w_i=w_j\); the domain does not change, and the additional coordinate is redundant. Neither the range proof nor the differential proof requires distinctness.

In `TauCeti/Geometry/Manifold/Complex/ProperEmbedding.lean`, the \(n=1,\ a_0=0\) specialization is `TauCeti.range_complexHyperbolaEmbedding`. The general results applicable with the hypotheses just proved are `TauCeti.isSmoothEmbedding_of_isProperMap_of_injective_mfderiv` (every smoothness order) and `TauCeti.isMAnalyticSubmanifold_range_of_isProperMap_of_injective_mfderiv` (the latter uses nonemptiness). With target `Fin (n + 1) → ℂ`, the target coordinate equivalence in the latter theorem can be the identity.

### A two-coordinate consequence

Set \(P(s)=\prod_i(s-a_i)\) and \(P_i(s)=\prod_{j\ne i}(s-a_j)\), **omitting an index, not all occurrences of its value**. There are mutually inverse polynomial maps
\[
\begin{aligned}
V_a &\longrightarrow \{(s,t):P(s)t=1\}, &
(s,w)&\longmapsto(s,\textstyle\prod_i w_i),\\
\{(s,t):P(s)t=1\}&\longrightarrow V_a, &
(s,t)&\longmapsto(s,(P_i(s)t)_i).
\end{aligned}
\]
The first map lands in its target by multiplying the defining equations. The second does because \((s-a_i)P_i(s)t=P(s)t=1\). Both preserve \(s\), and on either locus the remaining coordinates are uniquely determined by \(s\); thus the maps are inverse. This also works for the empty product, when the plane equation is \(t=1\).

Consequently \(z\mapsto(z,1/P(z))\) is already a proper holomorphic embedding into \(\mathbb C^2\): it identifies \(U_a\) biholomorphically with the displayed closed plane curve. For at least one puncture, two is the least possible affine target dimension. Indeed, a proper holomorphic embedding into \(\mathbb C\) would have open image by the inverse function theorem and closed image by properness. Its nonempty image would be all of \(\mathbb C\). But \(U_a\) is not simply connected: a sufficiently small circle about a removed point \(b\) lies in \(U_a\) and has winding number one about \(b\), whereas a loop contractible in \(U_a\) has winding number zero about \(b\). In particular the open inclusion \(U_a\hookrightarrow\mathbb C\) is not a substitute for the reciprocal-coordinate embedding.

### Standalone Lean core

Here the first coordinate is `0` and the denominator indexed by `i : Fin n` uses coordinate `i.succ`. `graphEquiv` gives the actual equivalence with the equation subtype, not just equality of sets. For closedness the proof takes **one vector-valued equalizer**, so it needs no special intersection lemma or nonempty-index assumption.

```lean
import Mathlib

noncomputable section

open Function Set Topology

namespace TauCeti.FinitePunctures

variable {n : ℕ}

abbrev Dom (a : Fin n → ℂ) := {z : ℂ // ∀ i : Fin n, z ≠ a i}

abbrev Ambient (n : ℕ) := Fin (n + 1) → ℂ

def graphMap (a : Fin n → ℂ) (z : Dom a) (j : Fin (n + 1)) : ℂ :=
  Fin.cases (motive := fun _ => ℂ) z.val (fun i => (z.val - a i)⁻¹) j

@[simp] theorem graphMap_zero (a : Fin n → ℂ) (z : Dom a) :
    graphMap a z 0 = z.val := rfl

@[simp] theorem graphMap_succ (a : Fin n → ℂ) (z : Dom a) (i : Fin n) :
    graphMap a z i.succ = (z.val - a i)⁻¹ := rfl

def locus (a : Fin n → ℂ) : Set (Ambient n) :=
  {p | ∀ i : Fin n, (p 0 - a i) * p i.succ = 1}

theorem nonempty_dom (a : Fin n → ℂ) : Nonempty (Dom a) := by
  classical
  by_contra h
  have hr : Set.range a = Set.univ := by
    apply Set.ext
    intro z
    constructor
    · intro _
      exact Set.mem_univ z
    · intro _
      by_contra hz
      exact h ⟨⟨z, fun i hi => hz ⟨i, hi.symm⟩⟩⟩
  have hf := Set.finite_range a
  rw [hr] at hf
  exact Set.infinite_univ hf

theorem graph_mem (a : Fin n → ℂ) (z : Dom a) :
    graphMap a z ∈ locus a := by
  intro i
  change (z.val - a i) * (z.val - a i)⁻¹ = 1
  exact mul_inv_cancel₀ (sub_ne_zero.mpr (z.property i))

def recover (a : Fin n → ℂ) (p : locus a) : Dom a :=
  ⟨p.val 0, fun i =>
    sub_ne_zero.mp (left_ne_zero_of_mul_eq_one (p.property i))⟩

theorem graph_recover (a : Fin n → ℂ) (p : locus a) :
    graphMap a (recover a p) = p.val := by
  funext j
  refine Fin.cases
    (motive := fun k => graphMap a (recover a p) k = p.val k) ?_ ?_ j
  · rfl
  · intro i
    change (p.val 0 - a i)⁻¹ = p.val i.succ
    exact (eq_inv_of_mul_eq_one_right (p.property i)).symm

def graphEquiv (a : Fin n → ℂ) : Dom a ≃ locus a where
  toFun z := ⟨graphMap a z, graph_mem a z⟩
  invFun := recover a
  left_inv z := Subtype.ext rfl
  right_inv p := Subtype.ext (graph_recover a p)

theorem range_graphMap (a : Fin n → ℂ) :
    Set.range (graphMap a) = locus a := by
  apply Set.ext
  intro p
  constructor
  · rintro ⟨z, rfl⟩
    exact graph_mem a z
  · intro hp
    exact ⟨recover a ⟨p, hp⟩, graph_recover a ⟨p, hp⟩⟩

theorem mem_range_graphMap_iff (a : Fin n → ℂ) (p : Ambient n) :
    p ∈ Set.range (graphMap a) ↔
      ∀ i : Fin n, (p 0 - a i) * p i.succ = 1 := by
  change p ∈ Set.range (graphMap a) ↔ p ∈ locus a
  rw [range_graphMap]

theorem injective_graphMap (a : Fin n → ℂ) : Injective (graphMap a) :=
  fun _ _ h => Subtype.ext (congrFun h (0 : Fin (n + 1)))

theorem isClosed_locus (a : Fin n → ℂ) : IsClosed (locus a) := by
  let G : Ambient n → (Fin n → ℂ) :=
    fun p i => (p 0 - a i) * p i.succ
  have hG : Continuous G := by
    refine continuous_pi fun i => ?_
    have h0 : Continuous (fun p : Ambient n => p 0) := continuous_apply _
    have hi : Continuous (fun p : Ambient n => p i.succ) := continuous_apply _
    have ha : Continuous (fun _ : Ambient n => a i) := continuous_const
    exact (h0.sub ha).mul hi
  have hs : locus a = {p : Ambient n | G p = fun _ : Fin n => (1 : ℂ)} := by
    apply Set.ext
    intro p
    change (∀ i : Fin n, (p 0 - a i) * p i.succ = 1) ↔
      G p = fun _ : Fin n => (1 : ℂ)
    constructor
    · intro hp
      exact funext hp
    · intro hp i
      exact congrFun hp i
  rw [hs]
  exact isClosed_eq hG continuous_const

theorem isClosed_range_graphMap (a : Fin n → ℂ) :
    IsClosed (Set.range (graphMap a)) := by
  rw [range_graphMap]
  exact isClosed_locus a

theorem continuous_graphMap (a : Fin n → ℂ) : Continuous (graphMap a) := by
  refine continuous_pi fun j => ?_
  refine Fin.cases
    (motive := fun k => Continuous (fun z : Dom a => graphMap a z k)) ?_ ?_ j
  · exact continuous_subtypeVal
  · intro i
    have hv : Continuous (fun z : Dom a => z.val) := continuous_subtypeVal
    have ha : Continuous (fun _ : Dom a => a i) := continuous_const
    exact Continuous.inv₀ (hv.sub ha) (fun z => sub_ne_zero.mpr (z.property i))

theorem isClosedEmbedding_graphMap (a : Fin n → ℂ) :
    IsClosedEmbedding (graphMap a) := by
  have he : IsEmbedding (graphMap a) :=
    .of_comp (continuous_graphMap a)
      (continuous_apply (0 : Fin (n + 1))) IsEmbedding.subtypeVal
  exact ⟨he, isClosed_range_graphMap a⟩

theorem isProperMap_graphMap (a : Fin n → ℂ) :
    IsProperMap (graphMap a) :=
  (isClosedEmbedding_graphMap a).isProperMap

end TauCeti.FinitePunctures
```

**Verification scope.** The API uses of `continuous_pi`, `continuous_apply`, `Continuous.inv₀`, `IsEmbedding.of_comp`, and `isClosed_eq` are exhibited in the supplied proof of `TauCeti.isClosedEmbedding_complexHyperbolaEmbedding`; the closed-embedding-to-proper step is exhibited in `TauCeti.isProperMap_complexHyperbolaEmbedding`. The standalone code addresses the algebraic and topological statements; the differential and plane-compression results above are mathematical proofs, not claimed Lean formalizations. The supplied reviews array is empty, and there is no Lean 4.33.1 build log, so I make no compilation or reviewer-validation claim.