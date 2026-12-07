import Mathlib.Tactic

namespace FixedPullback

theorem precomp_injective_of_closedEqualizers
    {X Y Z A : Type*} [TopologicalSpace Y]
    (v : A → Y → Z) (hv : Function.Injective v)
    (hclosed : ∀ a b : A, IsClosed {y : Y | v a y = v b y})
    {f : X → Y} (hf : DenseRange f) :
    Function.Injective (fun a : A => fun x : X => v a (f x)) := by
  intro a b hab
  apply hv
  funext y
  have hsub : Set.range f ⊆ {t : Y | v a t = v b t} := by
    rintro t ⟨x, rfl⟩
    exact congrFun hab x
  exact (closure_minimal hsub (hclosed a b)) (hf y)

theorem continuous_precomp_injective
    {X Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Z]
    {f : X → Y} (hf : DenseRange f) :
    Function.Injective
      (fun g : ContinuousMap Y Z => fun x : X => g (f x)) := by
  exact precomp_injective_of_closedEqualizers
    (fun g : ContinuousMap Y Z => (g : Y → Z))
    (by
      intro g h e
      exact ContinuousMap.ext (fun y => congrFun e y))
    (fun g h => isClosed_eq g.continuous h.continuous) hf

theorem continuous_comp_injective
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space Z]
    (f : ContinuousMap X Y) (hf : DenseRange (f : X → Y)) :
    Function.Injective (fun g : ContinuousMap Y Z => g.comp f) := by
  intro g h e
  apply continuous_precomp_injective (Z := Z) hf
  funext x
  exact congrArg (fun k : ContinuousMap X Z => k x) e

theorem denseRange_of_precomp_injective
    {X Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (hsep : ∀ F : Set Y, IsClosed F → F ≠ Set.univ →
      ∃ g h : ContinuousMap Y Z, g ≠ h ∧ ∀ y ∈ F, g y = h y)
    {f : X → Y}
    (hinj : Function.Injective
      (fun g : ContinuousMap Y Z => fun x : X => g (f x))) :
    DenseRange f := by
  intro y
  change y ∈ closure (Set.range f)
  by_contra hy
  have hproper : closure (Set.range f) ≠ Set.univ := by
    intro e
    apply hy
    simpa only [e] using (Set.mem_univ y)
  obtain ⟨g, h, hne, hagree⟩ :=
    hsep (closure (Set.range f)) isClosed_closure hproper
  apply hne
  apply hinj
  funext x
  exact hagree (f x) (subset_closure ⟨x, rfl⟩)

end FixedPullback

#print axioms FixedPullback.denseRange_of_precomp_injective
