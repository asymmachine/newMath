import Mathlib.Tactic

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
  · exact continuous_subtype_val
  · intro i
    have hv : Continuous (fun z : Dom a => z.val) := continuous_subtype_val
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

#print axioms TauCeti.FinitePunctures.isProperMap_graphMap
