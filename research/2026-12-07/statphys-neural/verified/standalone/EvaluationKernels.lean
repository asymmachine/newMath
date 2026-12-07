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

#print axioms EvaluationKernels.faithful_iff
#print axioms EvaluationKernels.pull_inj_iff
