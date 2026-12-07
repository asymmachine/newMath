import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Basic

namespace E827Edge

abbrev Pt := ℝ × ℝ

def d2 (a b : Pt) : ℝ :=
  (b.1 - a.1)^2 + (b.2 - a.2)^2

def f (a b o : Pt) : ℝ :=
  (b.1 - a.1) * (o.1 - a.1) + (b.2 - a.2) * (o.2 - a.2)

def t (a b o : Pt) : ℝ :=
  (b.1 - a.1) * (o.2 - a.2) - (b.2 - a.2) * (o.1 - a.1)

def Ctr (a b : Pt) (s : ℝ) (o : Pt) : Prop :=
  d2 a o = s ∧ d2 b o = s

private theorem energy (a b o : Pt) :
    f a b o ^ 2 + t a b o ^ 2 = d2 a b * d2 a o := by
  unfold f t d2
  ring

private theorem recover {a b u v : Pt} (hn : d2 a b ≠ 0)
    (hf : f a b u = f a b v) (ht : t a b u = t a b v) : u = v := by
  have hx : d2 a b * (u.1 - v.1) = 0 := by
    simp only [d2, f, t] at *
    linear_combination (b.1 - a.1) * hf - (b.2 - a.2) * ht
  have hy : d2 a b * (u.2 - v.2) = 0 := by
    simp only [d2, f, t] at *
    linear_combination (b.2 - a.2) * hf + (b.1 - a.1) * ht
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hn))
    (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hn))

theorem three_centers {a b u v w : Pt} {s : ℝ} (hn : d2 a b ≠ 0)
    (hu : Ctr a b s u) (hv : Ctr a b s v) (hw : Ctr a b s w) :
    u = v ∨ u = w ∨ v = w := by
  have bis (o : Pt) (ho : Ctr a b s o) : 2 * f a b o = d2 a b := by
    obtain ⟨ha, hb⟩ := ho
    simp only [f, d2] at ha hb ⊢
    linear_combination ha - hb
  have fe {i j : Pt} (hi : Ctr a b s i) (hj : Ctr a b s j) :
      f a b i = f a b j := by
    linarith only [bis i hi, bis j hj]
  have alt {i j : Pt} (hi : Ctr a b s i) (hj : Ctr a b s j) :
      t a b i = t a b j ∨ t a b i = -(t a b j) := by
    have ei := energy a b i
    have ej := energy a b j
    rw [fe hi hj, hi.1] at ei
    rw [hj.1] at ej
    have es : t a b i ^ 2 = t a b j ^ 2 := by linarith only [ei, ej]
    have ez : (t a b i - t a b j) * (t a b i + t a b j) = 0 := by
      nlinarith only [es]
    rcases mul_eq_zero.mp ez with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (by linarith only [h])
  rcases alt hu hv with h | h
  · exact Or.inl (recover hn (fe hu hv) h)
  rcases alt hu hw with k | k
  · exact Or.inr (Or.inl (recover hn (fe hu hw) k))
  · exact Or.inr (Or.inr (recover hn (fe hv hw) (by linarith only [h, k])))

-- This version avoids needing a particular library characterization of card ≤ 2.
private theorem leTwo {α : Type*} (Y : Finset α)
    (h : ∀ a ∈ Y, ∀ b ∈ Y, ∀ c ∈ Y, a = b ∨ a = c ∨ b = c) :
    Y.card ≤ 2 := by
  classical
  by_cases h₂ : ∃ a ∈ Y, ∃ b ∈ Y, a ≠ b
  · obtain ⟨a, ha, b, hb, hab⟩ := h₂
    have sub : Y ⊆ ({a, b} : Finset α) := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases h a ha b hb c hc with he | he | he
      · exact (hab he).elim
      · exact Or.inl he.symm
      · exact Or.inr he.symm
    simpa [hab] using Finset.card_le_card sub
  · by_cases hn : Y.Nonempty
    · obtain ⟨a, ha⟩ := hn
      have sub : Y ⊆ ({a} : Finset α) := by
        intro b hb
        by_cases he : a = b
        · simp [he]
        · exact (h₂ ⟨a, ha, b, hb, he⟩).elim
      have hh := Finset.card_le_card sub
      simp only [Finset.card_singleton] at hh
      omega
    · have sub : Y ⊆ (∅ : Finset α) := by
        intro c hc
        exact (hn ⟨c, hc⟩).elim
      have hh := Finset.card_le_card sub
      simp only [Finset.card_empty] at hh
      omega

-- Pointwise no-four-concyclic condition, with all six inequalities explicit.
def No4 {P : Type*} [MetricSpace P] (X : Finset P) : Prop :=
  ∀ (o : P) (r : ℝ) (a b c d : P),
    a ∈ X → b ∈ X → c ∈ X → d ∈ X →
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    dist a o = r → dist b o = r → dist c o = r → dist d o = r → False

def Hit {P : Type*} [MetricSpace P] (a b p : P) (r : ℝ) (o : P) : Prop :=
  dist a o = r ∧ dist b o = r ∧ dist p o = r

-- Y can be the entire finset of eligible third vertices, or any subfamily.
theorem edge_bound {P : Type*} [MetricSpace P]
    (xy : P → Pt) (inj : Function.Injective xy)
    (chart : ∀ p o, d2 (xy p) (xy o) = dist p o ^ 2)
    (X Y : Finset P) (a b : P) (r : ℝ)
    (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) (h4 : No4 X)
    (hY : ∀ p ∈ Y, p ∈ X ∧ p ≠ a ∧ p ≠ b ∧ ∃ o, Hit a b p r o) :
    Y.card ≤ 2 := by
  have hn : d2 (xy a) (xy b) ≠ 0 := by
    rw [chart]
    exact pow_ne_zero _ (ne_of_gt (dist_pos.mpr hab))
  have ctr {p o : P} (H : Hit a b p r o) :
      Ctr (xy a) (xy b) (r^2) (xy o) := by
    constructor
    · rw [chart, H.1]
    · rw [chart, H.2.1]
  have one {p q u v : P} (hp : p ∈ Y) (hq : q ∈ Y)
      (hu : Hit a b p r u) (hv : Hit a b q r v) (e : xy u = xy v) :
      p = q := by
    have ev : u = v := inj e
    subst v
    obtain ⟨hpX, hpa, hpb, _⟩ := hY p hp
    obtain ⟨hqX, hqa, hqb, _⟩ := hY q hq
    by_contra hpq
    exact h4 u r a b p q ha hb hpX hqX hab hpa.symm hqa.symm
      hpb.symm hqb.symm hpq hu.1 hu.2.1 hu.2.2 hv.2.2
  apply leTwo
  intro p hp q hq z hz
  obtain ⟨u, hu⟩ := (hY p hp).2.2.2
  obtain ⟨v, hv⟩ := (hY q hq).2.2.2
  obtain ⟨w, hw⟩ := (hY z hz).2.2.2
  rcases three_centers hn (ctr hu) (ctr hv) (ctr hw) with e | e | e
  · exact Or.inl (one hp hq hu hv e)
  · exact Or.inr (Or.inl (one hp hz hu hw e))
  · exact Or.inr (Or.inr (one hq hz hv hw e))

end E827Edge

#print axioms E827Edge.three_centers
#print axioms E827Edge.edge_bound
