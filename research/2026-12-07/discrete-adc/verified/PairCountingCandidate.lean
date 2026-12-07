import Mathlib.Tactic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Powerset

namespace Erdos827.PairCounting

open scoped BigOperators Classical

noncomputable section


variable {A B V K : Type*}

def ct (s : Finset A) (q : A → Prop) [DecidablePred q] : ℕ :=
  (s.filter q).card

lemma ct_sum (s : Finset A) (q : A → Prop) [DecidablePred q] :
    ct s q = ∑ x ∈ s, (if q x then 1 else 0) := by
  simp only [ct, Finset.card_eq_sum_ones, Finset.sum_filter]

lemma flip (s : Finset A) (b : Finset B) (r : A → B → Prop) [∀ x y, Decidable (r x y)] :
    (∑ x ∈ s, ct b (r x)) = ∑ y ∈ b, ct s (fun x => r x y) := by
  simp only [ct_sum]
  exact Finset.sum_comm

lemma inside {s t : Finset A} (h : t ⊆ s) :
    ct s (fun x => x ∈ t) = t.card := by
  unfold ct
  apply congrArg Finset.card
  ext x
  simp only [Finset.mem_filter]
  exact ⟨And.right, fun hx => ⟨h hx, hx⟩⟩

lemma rectangle (s : Finset A) (b : Finset B) (r : A → B → Prop) [∀ x y, Decidable (r x y)]
    (a d : ℕ)
    (hl : ∀ x ∈ s, a ≤ ct b (r x))
    (hr : ∀ y ∈ b, ct s (fun x => r x y) ≤ d) :
    s.card * a ≤ b.card * d := by
  calc
    s.card * a = ∑ _x ∈ s, a := by simp
    _ ≤ ∑ x ∈ s, ct b (r x) := Finset.sum_le_sum hl
    _ = _ := flip s b r
    _ ≤ ∑ _y ∈ b, d := Finset.sum_le_sum hr
    _ = _ := by simp

/-- `L` is the link written as triples still containing their apex. -/
lemma link_bound (X : Finset V) (v : V) (hv : v ∈ X)
    (L : Finset (Finset V))
    (ht : ∀ t ∈ L, t ⊆ X ∧ t.card = 3 ∧ v ∈ t)
    (hd : ∀ w ∈ X.erase v, ct L (fun t => w ∈ t) ≤ 2) :
    L.card ≤ X.card - 1 := by
  have row (t : Finset V) (h : t ∈ L) :
      2 ≤ ct (X.erase v) (fun w => w ∈ t) := by
    obtain ⟨hs, h3, hvt⟩ := ht t h
    have he : (X.erase v).filter (fun w => w ∈ t) = t.erase v := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun h' => ⟨h'.1.1, h'.2⟩,
             fun h' => ⟨⟨h'.1, hs h'.2⟩, h'.2⟩⟩
    change 2 ≤ ((X.erase v).filter (fun w => w ∈ t)).card
    rw [he, Finset.card_erase_of_mem hvt, h3]
  have h := rectangle L (X.erase v) (fun t w => w ∈ t) 2 2 row hd
  rw [Finset.card_erase_of_mem hv] at h
  omega

/-- Unordered monochromatic pairs. -/
def pairs (s : Finset A) (c : A → K) : Finset (Finset A) :=
  (s.powersetCard 2).filter (fun p => ∀ x ∈ p, ∀ y ∈ p, c x = c y)

lemma mem_pairs {s : Finset A} {p : Finset A} {c : A → K} :
    p ∈ pairs s c ↔
      (p ⊆ s ∧ p.card = 2) ∧ (∀ x ∈ p, ∀ y ∈ p, c x = c y) := by
  simp only [pairs, Finset.mem_filter, Finset.mem_powersetCard]

/-- If the color fiber of each item has at most `d+1` items,
    that item has at most `d` partners. Count the pair ends. -/
lemma pair_bound (s : Finset A) (c : A → K) (d : ℕ)
    (h : ∀ t ∈ s, ct s (fun u => c u = c t) ≤ d + 1) :
    2 * (pairs s c).card ≤ s.card * d := by
  have col (t : A) (ht : t ∈ s) :
      ct (pairs s c) (fun p => t ∈ p) ≤ d := by
    let b := s.filter (fun u => c u = c t)
    have htb : t ∈ b := Finset.mem_filter.mpr ⟨ht, rfl⟩
    have sub : (pairs s c).filter (fun p => t ∈ p) ⊆
        (b.erase t).image (fun u => ({t, u} : Finset A)) := by
      intro p hp
      obtain ⟨hp', htp⟩ := Finset.mem_filter.mp hp
      obtain ⟨⟨hs, h2⟩, hc⟩ := mem_pairs.mp hp'
      have h1 : (p.erase t).card = 1 := by
        simp [Finset.card_erase_of_mem htp, h2]
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
      have hm : u ∈ p.erase t := by simp [hu]
      obtain ⟨hne, hup⟩ := Finset.mem_erase.mp hm
      have hid : insert t (p.erase t) = p := Finset.insert_erase htp
      rw [hu] at hid
      exact Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr
        ⟨hne, Finset.mem_filter.mpr ⟨hs hup, hc u hup t htp⟩⟩, hid⟩
    have hb : b.card ≤ d + 1 := h t ht
    calc
      ct (pairs s c) (fun p => t ∈ p) ≤ _ := Finset.card_le_card sub
      _ ≤ (b.erase t).card := Finset.card_image_le
      _ ≤ d := by rw [Finset.card_erase_of_mem htb]; omega
  have row (p : Finset A) (hp : p ∈ pairs s c) :
      2 ≤ ct s (fun t => t ∈ p) := by
    obtain ⟨⟨hs, h2⟩, _⟩ := mem_pairs.mp hp
    rw [inside hs, h2]
  have z := rectangle (pairs s c) s (fun p t => t ∈ p) 2 d row col
  simpa only [Nat.mul_comm 2] using z

/-- Mark a pair by `w` if *both* its items satisfy `r w`.
    Counting at `w` amounts to forming pairs in the restricted family. -/
lemma marks (s : Finset A) (c : A → K) (W : Finset B) (r : B → A → Prop) [∀ x y, Decidable (r x y)] :
    (∑ p ∈ pairs s c, ct W (fun w => ∀ t ∈ p, r w t)) =
      ∑ w ∈ W, (pairs (s.filter (r w)) c).card := by
  rw [flip]
  apply Finset.sum_congr rfl
  intro w _
  unfold ct
  apply congrArg Finset.card
  ext p
  simp only [Finset.mem_filter, mem_pairs]
  constructor
  · rintro ⟨⟨⟨hs, h2⟩, hc⟩, hw⟩
    refine ⟨⟨?_, h2⟩, hc⟩
    intro t ht
    exact Finset.mem_filter.mpr ⟨hs ht, hw t ht⟩
  · rintro ⟨⟨hs, h2⟩, hc⟩
    refine ⟨⟨⟨?_, h2⟩, hc⟩, ?_⟩
    · intro t ht
      exact (Finset.mem_filter.mp (hs ht)).1
    · intro t ht
      exact (Finset.mem_filter.mp (hs ht)).2

/-- Upper shadow of a single support, by deleting the support.
    Only an inequality is needed (also valid when `k < a.card`). -/
lemma upper {a X : Finset V} (ha : a ⊆ X) (k : ℕ) :
    ct (X.powersetCard k) (fun s => a ⊆ s) ≤
      (X.card - a.card).choose (k - a.card) := by
  let D := (X \ a).powersetCard (k - a.card)
  have sub : (X.powersetCard k).filter (fun s => a ⊆ s) ⊆
      D.image (fun t => a ∪ t) := by
    intro s hs
    obtain ⟨hk, has⟩ := Finset.mem_filter.mp hs
    obtain ⟨hsX, hsk⟩ := Finset.mem_powersetCard.mp hk
    apply Finset.mem_image.mpr
    refine ⟨s \ a, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨hx', hn⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨hsX hx', hn⟩
    · rw [Finset.card_sdiff_of_subset has, hsk]
    · ext x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      by_cases h : x ∈ a
      · simp [h, has h]
      · simp [h]
  calc
    ct (X.powersetCard k) (fun s => a ⊆ s) ≤ _ := Finset.card_le_card sub
    _ ≤ D.card := Finset.card_image_le
    _ = _ := by simp [D, Finset.card_sdiff_of_subset ha]

def core (X : Finset V) (p : Finset (Finset V)) : Finset V :=
  X.filter (fun v => ∀ t ∈ p, v ∈ t)

def C (X : Finset V) (c : Finset V → K) (j : ℕ) : ℕ :=
  ct (pairs (X.powersetCard 3) c) (fun p => (core X p).card = j)

def EdgeCap (X : Finset V) (c : Finset V → K) : Prop :=
  ∀ e ∈ X.powersetCard 2, ∀ i : K,
    ct ((X.powersetCard 3).filter (fun t => e ⊆ t)) (fun t => c t = i) ≤ 2

lemma vertex_fiber (X : Finset V) (c : Finset V → K) (cap : EdgeCap X c)
    (v : V) (hv : v ∈ X) (i : K) :
    ct ((X.powersetCard 3).filter (fun t => v ∈ t)) (fun t => c t = i)
      ≤ X.card - 1 := by
  let L := ((X.powersetCard 3).filter (fun t => v ∈ t)).filter
    (fun t => c t = i)
  change L.card ≤ _
  apply link_bound X v hv L
  · intro t ht
    obtain ⟨h, _⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht3, hvt⟩ := Finset.mem_filter.mp h
    obtain ⟨hs, h3⟩ := Finset.mem_powersetCard.mp ht3
    exact ⟨hs, h3, hvt⟩
  · intro w hw
    obtain ⟨hwv, hwX⟩ := Finset.mem_erase.mp hw
    let e : Finset V := {v, w}
    have he : e ∈ X.powersetCard 2 := by
      apply Finset.mem_powersetCard.mpr
      constructor
      · intro z hz
        have hz' : z = v ∨ z = w := by simpa [e] using hz
        rcases hz' with rfl | rfl
        · exact hv
        · exact hwX
      · simp [e, Ne.symm hwv]
    apply le_trans _ (cap e he i)
    apply Finset.card_le_card
    intro t ht
    obtain ⟨hL, hwt⟩ := Finset.mem_filter.mp ht
    obtain ⟨hS, hi⟩ := Finset.mem_filter.mp hL
    obtain ⟨ht3, hvt⟩ := Finset.mem_filter.mp hS
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ht3, ?_⟩, hi⟩
    intro z hz
    have hz' : z = v ∨ z = w := by simpa [e] using hz
    rcases hz' with rfl | rfl
    · exact hvt
    · exact hwt

theorem collision_bounds (X : Finset V) (c : Finset V → K) (cap : EdgeCap X c) :
    C X c 1 + 2 * C X c 2 ≤ 3 * (X.card.choose 3) * (X.card - 2) / 2 ∧
    C X c 2 ≤ X.card.choose 2 * ((X.card - 2) / 2) := by
  let F := X.powersetCard 3
  let P := pairs F c
  let S := fun v : V => F.filter (fun t => v ∈ t)
  let E := X.powersetCard 2
  constructor
  · have hlo : C X c 1 + 2 * C X c 2 ≤ ∑ p ∈ P, (core X p).card := by
      change ct P _ + 2 * ct P _ ≤ _
      rw [ct_sum, ct_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro p _
      split_ifs <;> omega
    have hm : (∑ p ∈ P, (core X p).card) =
        ∑ v ∈ X, (pairs (S v) c).card :=
      marks F c X (fun v t => v ∈ t)
    have hs : (∑ v ∈ X, (S v).card) = 3 * X.card.choose 3 := by
      change (∑ v ∈ X, ct F (fun t => v ∈ t)) = _
      rw [flip]
      calc
        _ = ∑ _t ∈ F, 3 := by
          apply Finset.sum_congr rfl
          intro t ht
          obtain ⟨htX, ht3⟩ := Finset.mem_powersetCard.mp ht
          rw [inside htX, ht3]
        _ = _ := by simp [F, Nat.mul_comm]
    have hd : 2 * (C X c 1 + 2 * C X c 2) ≤
        3 * X.card.choose 3 * (X.card - 2) := by
      calc
        _ ≤ 2 * (∑ p ∈ P, (core X p).card) := Nat.mul_le_mul_left 2 hlo
        _ = _ := congrArg (fun n : ℕ => 2*n) hm
        _ ≤ (∑ v ∈ X, (S v).card) * (X.card - 2) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_le_sum
          intro v hv
          apply pair_bound
          intro t _
          have h := vertex_fiber X c cap v hv (c t)
          change ct (S v) (fun u => c u = c t) ≤ X.card - 1 at h
          omega
        _ = _ := by rw [hs]
    omega
  · let r := fun (e t : Finset V) => e ⊆ t
    have hlo : C X c 2 ≤ ∑ p ∈ P, ct E (fun e => ∀ t ∈ p, r e t) := by
      change ct P _ ≤ _
      rw [ct_sum]
      apply Finset.sum_le_sum
      intro p _
      split_ifs with h
      · apply Finset.card_pos.mpr
        refine ⟨core X p, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
        · exact Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, h⟩
        · intro t ht x hx
          exact (Finset.mem_filter.mp hx).2 t ht
      · exact Nat.zero_le _
    rw [marks F c E r] at hlo
    calc
      C X c 2 ≤ _ := hlo
      _ ≤ ∑ _e ∈ E, ((X.card - 2) / 2) := by
        apply Finset.sum_le_sum
        intro e he
        obtain ⟨heX, he2⟩ := Finset.mem_powersetCard.mp he
        have hsize : (F.filter (r e)).card ≤ X.card - 2 := by
          simpa [ct, F, r, he2] using upper heX 3
        have hp := pair_bound (F.filter (r e)) c 1
          (fun t _ => cap e he (c t))
        simp only [Nat.mul_one] at hp
        omega
      _ = _ := by simp [E]

/-- Union bound for the two upper shadows. The index types need not be
    the same, and `u` and `z` need not be injective. -/
lemma five_cover {I J : Type*} (X : Finset V) (B5 : Finset (Finset V))
    (hB : B5 ⊆ X.powersetCard 5)
    (P : Finset I) (Q : Finset J) (u : I → Finset V) (z : J → Finset V)
    (hu : ∀ i ∈ P, u i ⊆ X ∧ (u i).card = 5)
    (hz : ∀ j ∈ Q, z j ⊆ X ∧ (z j).card = 4)
    (cover : ∀ b ∈ B5, (∃ i ∈ P, u i ⊆ b) ∨ (∃ j ∈ Q, z j ⊆ b)) :
    B5.card ≤ P.card + (X.card - 4) * Q.card := by
  have sh (a : Finset V) (ha : a ⊆ X) :
      ct B5 (fun b => a ⊆ b) ≤ (X.card - a.card).choose (5 - a.card) := by
    apply le_trans _ (upper ha 5)
    apply Finset.card_le_card
    intro b hb
    obtain ⟨hm, hs⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨hB hm, hs⟩
  have row (b : Finset V) (hb : b ∈ B5) :
      1 ≤ ct P (fun i => u i ⊆ b) + ct Q (fun j => z j ⊆ b) := by
    rcases cover b hb with ⟨i, hi, hs⟩ | ⟨j, hj, hs⟩
    · have h : 0 < ct P (fun i => u i ⊆ b) :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hs⟩⟩
      omega
    · have h : 0 < ct Q (fun j => z j ⊆ b) :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hs⟩⟩
      omega
  have h₁ : (∑ i ∈ P, ct B5 (fun b => u i ⊆ b)) ≤ ∑ _i ∈ P, 1 := by
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨hs, hn⟩ := hu i hi
    simpa [hn] using sh (u i) hs
  have h₂ : (∑ j ∈ Q, ct B5 (fun b => z j ⊆ b)) ≤ ∑ _j ∈ Q, (X.card-4) := by
    apply Finset.sum_le_sum
    intro j hj
    obtain ⟨hs, hn⟩ := hz j hj
    simpa [hn] using sh (z j) hs
  have h := Finset.sum_le_sum row
  rw [Finset.sum_add_distrib, flip B5 P, flip B5 Q] at h
  simpa [Nat.mul_comm] using h.trans (Nat.add_le_add h₁ h₂)

theorem at63 {c₁ c₂ bad : ℕ}
    (hw : c₁ + 2*c₂ ≤ 3 * ((63 : ℕ).choose 3) * (63-2) / 2)
    (he : c₂ ≤ (63 : ℕ).choose 2 * ((63-2)/2))
    (hb : bad ≤ c₁ + (63-4)*c₂) :
    bad ≤ 6973186 ∧ 6973186 < (63 : ℕ).choose 5 := by
  have a : 3 * ((63 : ℕ).choose 3) * (63-2) / 2 = 3633556 := by decide
  have b : (63 : ℕ).choose 2 * ((63-2)/2) = 58590 := by decide
  have d : (63 : ℕ).choose 5 = 7028847 := by decide
  rw [a] at hw
  rw [b] at he
  rw [d]
  omega


def support (p : Finset (Finset V)) : Finset V := p.biUnion id

lemma pair_support_stats (X : Finset V) (c : Finset V → K)
    (p : Finset (Finset V)) (hp : p ∈ pairs (X.powersetCard 3) c) :
    support p ⊆ X ∧ (support p).card + (core X p).card = 6 ∧ (core X p).card ≤ 2 := by
  obtain ⟨⟨hs,hp2⟩,hcolor⟩ := mem_pairs.mp hp
  obtain ⟨t,u,hne,rfl⟩ := Finset.card_eq_two.mp hp2
  have ht := Finset.mem_powersetCard.mp (hs (by simp : t ∈ ({t,u} : Finset (Finset V))))
  have hu := Finset.mem_powersetCard.mp (hs (by simp : u ∈ ({t,u} : Finset (Finset V))))
  have hsupport : support ({t,u} : Finset (Finset V)) = t ∪ u := by simp [support]
  have hcore : core X ({t,u} : Finset (Finset V)) = t ∩ u := by
    ext v
    constructor
    · intro hv
      obtain ⟨hvX,ha⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_inter.mpr ⟨ha t (by simp),ha u (by simp)⟩
    · intro hv
      obtain ⟨hvt,hvu⟩ := Finset.mem_inter.mp hv
      apply Finset.mem_filter.mpr
      refine ⟨ht.1 hvt,?_⟩
      intro r hr
      have hr' : r = t ∨ r = u := by simpa using hr
      rcases hr' with rfl | rfl
      · exact hvt
      · exact hvu
  rw [hsupport,hcore]
  refine ⟨Finset.union_subset ht.1 hu.1,?_,?_⟩
  · simpa [ht.2,hu.2] using Finset.card_union_add_card_inter t u
  · have hle : (t ∩ u).card ≤ 3 := by
      simpa [ht.2] using Finset.card_le_card (Finset.inter_subset_left (s₁:=t) (s₂:=u))
    have hneq : (t ∩ u).card ≠ 3 := by
      intro hc
      have het : t ∩ u = t := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left) (by omega)
      have heu : t ∩ u = u := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right) (by omega)
      exact hne (het.symm.trans heu)
    omega

def badFive (X : Finset V) (c : Finset V → K) : Finset (Finset V) :=
  (X.powersetCard 5).filter (fun b => ∃ p ∈ pairs (X.powersetCard 3) c, support p ⊆ b)

lemma bad_five_card_bound (X : Finset V) (c : Finset V → K) :
    (badFive X c).card ≤ C X c 1 + (X.card-4)*C X c 2 := by
  let P := (pairs (X.powersetCard 3) c).filter (fun p => (core X p).card=1)
  let Q := (pairs (X.powersetCard 3) c).filter (fun p => (core X p).card=2)
  change (badFive X c).card ≤ P.card+(X.card-4)*Q.card
  apply five_cover X (badFive X c) (Finset.filter_subset _ _) P Q support support
  · intro p hp
    obtain ⟨hp,hc⟩ := Finset.mem_filter.mp hp
    obtain ⟨hs,heq,hle⟩ := pair_support_stats X c p hp
    exact ⟨hs,by omega⟩
  · intro p hp
    obtain ⟨hp,hc⟩ := Finset.mem_filter.mp hp
    obtain ⟨hs,heq,hle⟩ := pair_support_stats X c p hp
    exact ⟨hs,by omega⟩
  · intro b hb
    obtain ⟨hb5,p,hp,hsb⟩ := Finset.mem_filter.mp hb
    have hbcard : b.card=5 := (Finset.mem_powersetCard.mp hb5).2
    obtain ⟨hs,heq,hle⟩ := pair_support_stats X c p hp
    have hle5 : (support p).card ≤ 5 := by simpa [hbcard] using Finset.card_le_card hsb
    have hcases : (core X p).card=1 ∨ (core X p).card=2 := by omega
    rcases hcases with hc | hc
    · exact Or.inl ⟨p,Finset.mem_filter.mpr ⟨hp,hc⟩,hsb⟩
    · exact Or.inr ⟨p,Finset.mem_filter.mpr ⟨hp,hc⟩,hsb⟩

theorem bad_five_strict_at63 (X : Finset V) (c : Finset V → K)
    (hx : X.card=63) (cap : EdgeCap X c) :
    (badFive X c).card < (X.powersetCard 5).card := by
  obtain ⟨hw,he⟩ := collision_bounds X c cap
  have hb := bad_five_card_bound X c
  rw [hx] at hw he hb
  obtain ⟨hsmall,hstrict⟩ := at63 hw he hb
  simpa [hx] using lt_of_le_of_lt hsmall hstrict


theorem exists_rainbow_five_at63 (X : Finset V) (c : Finset V → K)
    (hx : X.card=63) (cap : EdgeCap X c) :
    ∃ b ⊆ X, b.card=5 ∧ ∀ t ∈ b.powersetCard 3, ∀ u ∈ b.powersetCard 3,
      c t = c u → t = u := by
  have hstrict := bad_five_strict_at63 X c hx cap
  have hex : ∃ b ∈ X.powersetCard 5, b ∉ badFive X c := by
    by_contra! h
    have hsub : X.powersetCard 5 ⊆ badFive X c := by
      intro b hb
      exact h b hb
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨b,hb,hgood⟩ := hex
  obtain ⟨hbX,hb5⟩ := Finset.mem_powersetCard.mp hb
  refine ⟨b,hbX,hb5,?_⟩
  intro t ht u hu hcol
  by_contra hne
  have ht3 := Finset.mem_powersetCard.mp ht
  have hu3 := Finset.mem_powersetCard.mp hu
  have htX : t ∈ X.powersetCard 3 := Finset.mem_powersetCard.mpr ⟨ht3.1.trans hbX,ht3.2⟩
  have huX : u ∈ X.powersetCard 3 := Finset.mem_powersetCard.mpr ⟨hu3.1.trans hbX,hu3.2⟩
  have hp : ({t,u} : Finset (Finset V)) ∈ pairs (X.powersetCard 3) c := by
    apply mem_pairs.mpr
    constructor
    · constructor
      · intro r hr
        have hru : r=t ∨ r=u := by simpa using hr
        rcases hru with rfl|rfl
        · exact htX
        · exact huX
      · simp [hne]
    · intro r hr s hs
      have hru : r=t ∨ r=u := by simpa using hr
      have hsu : s=t ∨ s=u := by simpa using hs
      rcases hru with rfl|rfl <;> rcases hsu with rfl|rfl
      · rfl
      · exact hcol
      · exact hcol.symm
      · rfl
  apply hgood
  apply Finset.mem_filter.mpr
  refine ⟨hb,⟨{t,u},hp,?_⟩⟩
  simpa [support] using Finset.union_subset ht3.1 hu3.1

end
end Erdos827.PairCounting

#print axioms Erdos827.PairCounting.collision_bounds
#print axioms Erdos827.PairCounting.five_cover
#print axioms Erdos827.PairCounting.at63

#print axioms Erdos827.PairCounting.bad_five_strict_at63

#print axioms Erdos827.PairCounting.exists_rainbow_five_at63
