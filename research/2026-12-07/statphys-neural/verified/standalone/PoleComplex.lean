import Mathlib.Tactic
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
      continuous_subtype_val.norm
    obtain ⟨m, _, hm⟩ := hK.exists_isMaxOn hn hnorm.continuousOn
    let D : ℝ := ‖(m : ℂ)‖
    have hD : ∀ z ∈ K, ‖(z : ℂ)‖ ≤ D := fun _ hz => hm hz
    have hext (a : s) : ∃ l u : ℝ, 0 < l ∧
        (∀ z ∈ K, l ≤ ‖(z : ℂ) - (a : ℂ)‖) ∧
        (∀ z ∈ K, ‖(z : ℂ) - (a : ℂ)‖ ≤ u) := by
      have hcont : Continuous (fun z : U s => ‖(z : ℂ) - (a : ℂ)‖) :=
        (continuous_subtype_val.sub continuous_const).norm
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

#print axioms PoleComplex.compact_of_tests
