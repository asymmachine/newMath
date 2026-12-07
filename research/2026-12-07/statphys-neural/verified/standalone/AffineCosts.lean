import Mathlib.Tactic

namespace PR55036Affine

noncomputable section

structure Costs (ι : Type*) where
  err : ι → ℝ
  pen : ι → ℝ
  err_nn : ∀ i, 0 ≤ err i
  pen_nn : ∀ i, 0 ≤ pen i

namespace Costs

variable {ι : Type*} (c : Costs ι)

def K (t : ℝ) : ℝ :=
  ⨅ i : ι, c.err i + t * c.pen i

theorem range_nonempty [Nonempty ι] (t : ℝ) :
    (Set.range (fun i : ι => c.err i + t * c.pen i)).Nonempty := by
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  exact ⟨_, ⟨i, rfl⟩⟩

theorem cost_nonneg {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    0 ≤ c.err i + t * c.pen i :=
  add_nonneg (c.err_nn i) (mul_nonneg ht (c.pen_nn i))

theorem range_bddBelow {t : ℝ} (ht : 0 ≤ t) :
    BddBelow (Set.range (fun i : ι => c.err i + t * c.pen i)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact c.cost_nonneg ht i

-- No typeclass for nonemptiness is needed in this direction:
-- the argument i itself witnesses membership.
theorem K_le_cost {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    c.K t ≤ c.err i + t * c.pen i := by
  change sInf (Set.range (fun j : ι => c.err j + t * c.pen j)) ≤ _
  exact csInf_le (c.range_bddBelow ht) ⟨i, rfl⟩

-- Here h is the boundedness certificate, at any real parameter t.
theorem le_K [Nonempty ι] {t r : ℝ}
    (h : ∀ i, r ≤ c.err i + t * c.pen i) : r ≤ c.K t := by
  unfold K
  exact le_ciInf h

theorem K_nonneg [Nonempty ι] {t : ℝ} (ht : 0 ≤ t) : 0 ≤ c.K t :=
  c.le_K (c.cost_nonneg ht)

theorem monoOn [Nonempty ι] : MonotoneOn c.K (Set.Ici (0 : ℝ)) := by
  intro s hs t ht hst
  apply c.le_K
  intro i
  exact (c.K_le_cost hs i).trans
    (by linarith [mul_le_mul_of_nonneg_right hst (c.pen_nn i)])

theorem chord [Nonempty ι] {s t a b : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    a * c.K s + b * c.K t ≤ c.K (a * s + b * t) := by
  apply c.le_K
  intro i
  calc
    a * c.K s + b * c.K t ≤
        a * (c.err i + s * c.pen i) + b * (c.err i + t * c.pen i) :=
      add_le_add
        (mul_le_mul_of_nonneg_left (c.K_le_cost hs i) ha)
        (mul_le_mul_of_nonneg_left (c.K_le_cost ht i) hb)
    _ = (a + b) * c.err i + (a * s + b * t) * c.pen i := by ring
    _ = c.err i + (a * s + b * t) * c.pen i := by rw [hab, one_mul]

theorem concaveOn [Nonempty ι] :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) c.K := by
  constructor
  · apply convex_Ici
  · intro s hs t ht a b ha hb hab
    simpa only [smul_eq_mul] using c.chord hs ht ha hb hab

theorem ratioAnti [Nonempty ι] :
    AntitoneOn (fun t : ℝ => c.K t / t) (Set.Ioi (0 : ℝ)) := by
  intro s hs t ht hst
  change 0 < s at hs
  change 0 < t at ht
  apply (le_div_iff₀ hs).2
  apply c.le_K
  intro i
  have hcross : c.K t * s ≤ (c.err i + s * c.pen i) * t := by
    calc
      c.K t * s ≤ (c.err i + t * c.pen i) * s :=
        mul_le_mul_of_nonneg_right (c.K_le_cost ht.le i) hs.le
      _ ≤ (c.err i + s * c.pen i) * t := by
        nlinarith only [mul_nonneg (c.err_nn i) (sub_nonneg.mpr hst)]
  calc
    c.K t / t * s = c.K t * s / t := by ring
    _ ≤ c.err i + s * c.pen i := (div_le_iff₀ ht).2 hcross

theorem twoScale [Nonempty ι] {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    c.K t ≤ max 1 (t / s) * c.K s := by
  rcases le_total t s with h | h
  · have hr : t / s ≤ 1 := (div_le_iff₀ hs).2 (by simpa using h)
    rw [max_eq_left hr, one_mul]
    exact c.monoOn ht hs.le h
  · have ht' : 0 < t := lt_of_lt_of_le hs h
    have hr : 1 ≤ t / s := (le_div_iff₀ hs).2 (by simpa using h)
    rw [max_eq_right hr]
    have hd : c.K t / t ≤ c.K s / s := c.ratioAnti hs ht' h
    calc
      c.K t ≤ (c.K s * t) / s :=
        (le_div_iff₀ hs).2 ((div_le_div_iff₀ ht' hs).1 hd)
      _ = (t / s) * c.K s := by ring

theorem sandwich [Nonempty ι] {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    min 1 (t / s) * c.K s ≤ c.K t ∧
      c.K t ≤ max 1 (t / s) * c.K s := by
  refine ⟨?_, c.twoScale hs ht.le⟩
  rcases le_total t s with h | h
  · have hr : t / s ≤ 1 := (div_le_iff₀ hs).2 (by simpa using h)
    rw [min_eq_right hr]
    have hd : c.K s / s ≤ c.K t / t := c.ratioAnti ht hs h
    calc
      (t / s) * c.K s = (c.K s / s) * t := by ring
      _ ≤ c.K t := (le_div_iff₀ ht).1 hd
  · have hr : 1 ≤ t / s := (le_div_iff₀ hs).2 (by simpa using h)
    rw [min_eq_left hr, one_mul]
    exact c.monoOn hs.le ht.le h

-- Transport any upper estimate from its observation scale s to t.
theorem transport [Nonempty ι] {s t U : ℝ}
    (hs : 0 < s) (ht : 0 ≤ t) (hU : c.K s ≤ U) :
    c.K t ≤ max 1 (t / s) * U :=
  (c.twoScale hs ht).trans
    (mul_le_mul_of_nonneg_left hU
      ((zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_left _ _)))

-- If there is a budget at every positive radius, optimize the observation
-- radius. The common lower bound for this second infimum is K(t).
theorem transport_iInf [Nonempty ι] {U : ℝ → ℝ}
    (hU : ∀ s, 0 < s → c.K s ≤ U s) {t : ℝ} (ht : 0 ≤ t) :
    c.K t ≤ ⨅ s : Set.Ioi (0 : ℝ), max 1 (t / (s : ℝ)) * U s := by
  letI : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨(1 : ℝ), by norm_num⟩⟩
  apply le_ciInf
  intro s
  exact c.transport s.property ht (hU s s.property)

def single (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Costs Unit where
  err := fun _ => a
  pen := fun _ => b
  err_nn := fun _ => ha
  pen_nn := fun _ => hb

theorem single_K {a b t : ℝ} {ha : 0 ≤ a} {hb : 0 ≤ b} (ht : 0 ≤ t) :
    (single a b ha hb).K t = a + t * b := by
  apply le_antisymm
  · exact (single a b ha hb).K_le_cost ht ()
  · exact (single a b ha hb).le_K (fun _ => le_rfl)

-- Even if the proposed universal bound only has to work on Unit,
-- its factor cannot be improved.
theorem factor_iff {s t C : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    (∀ d : Costs Unit, d.K t ≤ C * d.K s) ↔ max 1 (t / s) ≤ C := by
  constructor
  · intro h
    have h₁ := h (single 1 0 (by norm_num) (by norm_num))
    have h₂ := h (single 0 1 (by norm_num) (by norm_num))
    simp only [single_K ht, single_K hs.le, mul_zero, add_zero,
      mul_one, zero_add] at h₁ h₂
    exact max_le h₁ ((div_le_iff₀ hs).2 h₂)
  · intro h d
    exact (d.twoScale hs ht).trans
      (mul_le_mul_of_nonneg_right h (d.K_nonneg hs.le))

end Costs
end
end PR55036Affine

#print axioms PR55036Affine.Costs.chord
#print axioms PR55036Affine.Costs.twoScale
