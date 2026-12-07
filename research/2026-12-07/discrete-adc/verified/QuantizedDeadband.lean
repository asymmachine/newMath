import Mathlib.Tactic

/-!
# Woomou: fixed points of half-up quantized scalar feedback

`d` is the lattice spacing. The rounding convention is floor after adding
one half, including for negative inputs. The map whose fixed points we
classify is `y ↦ quantize d (a * y)`.

`fixed_points_and_count` is the finite enumeration theorem for `0 ≤ a < 1`.
`card_fixedValues_sharp` distinguishes an integral deadband radius from a
nonintegral one. No assertion about convergence of iterates is needed.
-/

namespace Woomou.HalfUp

noncomputable def quantize (d x : ℝ) : ℝ :=
  (⌊x / d + 1 / 2⌋ : ℝ) * d

theorem lattice_inj {d : ℝ} (hd : 0 < d) {j k : ℤ} :
    (j : ℝ) * d = (k : ℝ) * d ↔ j = k := by
  constructor
  · intro h
    have hz : ((j : ℝ) - (k : ℝ)) * d = 0 := by
      rw [sub_mul, h, sub_self]
    have hsub : (j : ℝ) - (k : ℝ) = 0 :=
      (mul_eq_zero.mp hz).resolve_right (ne_of_gt hd)
    exact_mod_cast (sub_eq_zero.mp hsub)
  · rintro rfl
    rfl

/-- The normalized input cell is closed on the left and open on the right. -/
theorem quantize_eq_lattice_iff {d : ℝ} (hd : 0 < d) (x : ℝ) (k : ℤ) :
    quantize d x = (k : ℝ) * d ↔
      (k : ℝ) - 1 / 2 ≤ x / d ∧ x / d < (k : ℝ) + 1 / 2 := by
  unfold quantize
  rw [lattice_inj hd, Int.floor_eq_iff]
  constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith

/-- Exact fixed-point test at a specified lattice index. -/
theorem lattice_fixed_iff {d : ℝ} (hd : 0 < d) (a : ℝ) (k : ℤ) :
    quantize d (a * ((k : ℝ) * d)) = (k : ℝ) * d ↔
      (k : ℝ) - 1 / 2 ≤ a * (k : ℝ) ∧
      a * (k : ℝ) < (k : ℝ) + 1 / 2 := by
  have hquot : a * ((k : ℝ) * d) / d = a * (k : ℝ) := by
    field_simp [ne_of_gt hd] <;> ring
  rw [quantize_eq_lattice_iff hd, hquot]

/-- There are no additional, off-lattice real fixed points. -/
theorem fixed_iff_exists {d : ℝ} (hd : 0 < d) (a y : ℝ) :
    quantize d (a * y) = y ↔
      ∃ k : ℤ, y = (k : ℝ) * d ∧
        (k : ℝ) - 1 / 2 ≤ a * (k : ℝ) ∧
        a * (k : ℝ) < (k : ℝ) + 1 / 2 := by
  constructor
  · intro hy
    let k : ℤ := ⌊a * y / d + 1 / 2⌋
    have hky : y = (k : ℝ) * d := hy.symm
    refine ⟨k, hky, (lattice_fixed_iff hd a k).mp ?_⟩
    exact (congrArg (fun t : ℝ => quantize d (a * t)) hky.symm).trans
      (hy.trans hky)
  · rintro ⟨k, rfl, hc⟩
    exact (lattice_fixed_iff hd a k).mpr hc

/-- Radius measured in lattice spacings, used below only when `a < 1`. -/
noncomputable def radius (a : ℝ) : ℝ :=
  (1 / 2 : ℝ) / (1 - a)

/-- Solving the cell inequalities reverses which end of the interval is open:
the negative endpoint of the index band is excluded, the positive one included. -/
theorem cell_iff_band {a : ℝ} (ha : a < 1) (t : ℝ) :
    (t - 1 / 2 ≤ a * t ∧ a * t < t + 1 / 2) ↔
      -radius a < t ∧ t ≤ radius a := by
  have hp : 0 < 1 - a := sub_pos.mpr ha
  unfold radius
  rw [← neg_div, div_lt_iff₀ hp, le_div_iff₀ hp]
  constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> nlinarith

theorem lattice_fixed_iff_band {d a : ℝ} (hd : 0 < d) (ha : a < 1)
    (k : ℤ) :
    quantize d (a * ((k : ℝ) * d)) = (k : ℝ) * d ↔
      -radius a < (k : ℝ) ∧ (k : ℝ) ≤ radius a :=
  (lattice_fixed_iff hd a k).trans (cell_iff_band ha (k : ℝ))

/-- Deadband bound in the original units, not just in index units. -/
theorem fixed_deadband {d a y : ℝ} (hd : 0 < d) (ha : a < 1)
    (hy : quantize d (a * y) = y) :
    -(radius a * d) < y ∧ y ≤ radius a * d := by
  obtain ⟨k, hky, hc⟩ := (fixed_iff_exists hd a y).mp hy
  obtain ⟨hl, hu⟩ := (cell_iff_band ha (k : ℝ)).mp hc
  rw [hky]
  constructor
  · simpa only [neg_mul] using (mul_lt_mul_of_pos_right hl hd)
  · exact mul_le_mul_of_nonneg_right hu hd.le

/-- The integer interval `(floor (-radius), floor radius]`. -/
noncomputable def fixedIndices (a : ℝ) : Finset ℤ :=
  Finset.Ioc ⌊-(radius a)⌋ ⌊radius a⌋

theorem mem_fixedIndices_iff {a : ℝ} (ha : a < 1) (k : ℤ) :
    k ∈ fixedIndices a ↔
      (k : ℝ) - 1 / 2 ≤ a * (k : ℝ) ∧
      a * (k : ℝ) < (k : ℝ) + 1 / 2 := by
  rw [fixedIndices, Finset.mem_Ioc, Int.floor_lt, Int.le_floor]
  exact (cell_iff_band ha (k : ℝ)).symm

noncomputable def latticeEmbedding {d : ℝ} (hd : 0 < d) : ℤ ↪ ℝ where
  toFun k := (k : ℝ) * d
  inj' := by
    intro j k h
    exact (lattice_inj hd).mp h

/-- `map` along the embedding counts distinct real values, not merely indices. -/
noncomputable def fixedValues {d : ℝ} (hd : 0 < d) (a : ℝ) : Finset ℝ :=
  (fixedIndices a).map (latticeEmbedding hd)

theorem mem_fixedValues_iff {d a : ℝ} (hd : 0 < d) (ha : a < 1)
    (y : ℝ) :
    y ∈ fixedValues hd a ↔ quantize d (a * y) = y := by
  rw [fixedValues, Finset.mem_map, fixed_iff_exists hd a y]
  constructor
  · rintro ⟨k, hk, he⟩
    exact ⟨k, he.symm, (mem_fixedIndices_iff ha k).mp hk⟩
  · rintro ⟨k, he, hc⟩
    exact ⟨k, (mem_fixedIndices_iff ha k).mpr hc, he.symm⟩

theorem card_fixedValues {d : ℝ} (hd : 0 < d) (a : ℝ) :
    (fixedValues hd a).card = (⌊radius a⌋ - ⌊-(radius a)⌋).toNat := by
  simp [fixedValues, fixedIndices, Int.card_Ioc]

theorem fixed_points_and_count {d a : ℝ} (hd : 0 < d)
    (ha : 0 ≤ a ∧ a < 1) :
    ∃ s : Finset ℝ,
      (∀ y : ℝ, y ∈ s ↔ quantize d (a * y) = y) ∧
      s.card = (⌊radius a⌋ - ⌊-(radius a)⌋).toNat :=
  ⟨fixedValues hd a, mem_fixedValues_iff hd ha.2, card_fixedValues hd a⟩

private theorem floor_neg_by_endpoint (x : ℝ) :
    ⌊-x⌋ = if (⌊x⌋ : ℝ) = x then -⌊x⌋ else -⌊x⌋ - 1 := by
  by_cases h : (⌊x⌋ : ℝ) = x
  · rw [if_pos h, Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  · have hl : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) h
    have hu := Int.lt_floor_add_one x
    rw [if_neg h, Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith

/-- Writing `n = floor radius`, the count is `2*n` at an integral radius
and `2*n+1` otherwise. In particular the integral tie does not give `2*n+1`. -/
theorem card_fixedValues_sharp {d a : ℝ} (hd : 0 < d) (ha : a < 1) :
    (fixedValues hd a).card =
      if (⌊radius a⌋ : ℝ) = radius a then
        2 * (⌊radius a⌋).toNat
      else
        2 * (⌊radius a⌋).toNat + 1 := by
  have hr : 0 ≤ radius a :=
    div_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sub_nonneg.mpr ha.le)
  have hn : (0 : ℤ) ≤ ⌊radius a⌋ :=
    Int.le_floor.mpr (by simpa only [Int.cast_zero] using hr)
  rw [card_fixedValues, floor_neg_by_endpoint]
  by_cases h : (⌊radius a⌋ : ℝ) = radius a
  · simp only [if_pos h] <;> omega
  · simp only [if_neg h] <;> omega

/-! ## Exact fraction checks against the real model -/

theorem lattice_fixed_iff_rat {d : ℝ} (hd : 0 < d) (q : ℚ) (k : ℤ) :
    quantize d ((q : ℝ) * ((k : ℝ) * d)) = (k : ℝ) * d ↔
      (k : ℚ) - 1 / 2 ≤ q * (k : ℚ) ∧
      q * (k : ℚ) < (k : ℚ) + 1 / 2 := by
  rw [lattice_fixed_iff hd]
  have hle (s t : ℚ) : (s : ℝ) ≤ (t : ℝ) ↔ s ≤ t := by norm_cast
  have hlt (s t : ℚ) : (s : ℝ) < (t : ℝ) ↔ s < t := by norm_cast
  rw [← hle ((k : ℚ) - 1 / 2) (q * (k : ℚ)),
      ← hlt (q * (k : ℚ)) ((k : ℚ) + 1 / 2)] <;> push_cast <;> rfl

def ratHits (q : ℚ) (ks : List ℤ) : List ℤ :=
  ks.filter fun k =>
    decide ((k : ℚ) - 1 / 2 ≤ q * (k : ℚ) ∧
      q * (k : ℚ) < (k : ℚ) + 1 / 2)

theorem mem_ratHits {d : ℝ} (hd : 0 < d) (q : ℚ) (ks : List ℤ) (k : ℤ) :
    k ∈ ratHits q ks ↔
      k ∈ ks ∧ quantize d ((q : ℝ) * ((k : ℝ) * d)) = (k : ℝ) * d := by
  rw [lattice_fixed_iff_rat hd q k]
  simp [ratHits, List.mem_filter]

/- The third row has radius exactly `2`: `2` survives but `-2` does not.
The fourth has radius `5/2` and both indices survive. -/
set_option maxRecDepth 4096 in
theorem fraction_checks :
    ([0, 1 / 2, 3 / 4, 4 / 5] : List ℚ).map
        (fun q => ratHits q [-3, -2, -1, 0, 1, 2, 3]) =
      [[0], [0, 1], [-1, 0, 1, 2], [-2, -1, 0, 1, 2]] := by
  norm_num [ratHits]

end Woomou.HalfUp

#print axioms Woomou.HalfUp.quantize_eq_lattice_iff
#print axioms Woomou.HalfUp.lattice_fixed_iff
#print axioms Woomou.HalfUp.fixed_iff_exists
#print axioms Woomou.HalfUp.lattice_fixed_iff_band
#print axioms Woomou.HalfUp.fixed_deadband
#print axioms Woomou.HalfUp.mem_fixedValues_iff
#print axioms Woomou.HalfUp.fixed_points_and_count
#print axioms Woomou.HalfUp.card_fixedValues_sharp
#print axioms Woomou.HalfUp.mem_ratHits
#print axioms Woomou.HalfUp.fraction_checks
