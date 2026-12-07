I cannot execute Lean 4.33.1 here, so I cannot honestly label this a checked build. The module below uses the supplied rational API, proves the real window without an admissibility hypothesis, and lifts rational endpoint certificates using raw-code inequalities—not continuity across quantizer jumps.

```lean
import FiniteCycleWindow
import UniformHalfUp
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Rat.Cast.Order

/-!
# Woomou: real-parameter finite quantized logistic dynamics

This module extends the rational finite-grid model to real parameters.

* Clipping and half-up rounding are defined over `ℝ`.
* Admissible parameters make clipping inactive.
* The indicated 11 ↔ 12 cycle exists exactly on `[7/2, 40/11)`.
* Rational inputs agree exactly with the original rational implementation.
* Rational endpoint certificates certify every real parameter in a cell.

The rational-agreement proof uses floor-cell characterizations.
No continuity assertion about the quantizer is used.

The finite-orbit and exact-two-cycle arguments are reused from
`FiniteCycleWindow`; no continuous period-doubling theorem is duplicated.
-/

namespace WoomouBifADC

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-! ## Real clipped half-up quantizer -/

def clampCodeR (N : ℕ) (z : ℝ) : ℝ :=
  min (N : ℝ) (max 0 z)

theorem clampCodeR_bounds (N : ℕ) (z : ℝ) :
    0 ≤ clampCodeR N z ∧ clampCodeR N z ≤ (N : ℝ) := by
  unfold clampCodeR
  constructor
  · exact le_min (by positivity) (le_max_left _ _)
  · exact min_le_left _ _

/-- Half-up rounding, applied after clipping in `quantizeR`. -/
def halfUpR (z : ℝ) : ℕ :=
  Nat.floor (z + 1 / 2)

theorem halfUpR_clamp_le (N : ℕ) (z : ℝ) :
    halfUpR (clampCodeR N z) ≤ N := by
  obtain ⟨hlo, hhi⟩ := clampCodeR_bounds N z
  have ha : 0 ≤ clampCodeR N z + 1 / 2 := by
    linarith
  have hf :
      (halfUpR (clampCodeR N z) : ℝ) ≤
        clampCodeR N z + 1 / 2 :=
    Nat.floor_le ha
  by_contra hn
  have hbad : N + 1 ≤ halfUpR (clampCodeR N z) := by
    omega
  have hR :
      ((N + 1 : ℕ) : ℝ) ≤
        (halfUpR (clampCodeR N z) : ℝ) := by
    exact_mod_cast hbad
  rw [Nat.cast_add, Nat.cast_one] at hR
  linarith only [hhi, hf, hR]

/--
Ideal clipped half-up quantization in code units.

The range proof works for every real input and also for `N = 0`.
-/
def quantizeR (N : ℕ) (z : ℝ) : Fin (N + 1) :=
  ⟨halfUpR (clampCodeR N z),
    Nat.lt_succ_of_le (halfUpR_clamp_le N z)⟩

/-- Exact half-open cells, after clipping. -/
theorem quantizeR_eq_iff_clamped_cell
    (N : ℕ) (z : ℝ) (j : Fin (N + 1)) :
    quantizeR N z = j ↔
      (j.val : ℝ) - 1 / 2 ≤ clampCodeR N z ∧
      clampCodeR N z < (j.val : ℝ) + 1 / 2 := by
  have hz : 0 ≤ clampCodeR N z + 1 / 2 := by
    have h := (clampCodeR_bounds N z).1
    linarith
  constructor
  · intro h
    have hv :
        Nat.floor (clampCodeR N z + 1 / 2) = j.val :=
      congrArg Fin.val h
    obtain ⟨hl, hu⟩ := (Nat.floor_eq_iff hz).1 hv
    norm_num only [Nat.cast_add, Nat.cast_one] at hl hu
    constructor <;> linarith
  · rintro ⟨hl, hu⟩
    apply Fin.ext
    change Nat.floor (clampCodeR N z + 1 / 2) = j.val
    apply (Nat.floor_eq_iff hz).2
    constructor <;>
      norm_num only [Nat.cast_add, Nat.cast_one] <;>
      linarith

theorem quantizeR_clips_below
    (N : ℕ) (z : ℝ) (hz : z ≤ 0) :
    quantizeR N z = 0 := by
  have hN : (0 : ℝ) ≤ (N : ℝ) := by
    positivity
  have hc : clampCodeR N z = 0 := by
    unfold clampCodeR
    rw [max_eq_left hz, min_eq_right hN]
  apply (quantizeR_eq_iff_clamped_cell N z 0).2
  norm_num [hc]

theorem quantizeR_clips_above
    (N : ℕ) (z : ℝ) (hz : (N : ℝ) ≤ z) :
    quantizeR N z = ⟨N, Nat.lt_succ_self N⟩ := by
  have hN : (0 : ℝ) ≤ (N : ℝ) := by
    positivity
  have hz0 : 0 ≤ z := le_trans hN hz
  have hc : clampCodeR N z = (N : ℝ) := by
    unfold clampCodeR
    rw [max_eq_right hz0, min_eq_left hz]
  apply
    (quantizeR_eq_iff_clamped_cell N z
      (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1))).2
  rw [hc]
  change
    (N : ℝ) - 1 / 2 ≤ (N : ℝ) ∧
      (N : ℝ) < (N : ℝ) + 1 / 2
  constructor <;> linarith

/--
For an interior output code, clipping cannot create membership in its
rounding cell. Consequently its exact cell can be stated on the raw input,
without any global bound on that input.
-/
theorem quantizeR_eq_iff_interior_cell
    (N : ℕ) (z : ℝ) (j : Fin (N + 1))
    (hj0 : 0 < j.val) (hjN : j.val < N) :
    quantizeR N z = j ↔
      (j.val : ℝ) - 1 / 2 ≤ z ∧
      z < (j.val : ℝ) + 1 / 2 := by
  have hlo : (1 : ℝ) ≤ (j.val : ℝ) := by
    exact_mod_cast (show 1 ≤ j.val by omega)
  have hhi : (j.val : ℝ) + 1 ≤ (N : ℝ) := by
    exact_mod_cast (show j.val + 1 ≤ N by omega)
  rw [quantizeR_eq_iff_clamped_cell]
  by_cases hz0 : 0 ≤ z
  · by_cases hzN : z ≤ (N : ℝ)
    · have hc : clampCodeR N z = z := by
        unfold clampCodeR
        rw [max_eq_right hz0, min_eq_right hzN]
      rw [hc]
    · have hNz : (N : ℝ) < z := lt_of_not_ge hzN
      have hc : clampCodeR N z = (N : ℝ) := by
        unfold clampCodeR
        rw [max_eq_right hz0, min_eq_left (le_of_lt hNz)]
      rw [hc]
      constructor
      · rintro ⟨hl, hu⟩
        exfalso
        linarith
      · rintro ⟨hl, hu⟩
        exfalso
        linarith
  · have hzneg : z < 0 := lt_of_not_ge hz0
    have hN : (0 : ℝ) ≤ (N : ℝ) := by
      positivity
    have hc : clampCodeR N z = 0 := by
      unfold clampCodeR
      rw [max_eq_left (le_of_lt hzneg), min_eq_right hN]
    rw [hc]
    constructor
    · rintro ⟨hl, hu⟩
      exfalso
      linarith
    · rintro ⟨hl, hu⟩
      exfalso
      linarith

/-! ## Real logistic update -/

def levelR (N : ℕ) (i : Fin (N + 1)) : ℝ :=
  (i.val : ℝ) / (N : ℝ)

theorem levelR_bounds (N : ℕ) (i : Fin (N + 1)) :
    0 ≤ levelR N i ∧ levelR N i ≤ 1 := by
  by_cases hz : N = 0
  · subst N
    norm_num [levelR]
  · have hn : 0 < N := Nat.pos_of_ne_zero hz
    have hR : 0 < (N : ℝ) := by
      exact_mod_cast hn
    have hi : i.val ≤ N := Nat.le_of_lt_succ i.isLt
    have hiR : (i.val : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hi
    unfold levelR
    constructor
    · exact div_nonneg (by positivity) hR.le
    · apply (div_le_iff₀ hR).2
      simpa only [one_mul] using hiR

def logisticR (r x : ℝ) : ℝ :=
  r * x * (1 - x)

theorem logisticR_bounds (r x : ℝ)
    (hr0 : 0 ≤ r) (hr4 : r ≤ 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ logisticR r x ∧ logisticR r x ≤ 1 := by
  have hc : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  constructor
  · exact mul_nonneg (mul_nonneg hr0 hx0) hc
  · calc
      logisticR r x = r * (x * (1 - x)) := mul_assoc _ _ _
      _ ≤ 4 * (x * (1 - x)) :=
        mul_le_mul_of_nonneg_right hr4 (mul_nonneg hx0 hc)
      _ ≤ 1 := by
        nlinarith only [sq_nonneg (2 * x - 1)]

def rawCodeR (N : ℕ) (r : ℝ) (i : Fin (N + 1)) : ℝ :=
  (N : ℝ) * logisticR r (levelR N i)

def gridStepR
    (N : ℕ) (r : ℝ) (i : Fin (N + 1)) : Fin (N + 1) :=
  quantizeR N (rawCodeR N r i)

theorem rawCodeR_bounds
    (N : ℕ) (r : ℝ) (hr0 : 0 ≤ r) (hr4 : r ≤ 4)
    (i : Fin (N + 1)) :
    0 ≤ rawCodeR N r i ∧ rawCodeR N r i ≤ (N : ℝ) := by
  obtain ⟨hx0, hx1⟩ := levelR_bounds N i
  obtain ⟨hl, hu⟩ :=
    logisticR_bounds r (levelR N i) hr0 hr4 hx0 hx1
  have hn : (0 : ℝ) ≤ (N : ℝ) := by
    positivity
  constructor
  · exact mul_nonneg hn hl
  · simpa only [rawCodeR, mul_one] using
      (mul_le_mul_of_nonneg_left hu hn)

/-- On `0 ≤ r ≤ 4`, the explicit clip is inactive. -/
theorem clampCodeR_rawCodeR
    (N : ℕ) (r : ℝ) (hr0 : 0 ≤ r) (hr4 : r ≤ 4)
    (i : Fin (N + 1)) :
    clampCodeR N (rawCodeR N r i) = rawCodeR N r i := by
  obtain ⟨hl, hu⟩ := rawCodeR_bounds N r hr0 hr4 i
  unfold clampCodeR
  rw [max_eq_right hl, min_eq_right hu]

theorem gridStepR_val
    (N : ℕ) (r : ℝ) (hr0 : 0 ≤ r) (hr4 : r ≤ 4)
    (i : Fin (N + 1)) :
    (gridStepR N r i).val =
      Nat.floor (rawCodeR N r i + 1 / 2) := by
  change
    halfUpR (clampCodeR N (rawCodeR N r i)) =
      halfUpR (rawCodeR N r i)
  exact congrArg halfUpR (clampCodeR_rawCodeR N r hr0 hr4 i)

theorem gridStepR_eq_iff_rounding_cell
    (N : ℕ) (r : ℝ) (hr0 : 0 ≤ r) (hr4 : r ≤ 4)
    (i j : Fin (N + 1)) :
    gridStepR N r i = j ↔
      (j.val : ℝ) - 1 / 2 ≤ rawCodeR N r i ∧
      rawCodeR N r i < (j.val : ℝ) + 1 / 2 := by
  change quantizeR N (rawCodeR N r i) = j ↔ _
  rw [quantizeR_eq_iff_clamped_cell,
    clampCodeR_rawCodeR N r hr0 hr4 i]

theorem gridStepR_eq_iff_interior_cell
    (N : ℕ) (r : ℝ) (i j : Fin (N + 1))
    (hj0 : 0 < j.val) (hjN : j.val < N) :
    gridStepR N r i = j ↔
      (j.val : ℝ) - 1 / 2 ≤ rawCodeR N r i ∧
      rawCodeR N r i < (j.val : ℝ) + 1 / 2 := by
  exact
    quantizeR_eq_iff_interior_cell
      N (rawCodeR N r i) j hj0 hjN

/-- Reuse the original generic finite-orbit theorem. -/
theorem grid_dynamicsR
    (N : ℕ) (r : ℝ) (hr0 : 0 ≤ r) (hr4 : r ≤ 4)
    (x : Fin (N + 1)) :
    (∀ i : Fin (N + 1),
      (gridStepR N r i).val =
        Nat.floor (rawCodeR N r i + 1 / 2)) ∧
    (∃ m p : ℕ,
      0 < p ∧ m + p ≤ N + 1 ∧
        PeriodFrom (gridStepR N r) x m p) := by
  constructor
  · exact gridStepR_val N r hr0 hr4
  · simpa only [Fintype.card_fin] using
      (finite_orbit_bound (gridStepR N r) x)

/-! ## Exact compatibility with the rational implementation -/

theorem clampCodeR_ratCast (N : ℕ) (z : ℚ) :
    clampCodeR N (z : ℝ) = (clampCode N z : ℝ) := by
  by_cases hz0 : 0 ≤ z
  · have hz0R : (0 : ℝ) ≤ (z : ℝ) := by
      exact_mod_cast hz0
    by_cases hzN : z ≤ (N : ℚ)
    · have hzNR : (z : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast hzN
      have hQ : clampCode N z = z := by
        unfold clampCode
        rw [max_eq_right hz0, min_eq_right hzN]
      have hR : clampCodeR N (z : ℝ) = (z : ℝ) := by
        unfold clampCodeR
        rw [max_eq_right hz0R, min_eq_right hzNR]
      rw [hR, hQ]
    · have hNz : (N : ℚ) ≤ z := le_of_lt (lt_of_not_ge hzN)
      have hNzR : (N : ℝ) ≤ (z : ℝ) := by
        exact_mod_cast hNz
      have hQ : clampCode N z = (N : ℚ) := by
        unfold clampCode
        rw [max_eq_right hz0, min_eq_left hNz]
      have hR : clampCodeR N (z : ℝ) = (N : ℝ) := by
        unfold clampCodeR
        rw [max_eq_right hz0R, min_eq_left hNzR]
      rw [hR, hQ] <;> norm_cast
  · have hz : z ≤ 0 := le_of_lt (lt_of_not_ge hz0)
    have hzR : (z : ℝ) ≤ 0 := by
      exact_mod_cast hz
    have hNQ : (0 : ℚ) ≤ (N : ℚ) := by
      positivity
    have hNR : (0 : ℝ) ≤ (N : ℝ) := by
      positivity
    have hQ : clampCode N z = 0 := by
      unfold clampCode
      rw [max_eq_left hz, min_eq_right hNQ]
    have hR : clampCodeR N (z : ℝ) = 0 := by
      unfold clampCodeR
      rw [max_eq_left hzR, min_eq_right hNR]
    rw [hR, hQ] <;> norm_num

/--
Compatibility is proved by transporting the exact floor cells.
It is valid at half-ties and outside the unclipped range.
-/
theorem quantizeR_ratCast (N : ℕ) (z : ℚ) :
    quantizeR N (z : ℝ) = quantize N z := by
  apply
    (quantizeR_eq_iff_clamped_cell N (z : ℝ) (quantize N z)).2
  obtain ⟨hl, hu⟩ :=
    (quantize_eq_iff_clamped_cell N z (quantize N z)).1 rfl
  rw [clampCodeR_ratCast]
  constructor
  · exact_mod_cast hl
  · exact_mod_cast hu

theorem rawCodeR_ratCast
    (N : ℕ) (r : ℚ) (i : Fin (N + 1)) :
    rawCodeR N (r : ℝ) i = (rawCode N r i : ℝ) := by
  unfold rawCodeR logisticR levelR rawCode logistic level
  push_cast <;> rfl

theorem gridStepR_ratCast_apply
    (N : ℕ) (r : ℚ) (i : Fin (N + 1)) :
    gridStepR N (r : ℝ) i = gridStep N r i := by
  change
    quantizeR N (rawCodeR N (r : ℝ) i) =
      quantize N (rawCode N r i)
  rw [rawCodeR_ratCast, quantizeR_ratCast]

/-- Function equality, for every rational parameter, not only `[0,4]`. -/
theorem gridStepR_ratCast (N : ℕ) (r : ℚ) :
    gridStepR N (r : ℝ) = gridStep N r := by
  funext i
  exact gridStepR_ratCast_apply N r i

/-! ## Exact real-parameter 11 ↔ 12 window -/

theorem rawCodeR16_at11 (r : ℝ) :
    rawCodeR 16 r (11 : Fin 17) = 55 * r / 16 := by
  norm_num [rawCodeR, logisticR, levelR] <;> ring

theorem rawCodeR16_at12 (r : ℝ) :
    rawCodeR 16 r (12 : Fin 17) = 3 * r := by
  norm_num [rawCodeR, logisticR, levelR] <;> ring

/--
The indicated reciprocal edges exist exactly on `[7/2,40/11)`.

No admissibility hypothesis is necessary: both target codes are interior,
so their exact raw-input cells already exclude saturated inputs.
-/
theorem edges16_parameter_iffR (r : ℝ) :
    (gridStepR 16 r (11 : Fin 17) = 12 ∧
      gridStepR 16 r (12 : Fin 17) = 11) ↔
      (7 / 2 : ℝ) ≤ r ∧ r < (40 / 11 : ℝ) := by
  rw [
    gridStepR_eq_iff_interior_cell
      16 r (11 : Fin 17) (12 : Fin 17) (by decide) (by decide),
    gridStepR_eq_iff_interior_cell
      16 r (12 : Fin 17) (11 : Fin 17) (by decide) (by decide),
    rawCodeR16_at11,
    rawCodeR16_at12]
  norm_num
  constructor
  · rintro ⟨⟨h11l, h11u⟩, ⟨h12l, h12u⟩⟩
    constructor <;> linarith
  · rintro ⟨hl, hu⟩
    constructor <;> constructor <;> linarith

theorem half_up_ties16R :
    quantizeR 16 (21 / 2 : ℝ) = (11 : Fin 17) ∧
    quantizeR 16 (23 / 2 : ℝ) = (12 : Fin 17) ∧
    quantizeR 16 (25 / 2 : ℝ) = (13 : Fin 17) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    rw [quantizeR_eq_iff_clamped_cell]
    norm_num [clampCodeR, min_def, max_def]

/-- The included lower endpoint has an upward `12 → 11` half-tie. -/
theorem cycle16_lower_endpointR :
    rawCodeR 16 (7 / 2) (12 : Fin 17) = (21 / 2 : ℝ) ∧
    gridStepR 16 (7 / 2) (11 : Fin 17) = 12 ∧
    gridStepR 16 (7 / 2) (12 : Fin 17) = 11 := by
  refine ⟨?_, ?_⟩
  · norm_num [rawCodeR16_at12]
  · exact
      (edges16_parameter_iffR (7 / 2)).2 (by norm_num)

/--
At the excluded upper endpoint, the raw code of 11 is `25/2`,
so it rounds upward to 13 rather than downward to 12.
-/
theorem cycle16_upper_endpointR :
    rawCodeR 16 (40 / 11) (11 : Fin 17) = (25 / 2 : ℝ) ∧
    gridStepR 16 (40 / 11) (11 : Fin 17) = 13 ∧
    gridStepR 16 (40 / 11) (12 : Fin 17) = 11 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [rawCodeR16_at11]
  · apply
      (gridStepR_eq_iff_rounding_cell 16 (40 / 11)
        (by norm_num) (by norm_num)
        (11 : Fin 17) (13 : Fin 17)).2
    norm_num [rawCodeR16_at11]
  · apply
      (gridStepR_eq_iff_rounding_cell 16 (40 / 11)
        (by norm_num) (by norm_num)
        (12 : Fin 17) (11 : Fin 17)).2
    norm_num [rawCodeR16_at12]

/--
The specified 11 ↔ 12 cycle, together with exact positive return period
two for both states, exists exactly on `[7/2,40/11)`.

This concerns the indicated pair of states; it does not assert that code
11 cannot belong to a different two-cycle at another parameter.
-/
theorem exact_two_cycle16_iffR (r : ℝ) :
    ((11 : Fin 17) ≠ 12 ∧
      gridStepR 16 r (11 : Fin 17) = 12 ∧
      gridStepR 16 r (12 : Fin 17) = 11 ∧
      ExactOrbitPeriod (gridStepR 16 r) (11 : Fin 17) 2 ∧
      ExactOrbitPeriod (gridStepR 16 r) (12 : Fin 17) 2 ∧
      PeriodFrom (gridStepR 16 r) (11 : Fin 17) 0 2 ∧
      PeriodFrom (gridStepR 16 r) (12 : Fin 17) 0 2) ↔
      (7 / 2 : ℝ) ≤ r ∧ r < (40 / 11 : ℝ) := by
  constructor
  · rintro ⟨_, h11, h12, _⟩
    exact (edges16_parameter_iffR r).1 ⟨h11, h12⟩
  · intro hr
    obtain ⟨h11, h12⟩ := (edges16_parameter_iffR r).2 hr
    have hne : (11 : Fin 17) ≠ 12 := by
      decide
    obtain ⟨hp11, hper11⟩ :=
      exact_two_cycle_of_edges (gridStepR 16 r)
        (11 : Fin 17) (12 : Fin 17) hne h11 h12
    obtain ⟨hp12, hper12⟩ :=
      exact_two_cycle_of_edges (gridStepR 16 r)
        (12 : Fin 17) (11 : Fin 17)
        (fun h => hne h.symm) h12 h11
    exact ⟨hne, h11, h12, hp11, hp12, hper11, hper12⟩

/-! ## Real finite-edge certificates -/

theorem finite_edge_parameter_certificateR
    (N : ℕ) (S : Set ℝ)
    (edge : Fin (N + 1) → Fin (N + 1))
    (hadmissible : ∀ r ∈ S, 0 ≤ r ∧ r ≤ 4)
    (hcells : ∀ r ∈ S, ∀ i : Fin (N + 1),
      ((edge i).val : ℝ) - 1 / 2 ≤ rawCodeR N r i ∧
      rawCodeR N r i < ((edge i).val : ℝ) + 1 / 2) :
    (∀ r ∈ S, gridStepR N r = edge) ∧
    (∀ r ∈ S, ∀ s ∈ S, gridStepR N r = gridStepR N s) := by
  have heq : ∀ r ∈ S, gridStepR N r = edge := by
    intro r hr
    obtain ⟨hr0, hr4⟩ := hadmissible r hr
    funext i
    exact
      (gridStepR_eq_iff_rounding_cell N r hr0 hr4 i (edge i)).2
        (hcells r hr i)
  refine ⟨heq, ?_⟩
  intro r hr s hs
  exact (heq r hr).trans (heq s hs).symm

/-!
## Lifting rational endpoint rows to every real parameter

Only the raw code is used in the following monotonicity arguments.
No monotonicity or continuity of a quantized orbit is assumed.
-/

theorem rawCodeR_eq_parameter_mul
    (N : ℕ) (r : ℝ) (i : Fin (N + 1)) :
    rawCodeR N r i = r * rawCodeR N 1 i := by
  unfold rawCodeR logisticR
  ring

theorem rawCodeR_parameter_mono
    (N : ℕ) (i : Fin (N + 1))
    {r s : ℝ} (hrs : r ≤ s) :
    rawCodeR N r i ≤ rawCodeR N s i := by
  have hslope : 0 ≤ rawCodeR N 1 i :=
    (rawCodeR_bounds N 1 (by norm_num) (by norm_num) i).1
  rw [rawCodeR_eq_parameter_mul N r i,
    rawCodeR_eq_parameter_mul N s i]
  exact mul_le_mul_of_nonneg_right hrs hslope

theorem rawCodeR_parameter_strict
    (N : ℕ) (i : Fin (N + 1))
    (hslope : 0 < rawCodeR N 1 i)
    {r s : ℝ} (hrs : r < s) :
    rawCodeR N r i < rawCodeR N s i := by
  rw [rawCodeR_eq_parameter_mul N r i,
    rawCodeR_eq_parameter_mul N s i]
  exact mul_lt_mul_of_pos_right hrs hslope

/--
Entirely rational data certifying one real half-open parameter cell.

`lower` is checked at the included endpoint `a`.

`upper` is checked weakly at the excluded endpoint `b`.
To obtain a strict upper bound for every `r < b`, each row supplies either:

* a strictly positive raw-code slope; or
* an already strict upper inequality at `b`.

The second alternative is important for the zero-slope endpoint states.
No nonzero-slope assumption is imposed on the whole grid.
-/
structure RationalEndpointCertificate
    (N : ℕ) (a b : ℚ)
    (edge : Fin (N + 1) → Fin (N + 1)) : Prop where
  left_nonneg : 0 ≤ a
  right_le_four : b ≤ 4
  lower : ∀ i : Fin (N + 1),
    ((edge i).val : ℚ) - 1 / 2 ≤ rawCode N a i
  upper : ∀ i : Fin (N + 1),
    rawCode N b i ≤ ((edge i).val : ℚ) + 1 / 2
  upper_open : ∀ i : Fin (N + 1),
    0 < rawCode N 1 i ∨
      rawCode N b i < ((edge i).val : ℚ) + 1 / 2

/--
A rational endpoint certificate proves the complete transition table for
every real parameter in its half-open cell.
-/
theorem RationalEndpointCertificate.lift
    {N : ℕ} {a b : ℚ}
    {edge : Fin (N + 1) → Fin (N + 1)}
    (C : RationalEndpointCertificate N a b edge)
    {r : ℝ} (hra : (a : ℝ) ≤ r) (hrb : r < (b : ℝ)) :
    gridStepR N r = edge := by
  have haR : (0 : ℝ) ≤ (a : ℝ) := by
    exact_mod_cast C.left_nonneg
  have hbR : (b : ℝ) ≤ (4 : ℝ) := by
    exact_mod_cast C.right_le_four
  have hr0 : 0 ≤ r := le_trans haR hra
  have hr4 : r ≤ 4 := le_trans (le_of_lt hrb) hbR
  funext i
  apply
    (gridStepR_eq_iff_rounding_cell N r hr0 hr4 i (edge i)).2
  have hlR :
      ((edge i).val : ℝ) - 1 / 2 ≤ rawCodeR N (a : ℝ) i := by
    rw [rawCodeR_ratCast]
    exact_mod_cast C.lower i
  have huR :
      rawCodeR N (b : ℝ) i ≤ ((edge i).val : ℝ) + 1 / 2 := by
    rw [rawCodeR_ratCast]
    exact_mod_cast C.upper i
  constructor
  · exact le_trans hlR (rawCodeR_parameter_mono N i hra)
  · rcases C.upper_open i with hpos | hstrict
    · have hraw1 :
          rawCodeR N 1 i = (rawCode N 1 i : ℝ) := by
        convert! rawCodeR_ratCast N (1 : ℚ) i using 1 <;> norm_num
      have hposR : 0 < rawCodeR N 1 i := by
        rw [hraw1]
        exact_mod_cast hpos
      exact lt_of_lt_of_le
        (rawCodeR_parameter_strict N i hposR hrb) huR
    · have hstrictR :
          rawCodeR N (b : ℝ) i <
            ((edge i).val : ℝ) + 1 / 2 := by
        rw [rawCodeR_ratCast]
        exact_mod_cast hstrict
      exact lt_of_le_of_lt
        (rawCodeR_parameter_mono N i (le_of_lt hrb)) hstrictR

theorem RationalEndpointCertificate.real_constancy
    {N : ℕ} {a b : ℚ}
    {edge : Fin (N + 1) → Fin (N + 1)}
    (C : RationalEndpointCertificate N a b edge)
    {r s : ℝ}
    (hra : (a : ℝ) ≤ r) (hrb : r < (b : ℝ))
    (hsa : (a : ℝ) ≤ s) (hsb : s < (b : ℝ)) :
    gridStepR N r = gridStepR N s := by
  exact (C.lift hra hrb).trans (C.lift hsa hsb).symm

/--
An indexed family of rational row certificates lifts to an indexed family
of transition tables over real parameter cells.

For a 91-cell certificate, instantiate `κ := Fin 91` and provide its actual
endpoint arrays, tables, and rational row proofs. This theorem does not
postulate or manufacture those data.

Rational singleton endpoints can instead use `gridStepR_ratCast`.
-/
theorem lift_rational_phase_certificate
    {κ : Type*}
    (N : ℕ) (a b : κ → ℚ)
    (edge : κ → Fin (N + 1) → Fin (N + 1))
    (C : ∀ k : κ,
      RationalEndpointCertificate N (a k) (b k) (edge k)) :
    ∀ (k : κ) (r : ℝ),
      (a k : ℝ) ≤ r →
      r < (b k : ℝ) →
      gridStepR N r = edge k := by
  intro k r hra hrb
  exact (C k).lift hra hrb

end

end WoomouBifADC

#print axioms WoomouBifADC.halfUpR_clamp_le
#print axioms WoomouBifADC.quantizeR
#print axioms WoomouBifADC.quantizeR_eq_iff_clamped_cell
#print axioms WoomouBifADC.quantizeR_clips_below
#print axioms WoomouBifADC.quantizeR_clips_above
#print axioms WoomouBifADC.quantizeR_eq_iff_interior_cell
#print axioms WoomouBifADC.levelR_bounds
#print axioms WoomouBifADC.logisticR_bounds
#print axioms WoomouBifADC.rawCodeR_bounds
#print axioms WoomouBifADC.clampCodeR_rawCodeR
#print axioms WoomouBifADC.gridStepR_val
#print axioms WoomouBifADC.gridStepR_eq_iff_rounding_cell
#print axioms WoomouBifADC.grid_dynamicsR
#print axioms WoomouBifADC.clampCodeR_ratCast
#print axioms WoomouBifADC.quantizeR_ratCast
#print axioms WoomouBifADC.rawCodeR_ratCast
#print axioms WoomouBifADC.gridStepR_ratCast
#print axioms WoomouBifADC.edges16_parameter_iffR
#print axioms WoomouBifADC.half_up_ties16R
#print axioms WoomouBifADC.cycle16_lower_endpointR
#print axioms WoomouBifADC.cycle16_upper_endpointR
#print axioms WoomouBifADC.exact_two_cycle16_iffR
#print axioms WoomouBifADC.finite_edge_parameter_certificateR
#print axioms WoomouBifADC.rawCodeR_parameter_mono
#print axioms WoomouBifADC.rawCodeR_parameter_strict
#print axioms WoomouBifADC.RationalEndpointCertificate.lift
#print axioms WoomouBifADC.RationalEndpointCertificate.real_constancy
#print axioms WoomouBifADC.lift_rational_phase_certificate
```