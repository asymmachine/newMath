import FiniteQuantizedLogistic

namespace WoomouBifADC

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-!
### Woomou: exact half-open cells, finite edge certificates, and the 11–12 cycle

All statements concern the rational finite-grid model defined above.
-/

/-- The exact half-open cell of a code, applied after clipping. -/
theorem quantize_eq_iff_clamped_cell
    (N : ℕ) (z : ℚ) (j : Fin (N + 1)) :
    quantize N z = j ↔
      (j.val : ℚ) - 1 / 2 ≤ clampCode N z ∧
      clampCode N z < (j.val : ℚ) + 1 / 2 := by
  have hz : 0 ≤ clampCode N z + 1 / 2 := by
    have h := (clampCode_bounds N z).1
    linarith
  constructor
  · intro h
    have hv : Nat.floor (clampCode N z + 1 / 2) = j.val :=
      congrArg Fin.val h
    obtain ⟨hl, hu⟩ := (Nat.floor_eq_iff hz).1 hv
    norm_num only [Nat.cast_add, Nat.cast_one] at hl hu
    constructor <;> linarith
  · rintro ⟨hl, hu⟩
    apply Fin.ext
    change Nat.floor (clampCode N z + 1 / 2) = j.val
    apply (Nat.floor_eq_iff hz).2
    constructor <;>
      norm_num only [Nat.cast_add, Nat.cast_one] <;>
      linarith

/-- Inputs below zero saturate at code zero, including when `N = 0`. -/
theorem quantize_clips_below (N : ℕ) (z : ℚ) (hz : z ≤ 0) :
    quantize N z = 0 := by
  have hN : (0 : ℚ) ≤ (N : ℚ) := by positivity
  have hc : clampCode N z = 0 := by
    unfold clampCode
    rw [max_eq_left hz, min_eq_right hN]
  apply (quantize_eq_iff_clamped_cell N z 0).2
  norm_num [hc]

/-- Inputs above the last code saturate at that code. -/
theorem quantize_clips_above (N : ℕ) (z : ℚ) (hz : (N : ℚ) ≤ z) :
    quantize N z = ⟨N, Nat.lt_succ_self N⟩ := by
  have hN : (0 : ℚ) ≤ (N : ℚ) := by positivity
  have hz0 : 0 ≤ z := le_trans hN hz
  have hc : clampCode N z = (N : ℚ) := by
    unfold clampCode
    rw [max_eq_right hz0, min_eq_left hz]
  apply
    (quantize_eq_iff_clamped_cell N z
      (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1))).2
  rw [hc]
  change
    (N : ℚ) - 1 / 2 ≤ (N : ℚ) ∧
      (N : ℚ) < (N : ℚ) + 1 / 2
  constructor <;> linarith

/-- On admissible logistic parameters, the raw-code cells need no clipping. -/
theorem gridStep_eq_iff_rounding_cell
    (N : ℕ) (r : ℚ) (hr0 : 0 ≤ r) (hr4 : r ≤ 4)
    (i j : Fin (N + 1)) :
    gridStep N r i = j ↔
      (j.val : ℚ) - 1 / 2 ≤ rawCode N r i ∧
      rawCode N r i < (j.val : ℚ) + 1 / 2 := by
  obtain ⟨hl, hu⟩ := rawCode_bounds N r hr0 hr4 i
  have hc : clampCode N (rawCode N r i) = rawCode N r i := by
    unfold clampCode
    rw [max_eq_right hl, min_eq_right hu]
  change quantize N (rawCode N r i) = j ↔ _
  rw [quantize_eq_iff_clamped_cell N (rawCode N r i) j, hc]

/--
Woomou's finite edge parameter certificate: a fixed table of target codes
certifies the entire quantized map on any parameter set whose raw codes stay
in the specified half-open cells. The second conclusion states constancy
directly.
-/
theorem finite_edge_parameter_certificate
    (N : ℕ) (S : Set ℚ)
    (edge : Fin (N + 1) → Fin (N + 1))
    (hadmissible : ∀ r ∈ S, 0 ≤ r ∧ r ≤ 4)
    (hcells : ∀ r ∈ S, ∀ i : Fin (N + 1),
      ((edge i).val : ℚ) - 1 / 2 ≤ rawCode N r i ∧
      rawCode N r i < ((edge i).val : ℚ) + 1 / 2) :
    (∀ r ∈ S, gridStep N r = edge) ∧
    (∀ r ∈ S, ∀ s ∈ S, gridStep N r = gridStep N s) := by
  have heq : ∀ r ∈ S, gridStep N r = edge := by
    intro r hr
    obtain ⟨hr0, hr4⟩ := hadmissible r hr
    funext i
    exact
      (gridStep_eq_iff_rounding_cell N r hr0 hr4 i (edge i)).2
        (hcells r hr i)
  refine ⟨heq, ?_⟩
  intro r hr s hs
  exact (heq r hr).trans (heq s hs).symm

/-! ### Exact symbolic raw codes and the parameter interval -/

theorem rawCode16_at11 (r : ℚ) :
    rawCode 16 r (11 : Fin 17) = 55 * r / 16 := by
  norm_num [rawCode, logistic, level] <;> ring

theorem rawCode16_at12 (r : ℚ) :
    rawCode 16 r (12 : Fin 17) = 3 * r := by
  norm_num [rawCode, logistic, level] <;> ring

/--
The two directed edges exist exactly on `[7/2, 40/11)`.
In particular, the upper endpoint is excluded, not rounded downward.
-/
theorem edges16_parameter_iff
    (r : ℚ) (hr0 : 0 ≤ r) (hr4 : r ≤ 4) :
    (gridStep 16 r (11 : Fin 17) = 12 ∧
      gridStep 16 r (12 : Fin 17) = 11) ↔
      (7 / 2 : ℚ) ≤ r ∧ r < (40 / 11 : ℚ) := by
  rw [
    gridStep_eq_iff_rounding_cell 16 r hr0 hr4
      (11 : Fin 17) (12 : Fin 17),
    gridStep_eq_iff_rounding_cell 16 r hr0 hr4
      (12 : Fin 17) (11 : Fin 17),
    rawCode16_at11,
    rawCode16_at12]
  norm_num
  constructor
  · rintro ⟨⟨h11l, h11u⟩, ⟨h12l, h12u⟩⟩
    constructor <;> linarith
  · rintro ⟨hl, hu⟩
    constructor <;> constructor <;> linarith

/-! ### Explicit endpoint ties -/

theorem half_up_ties16 :
    quantize 16 (21 / 2 : ℚ) = (11 : Fin 17) ∧
    quantize 16 (23 / 2 : ℚ) = (12 : Fin 17) ∧
    quantize 16 (25 / 2 : ℚ) = (13 : Fin 17) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    rw [quantize_eq_iff_clamped_cell]
    norm_num [clampCode, min_def, max_def]

/-- The lower endpoint is included: the `12 → 11` edge is an upward tie. -/
theorem cycle16_lower_endpoint :
    rawCode 16 (7 / 2) (12 : Fin 17) = (21 / 2 : ℚ) ∧
    gridStep 16 (7 / 2) (11 : Fin 17) = 12 ∧
    gridStep 16 (7 / 2) (12 : Fin 17) = 11 := by
  refine ⟨?_, ?_⟩
  · norm_num [rawCode16_at12]
  · exact
      (edges16_parameter_iff (7 / 2) (by norm_num) (by norm_num)).2
        (by norm_num)

/--
At the excluded upper endpoint, code 11 has raw code `25/2` and
rounds upward to 13. The other edge still targets 11.
-/
theorem cycle16_upper_endpoint :
    rawCode 16 (40 / 11) (11 : Fin 17) = (25 / 2 : ℚ) ∧
    gridStep 16 (40 / 11) (11 : Fin 17) = 13 ∧
    gridStep 16 (40 / 11) (12 : Fin 17) = 11 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [rawCode16_at11]
  · apply
      (gridStep_eq_iff_rounding_cell 16 (40 / 11)
        (by norm_num) (by norm_num)
        (11 : Fin 17) (13 : Fin 17)).2
    norm_num [rawCode16_at11]
  · apply
      (gridStep_eq_iff_rounding_cell 16 (40 / 11)
        (by norm_num) (by norm_num)
        (12 : Fin 17) (11 : Fin 17)).2
    norm_num [rawCode16_at12]

/-! ### Exact positive return periods -/

/-- A positive return time which is minimal among all positive return times. -/
def ExactOrbitPeriod {α : Type*} (f : α → α) (x : α) (p : ℕ) : Prop :=
  0 < p ∧
    orbit f x p = x ∧
    ∀ q : ℕ, 0 < q → orbit f x q = x → p ≤ q

/--
Two distinct states with reciprocal edges have exact return period two,
and their orbit is periodic from time zero.
-/
theorem exact_two_cycle_of_edges
    {α : Type*} (f : α → α) (a b : α)
    (hab : a ≠ b) (ha : f a = b) (hb : f b = a) :
    ExactOrbitPeriod f a 2 ∧ PeriodFrom f a 0 2 := by
  have hret : orbit f a 2 = a := by
    change f (f a) = a
    rw [ha, hb]
  constructor
  · refine ⟨by decide, hret, ?_⟩
    intro q hq hreturn
    by_contra hsmall
    have hq1 : q = 1 := by omega
    subst q
    have hba : b = a := by
      simpa only [orbit, ha] using hreturn
    exact hab hba.symm
  · apply periodFrom_of_return f a 0 2
    exact hret

/--
Woomou's exact finite-model bifurcation certificate.

Under `0 ≤ r ≤ 4`, codes 11 and 12 form the indicated distinct two-cycle
exactly on `[7/2, 40/11)`. Both states have minimal positive return time
two, and both orbits are periodic from time zero.
-/
theorem exact_two_cycle16_iff
    (r : ℚ) (hr0 : 0 ≤ r) (hr4 : r ≤ 4) :
    ((11 : Fin 17) ≠ 12 ∧
      gridStep 16 r (11 : Fin 17) = 12 ∧
      gridStep 16 r (12 : Fin 17) = 11 ∧
      ExactOrbitPeriod (gridStep 16 r) (11 : Fin 17) 2 ∧
      ExactOrbitPeriod (gridStep 16 r) (12 : Fin 17) 2 ∧
      PeriodFrom (gridStep 16 r) (11 : Fin 17) 0 2 ∧
      PeriodFrom (gridStep 16 r) (12 : Fin 17) 0 2) ↔
      (7 / 2 : ℚ) ≤ r ∧ r < (40 / 11 : ℚ) := by
  constructor
  · rintro ⟨_, h11, h12, _⟩
    exact (edges16_parameter_iff r hr0 hr4).1 ⟨h11, h12⟩
  · intro hr
    obtain ⟨h11, h12⟩ := (edges16_parameter_iff r hr0 hr4).2 hr
    have hne : (11 : Fin 17) ≠ 12 := by decide
    obtain ⟨hp11, hper11⟩ :=
      exact_two_cycle_of_edges (gridStep 16 r)
        (11 : Fin 17) (12 : Fin 17) hne h11 h12
    obtain ⟨hp12, hper12⟩ :=
      exact_two_cycle_of_edges (gridStep 16 r)
        (12 : Fin 17) (11 : Fin 17)
        (fun h => hne h.symm) h12 h11
    exact ⟨hne, h11, h12, hp11, hp12, hper11, hper12⟩

end

end WoomouBifADC

#print axioms WoomouBifADC.quantize_eq_iff_clamped_cell
#print axioms WoomouBifADC.quantize_clips_below
#print axioms WoomouBifADC.quantize_clips_above
#print axioms WoomouBifADC.gridStep_eq_iff_rounding_cell
#print axioms WoomouBifADC.finite_edge_parameter_certificate
#print axioms WoomouBifADC.rawCode16_at11
#print axioms WoomouBifADC.rawCode16_at12
#print axioms WoomouBifADC.edges16_parameter_iff
#print axioms WoomouBifADC.half_up_ties16
#print axioms WoomouBifADC.cycle16_lower_endpoint
#print axioms WoomouBifADC.cycle16_upper_endpoint
#print axioms WoomouBifADC.exact_two_cycle_of_edges
#print axioms WoomouBifADC.exact_two_cycle16_iff