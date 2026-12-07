import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Asymptotics.Defs

open Filter
open scoped BigOperators Topology Asymptotics

namespace Woomou

noncomputable section

def invDen (h j : ℕ) : ℝ :=
  ((h : ℝ) ^ j * (j.factorial : ℝ))⁻¹

def fsTerm (h : ℕ) (w : ℕ → ℤ) (j : ℕ) : ℝ :=
  (w j : ℝ) * invDen h j

def fsValue (h : ℕ) (w : ℕ → ℤ) : ℝ :=
  ∑' j : ℕ, fsTerm h w j

/-- Exclusive upper endpoint. -/
def prefixSum (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, f j

def fsScale (h k : ℕ) : ℝ :=
  (h : ℝ) ^ (k + 1) * (k.factorial : ℝ)

def LinearGrowth (w : ℕ → ℤ) (C : ℝ) : Prop :=
  ∀ j : ℕ, |(w j : ℝ)| ≤ C * ((j : ℝ) + 1)

/-- The scaled prefix through index `k`, computed wholly in `ℤ`. -/
def intPart (h : ℕ) (w : ℕ → ℤ) : ℕ → ℤ
  | 0 => (h : ℤ) * w 0
  | k + 1 =>
      ((h : ℤ) * ((k : ℤ) + 1)) * intPart h w k +
        (h : ℤ) * w (k + 1)

def errFactor (h : ℕ) (C : ℝ) (k : ℕ) : ℝ :=
  C * ((k : ℝ) + 3) / ((h : ℝ) * ((k : ℝ) + 2) - 1)

private theorem cast_pos_of_one_le {h : ℕ} (hh : 1 ≤ h) :
    0 < (h : ℝ) := by
  exact_mod_cast (show 0 < h by omega)

private theorem fact_cast_pos (j : ℕ) : 0 < (j.factorial : ℝ) := by
  exact_mod_cast Nat.factorial_pos j

private theorem invDen_nonneg (h j : ℕ) : 0 ≤ invDen h j := by
  unfold invDen
  positivity

private theorem invDen_step {h : ℕ} (hh : 1 ≤ h) (j : ℕ) :
    (h : ℝ) * ((j : ℝ) + 1) * invDen h (j + 1) = invDen h j := by
  have hh' := cast_pos_of_one_le hh
  have hf := fact_cast_pos j
  have hj : 0 < (j : ℝ) + 1 := by positivity
  simp only [invDen, pow_succ, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_succ, Nat.cast_add, Nat.cast_one]
  field_simp [hh'.ne', hf.ne', hj.ne'] <;> ring

private theorem fsScale_succ (h j : ℕ) :
    fsScale h (j + 1) =
      ((h : ℝ) * ((j : ℝ) + 1)) * fsScale h j := by
  simp only [fsScale, pow_succ, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_succ, Nat.cast_add, Nat.cast_one] <;> ring

private theorem scale_weight_same {h : ℕ} (hh : 1 ≤ h) (j : ℕ) :
    fsScale h j * invDen h j = (h : ℝ) := by
  have hh' := cast_pos_of_one_le hh
  have hf := fact_cast_pos j
  simp only [fsScale, invDen, pow_succ]
  field_simp [hh'.ne', hf.ne'] <;> ring

private theorem scale_weight_next {h : ℕ} (hh : 1 ≤ h) (j : ℕ) :
    fsScale h j * invDen h (j + 1) = 1 / ((j : ℝ) + 1) := by
  have hh' := cast_pos_of_one_le hh
  have hf := fact_cast_pos j
  have hj : 0 < (j : ℝ) + 1 := by positivity
  simp only [fsScale, invDen, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_succ, Nat.cast_add, Nat.cast_one]
  field_simp [hh'.ne', hf.ne', hj.ne'] <;> ring

private theorem prefixSum_succ (f : ℕ → ℝ) (N : ℕ) :
    prefixSum f (N + 1) = prefixSum f N + f N := by
  simp only [prefixSum, Finset.sum_range_succ]

private theorem scale_term_same {h : ℕ} (hh : 1 ≤ h)
    (w : ℕ → ℤ) (j : ℕ) :
    fsScale h j * fsTerm h w j = (h : ℝ) * (w j : ℝ) := by
  calc
    _ = (fsScale h j * invDen h j) * (w j : ℝ) := by
      unfold fsTerm
      ring
    _ = _ := by rw [scale_weight_same hh j]

/-- Exact denominator clearing through index `k`. -/
theorem scale_prefix {h : ℕ} (hh : 1 ≤ h) (w : ℕ → ℤ) (k : ℕ) :
    fsScale h k * prefixSum (fsTerm h w) (k + 1) =
      (intPart h w k : ℝ) := by
  induction k with
  | zero =>
      simp [fsScale, prefixSum, fsTerm, invDen, intPart]
  | succ k ih =>
      calc
        _ = fsScale h (k + 1) * prefixSum (fsTerm h w) (k + 1) +
              (h : ℝ) * (w (k + 1) : ℝ) := by
                rw [prefixSum_succ (fsTerm h w) (k + 1), mul_add,
                  scale_term_same hh w (k + 1)]
        _ = _ := by
          rw [fsScale_succ h k, mul_assoc, ih] <;> simp [intPart]

/-- Keep one more term: its denominator is exactly the displayed `k+1`
    before any cancellation against the coefficient. -/
theorem scale_prefix_next {h : ℕ} (hh : 1 ≤ h)
    (w : ℕ → ℤ) (k : ℕ) :
    fsScale h k * prefixSum (fsTerm h w) (k + 2) =
      (intPart h w k : ℝ) + (w (k + 1) : ℝ) / ((k : ℝ) + 1) := by
  have ht : fsScale h k * fsTerm h w (k + 1) =
      (w (k + 1) : ℝ) / ((k : ℝ) + 1) := by
    calc
      _ = (fsScale h k * invDen h (k + 1)) * (w (k + 1) : ℝ) := by
        unfold fsTerm
        ring
      _ = _ := by rw [scale_weight_next hh k]; ring
  rw [prefixSum_succ (fsTerm h w) (k + 1), mul_add,
    scale_prefix hh w k, ht]

private theorem errDen_pos {h : ℕ} (hh : 1 ≤ h) (k : ℕ) :
    0 < (h : ℝ) * ((k : ℝ) + 2) - 1 := by
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have ht := mul_le_mul_of_nonneg_right h1
    (show 0 ≤ (k : ℝ) + 2 by positivity)
  have hk : 0 ≤ (k : ℝ) := by positivity
  linarith

private theorem errFactor_nonneg {h : ℕ} (hh : 1 ≤ h)
    {C : ℝ} (hC : 0 ≤ C) (k : ℕ) : 0 ≤ errFactor h C k := by
  exact div_nonneg (mul_nonneg hC (by positivity)) (errDen_pos hh k).le

/-- One summand is bounded by the decrement of the majorant.
    The bound on `j` is inclusive. -/
private theorem step_bound {h : ℕ} (hh : 1 ≤ h) (w : ℕ → ℤ)
    {C : ℝ} (hC : 0 ≤ C) (hw : LinearGrowth w C)
    (k j : ℕ) (hj : k + 1 ≤ j) :
    |fsTerm h w (j + 1)| ≤
      errFactor h C k * invDen h j -
      errFactor h C k * invDen h (j + 1) := by
  have hkj : (k : ℝ) + 1 ≤ j := by exact_mod_cast hj
  have cross :
      ((j : ℝ) + 2) * ((h : ℝ) * ((k : ℝ) + 2) - 1) ≤
      ((k : ℝ) + 3) * ((h : ℝ) * ((j : ℝ) + 1) - 1) := by
    nlinarith only [mul_nonneg (show 0 ≤ (h : ℝ) + 1 by positivity)
      (sub_nonneg.mpr hkj)]
  have hr : C * ((j : ℝ) + 2) ≤
      errFactor h C k * ((h : ℝ) * ((j : ℝ) + 1) - 1) := by
    unfold errFactor
    rw [div_mul_eq_mul_div, le_div_iff₀ (errDen_pos hh k)]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left cross hC
  have he : ((j + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 2 := by
    push_cast <;> ring
  have hwj : |(w (j + 1) : ℝ)| ≤ C * ((j : ℝ) + 2) := by
    simpa only [he] using hw (j + 1)
  calc
    _ = |(w (j + 1) : ℝ)| * invDen h (j + 1) := by
      rw [fsTerm, abs_mul, abs_of_nonneg (invDen_nonneg h (j + 1))]
    _ ≤ (errFactor h C k * ((h : ℝ) * ((j : ℝ) + 1) - 1)) *
          invDen h (j + 1) :=
      mul_le_mul_of_nonneg_right (hwj.trans hr) (invDen_nonneg h (j + 1))
    _ = _ := by rw [← invDen_step hh j]; ring

/-- Finite tail over indices `k+2, ..., q`. The negative endpoint
    correction is retained; this also covers the empty block `q=k+1`. -/
theorem finite_tail {h : ℕ} (hh : 1 ≤ h) (w : ℕ → ℤ)
    {C : ℝ} (hC : 0 ≤ C) (hw : LinearGrowth w C)
    (k q : ℕ) (hq : k + 1 ≤ q) :
    |prefixSum (fsTerm h w) (q + 1) - prefixSum (fsTerm h w) (k + 2)| ≤
      errFactor h C k * invDen h (k + 1) -
      errFactor h C k * invDen h q := by
  induction q, hq using Nat.le_induction with
  | base => simp
  | succ q hq ih =>
      calc
        _ = |(prefixSum (fsTerm h w) (q + 1) -
              prefixSum (fsTerm h w) (k + 2)) + fsTerm h w (q + 1)| := by
                rw [prefixSum_succ (fsTerm h w) (q + 1)]
                congr 1 <;> ring
        _ ≤ |prefixSum (fsTerm h w) (q + 1) -
              prefixSum (fsTerm h w) (k + 2)| + |fsTerm h w (q + 1)| :=
                abs_add_le _ _
        _ ≤ (errFactor h C k * invDen h (k + 1) -
              errFactor h C k * invDen h q) +
            (errFactor h C k * invDen h q -
              errFactor h C k * invDen h (q + 1)) :=
                add_le_add ih (step_bound hh w hC hw k q hq)
        _ = _ := by ring

/-- Absolute convergence is a conclusion, not an assumption about `fsValue`. -/
theorem summable_abs_term {h : ℕ} (hh : 1 ≤ h) (w : ℕ → ℤ)
    {C : ℝ} (hC : 0 ≤ C) (hw : LinearGrowth w C) :
    Summable (fun j => |fsTerm h w j|) := by
  let U : ℕ → ℝ := fun j => errFactor h C 0 * invDen h j
  have hu (j : ℕ) : 0 ≤ U j :=
    mul_nonneg (errFactor_nonneg hh hC 0) (invDen_nonneg h j)
  have hs (j : ℕ) : |fsTerm h w (j + 2)| ≤ U (j + 1) - U (j + 2) :=
    step_bound hh w hC hw 0 (j + 1) (by omega)
  have hsum (N : ℕ) :
      (∑ j ∈ Finset.range N, |fsTerm h w (j + 2)|) ≤ U 1 - U (N + 1) := by
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ]
        linarith only [ih, hs N]
  have hB (N : ℕ) : (∑ j ∈ Finset.range N, |fsTerm h w (j + 2)|) ≤ U 1 :=
    (hsum N).trans (sub_le_self _ (hu (N + 1)))
  have hshift : Summable (fun j => |fsTerm h w (j + 2)|) :=
    summable_of_sum_range_le (fun j => abs_nonneg _) hB
  exact (summable_nat_add_iff 2 (f := fun j => |fsTerm h w j|)).mp hshift

/-- Woomou's factorial-series approximate integrality estimate. -/
theorem factorial_approx {h : ℕ} (hh : 1 ≤ h) (w : ℕ → ℤ)
    {C : ℝ} (hC : 0 ≤ C) (hw : LinearGrowth w C) (k : ℕ) :
    |fsScale h k * fsValue h w - (intPart h w k : ℝ) -
      (w (k + 1) : ℝ) / ((k : ℝ) + 1)| ≤
        errFactor h C k / ((k : ℝ) + 1) := by
  have hn : Summable (fun j => ‖fsTerm h w j‖) := by
    simpa only [Real.norm_eq_abs] using summable_abs_term hh w hC hw
  have hs : Summable (fsTerm h w) := hn.of_norm
  have ht : Tendsto (prefixSum (fsTerm h w)) atTop (𝓝 (fsValue h w)) :=
    hs.hasSum.tendsto_sum_nat
  have ht' :
      Tendsto (fun N => |prefixSum (fsTerm h w) N -
        prefixSum (fsTerm h w) (k + 2)|) atTop
          (𝓝 |fsValue h w - prefixSum (fsTerm h w) (k + 2)|) :=
    (ht.sub tendsto_const_nhds).abs
  have herr :
      |fsValue h w - prefixSum (fsTerm h w) (k + 2)| ≤
        errFactor h C k * invDen h (k + 1) := by
    refine le_of_tendsto ht' ?_
    filter_upwards [eventually_ge_atTop (k + 2)] with N hN
    obtain ⟨q, rfl⟩ : ∃ q : ℕ, N = q + 1 := ⟨N - 1, by omega⟩
    exact (finite_tail hh w hC hw k q (by omega)).trans
      (sub_le_self _ (mul_nonneg (errFactor_nonneg hh hC k) (invDen_nonneg h q)))
  have hscale : 0 ≤ fsScale h k := by unfold fsScale; positivity
  calc
    _ = |fsScale h k * (fsValue h w - prefixSum (fsTerm h w) (k + 2))| := by
      rw [mul_sub, scale_prefix_next hh w k]
      congr 1 <;> ring
    _ = fsScale h k * |fsValue h w - prefixSum (fsTerm h w) (k + 2)| := by
      rw [abs_mul, abs_of_nonneg hscale]
    _ ≤ fsScale h k * (errFactor h C k * invDen h (k + 1)) :=
      mul_le_mul_of_nonneg_left herr hscale
    _ = errFactor h C k * (fsScale h k * invDen h (k + 1)) := by ring
    _ = _ := by rw [scale_weight_next hh k]; ring

theorem factorial_approx_simple {h : ℕ} (hh : 1 ≤ h) (w : ℕ → ℤ)
    {C : ℝ} (hC : 0 ≤ C) (hw : LinearGrowth w C) (k : ℕ) :
    |fsScale h k * fsValue h w - (intPart h w k : ℝ) -
      (w (k + 1) : ℝ) / ((k : ℝ) + 1)| ≤
        (3 * C / (h : ℝ)) / ((k : ℝ) + 1) := by
  apply (factorial_approx hh w hC hw k).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold errFactor
  apply (div_le_div_iff₀ (errDen_pos hh k) (cast_pos_of_one_le hh)).2
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hp : ((k : ℝ) + 3) * (h : ℝ) ≤
      3 * ((h : ℝ) * ((k : ℝ) + 2) - 1) := by
    nlinarith only [h1, mul_nonneg (show 0 ≤ (h : ℝ) by positivity)
      (show 0 ≤ (k : ℝ) by positivity)]
  calc
    _ = C * (((k : ℝ) + 3) * (h : ℝ)) := by ring
    _ ≤ C * (3 * ((h : ℝ) * ((k : ℝ) + 2) - 1)) :=
      mul_le_mul_of_nonneg_left hp hC
    _ = _ := by ring

theorem factorial_isBigO {h : ℕ} (hh : 1 ≤ h) (w : ℕ → ℤ)
    {C : ℝ} (hC : 0 ≤ C) (hw : LinearGrowth w C) :
    (fun k : ℕ => fsScale h k * fsValue h w - (intPart h w k : ℝ) -
      (w (k + 1) : ℝ) / ((k : ℝ) + 1)) =O[atTop]
        (fun k : ℕ => (k : ℝ)⁻¹) := by
  refine Asymptotics.IsBigO.of_bound (3 * C / (h : ℝ)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hk' := cast_pos_of_one_le hk
  have hM : 0 ≤ 3 * C / (h : ℝ) := by positivity
  calc
    ‖fsScale h k * fsValue h w - (intPart h w k : ℝ) -
      (w (k + 1) : ℝ) / ((k : ℝ) + 1)‖ ≤
        (3 * C / (h : ℝ)) / ((k : ℝ) + 1) := by
          simpa only [Real.norm_eq_abs] using factorial_approx_simple hh w hC hw k
    _ ≤ (3 * C / (h : ℝ)) / (k : ℝ) :=
      div_le_div_of_nonneg_left hM hk' (by linarith)
    _ = (3 * C / (h : ℝ)) * ‖(k : ℝ)⁻¹‖ := by
      simp only [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hk'.le),
        div_eq_mul_inv]

end
end Woomou

#print axioms Woomou.factorial_isBigO
