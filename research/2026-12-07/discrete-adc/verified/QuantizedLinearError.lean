import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Basic

open Filter
open scoped BigOperators Topology

namespace Woomou

/-- Uniform absolute error specification, with no restriction on the input. -/
def HalfStep (Q : ℝ → ℝ) (Δ : ℝ) : Prop :=
  ∀ t : ℝ, |Q t - t| ≤ Δ / 2

/-- `x` is the exact trajectory and `y` the quantized trajectory.
Their initial values need not agree. -/
structure Tracks (a : ℝ) (Q : ℝ → ℝ) (x y : ℕ → ℝ) : Prop where
  exact_next : ∀ n : ℕ, x (n + 1) = a * x n
  quant_next : ∀ n : ℕ, y (n + 1) = Q (a * y n)

variable {a Δ : ℝ} {Q : ℝ → ℝ} {x y : ℕ → ℝ}

theorem step_error (hQ : HalfStep Q Δ) (hxy : Tracks a Q x y) (n : ℕ) :
    |y (n + 1) - x (n + 1)| ≤ |a| * |y n - x n| + Δ / 2 := by
  calc
    |y (n + 1) - x (n + 1)| =
        |(Q (a * y n) - a * y n) + a * (y n - x n)| := by
          rw [hxy.quant_next n, hxy.exact_next n]
          congr 1 <;> ring
    _ ≤ |Q (a * y n) - a * y n| + |a * (y n - x n)| :=
      abs_add_le _ _
    _ ≤ |a| * |y n - x n| + Δ / 2 := by
      rw [abs_mul]
      linarith only [hQ (a * y n)]

/-- Division-free geometric sum identity; valid also at `r = 1`. -/
private theorem sum_defect (r : ℝ) (n : ℕ) :
    (1 - r) * (∑ j ∈ Finset.range n, r ^ j) = 1 - r ^ n := by
  first
  | linear_combination -(geom_sum_mul r n)
  | induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ r n]
      ring

/-- The finite estimate does not require stability. -/
theorem finite_error (hQ : HalfStep Q Δ) (hxy : Tracks a Q x y) (n : ℕ) :
    |y n - x n| ≤
      |a| ^ n * |y 0 - x 0| +
        Δ / 2 * (∑ j ∈ Finset.range n, |a| ^ j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      |y (n + 1) - x (n + 1)| ≤ |a| * |y n - x n| + Δ / 2 :=
        step_error hQ hxy n
      _ ≤ |a| * (|a| ^ n * |y 0 - x 0| +
            Δ / 2 * (∑ j ∈ Finset.range n, |a| ^ j)) + Δ / 2 :=
        add_le_add (mul_le_mul_of_nonneg_left ih (abs_nonneg a)) le_rfl
      _ = |a| ^ (n + 1) * |y 0 - x 0| +
            Δ / 2 * (∑ j ∈ Finset.range (n + 1), |a| ^ j) := by
        rw [Finset.sum_range_succ, pow_succ (|a|) n]
        linear_combination -(Δ / 2) * (sum_defect (|a|) n)

private theorem partial_sum_le {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (n : ℕ) :
    (∑ j ∈ Finset.range n, r ^ j) ≤ 1 / (1 - r) := by
  apply (le_div_iff₀ (sub_pos.mpr hr₁)).2
  rw [mul_comm _ (1 - r), sum_defect]
  linarith only [pow_nonneg hr₀ n]

theorem error_envelope (hQ : HalfStep Q Δ) (hxy : Tracks a Q x y)
    (ha : |a| < 1) (n : ℕ) :
    |y n - x n| ≤
      |a| ^ n * |y 0 - x 0| + Δ / (2 * (1 - |a|)) := by
  -- No extra sign assumption on Δ is needed: the specification implies this.
  have hd : 0 ≤ Δ / 2 := (abs_nonneg _).trans (hQ 0)
  calc
    |y n - x n| ≤ |a| ^ n * |y 0 - x 0| +
        Δ / 2 * (∑ j ∈ Finset.range n, |a| ^ j) :=
      finite_error hQ hxy n
    _ ≤ |a| ^ n * |y 0 - x 0| + Δ / 2 * (1 / (1 - |a|)) :=
      add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (partial_sum_le (abs_nonneg a) ha n) hd)
    _ = |a| ^ n * |y 0 - x 0| + Δ / (2 * (1 - |a|)) := by
      have hden : 1 - |a| ≠ 0 := ne_of_gt (sub_pos.mpr ha)
      field_simp [hden] <;> ring

/-- For each positive slack, the error is eventually strictly below the
limiting envelope plus that slack. -/
theorem eventual_error (hQ : HalfStep Q Δ) (hxy : Tracks a Q x y)
    (ha : |a| < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, |y n - x n| < Δ / (2 * (1 - |a|)) + ε := by
  let C : ℝ := Δ / (2 * (1 - |a|))
  have hp : Tendsto (fun n : ℕ => |a| ^ n) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg a) ha
  have hinit :
      Tendsto (fun _ : ℕ => |y 0 - x 0|) atTop (𝓝 (|y 0 - x 0|)) :=
    tendsto_const_nhds
  have hc : Tendsto (fun _ : ℕ => C) atTop (𝓝 C) := tendsto_const_nhds
  have hm :
      Tendsto (fun n : ℕ => |a| ^ n * |y 0 - x 0| + C) atTop (𝓝 C) := by
    simpa only [zero_mul, zero_add] using ((hp.mul hinit).add hc)
  have hev :
      ∀ᶠ n : ℕ in atTop, |a| ^ n * |y 0 - x 0| + C < C + ε :=
    (tendsto_order.1 hm).2 _ (lt_add_of_pos_right C hε)
  filter_upwards [hev] with n hn
  exact lt_of_le_of_lt (error_envelope hQ hxy ha n) hn

/-- For a nonnegative real sequence, every eventual upper bound majorizes
the limsup. Nonnegativity explicitly supplies the lower bound needed by
`csInf_le` in the conditionally complete order on `ℝ`. -/
private theorem limsup_le_tail {u : ℕ → ℝ} {c : ℝ}
    (hu : ∀ n, 0 ≤ u n) (hc : ∀ᶠ n : ℕ in atTop, u n ≤ c) :
    Filter.limsup u atTop ≤ c := by
  change sInf {b : ℝ | ∀ᶠ n : ℕ in atTop, u n ≤ b} ≤ c
  have hb : BddBelow {b : ℝ | ∀ᶠ n : ℕ in atTop, u n ≤ b} := by
    refine ⟨0, ?_⟩
    intro b h
    have hev : ∀ᶠ n : ℕ in atTop, u n ≤ b := h
    obtain ⟨n, hn⟩ := hev.exists
    exact (hu n).trans hn
  exact csInf_le hb hc

theorem limsup_error (hQ : HalfStep Q Δ) (hxy : Tracks a Q x y)
    (ha : |a| < 1) :
    Filter.limsup (fun n : ℕ => |y n - x n|) atTop ≤
      Δ / (2 * (1 - |a|)) := by
  apply le_of_not_gt
  intro hbad
  obtain ⟨c, hBc, hcL⟩ := exists_between hbad
  have he := eventual_error hQ hxy ha (sub_pos.mpr hBc)
  have hub : ∀ᶠ n : ℕ in atTop, |y n - x n| ≤ c := by
    filter_upwards [he] with n hn
    linarith only [hn]
  exact (not_le_of_gt hcL)
    (limsup_le_tail (fun n => abs_nonneg (y n - x n)) hub)

/-! Explicit ideal uniform quantizer. There are no endpoints or saturation
levels. At a tie the larger grid point is selected. -/

noncomputable def midtread (Δ t : ℝ) : ℝ :=
  Δ * (⌊t / Δ + 1 / 2⌋ : ℝ)

theorem midtread_halfStep (hΔ : 0 < Δ) : HalfStep (midtread Δ) Δ := by
  intro t
  let z : ℝ := t / Δ + 1 / 2
  have hup : Δ * (⌊z⌋ : ℝ) ≤ Δ * z :=
    mul_le_mul_of_nonneg_left (Int.floor_le z) hΔ.le
  have hlo : Δ * z < Δ * ((⌊z⌋ : ℝ) + 1) :=
    mul_lt_mul_of_pos_left (Int.lt_floor_add_one z) hΔ
  have hz : Δ * z = t + Δ / 2 := by
    change Δ * (t / Δ + 1 / 2) = t + Δ / 2
    field_simp [ne_of_gt hΔ] <;> ring
  rw [hz] at hup hlo
  rw [mul_add, mul_one] at hlo
  change |Δ * (⌊z⌋ : ℝ) - t| ≤ Δ / 2
  exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hup]⟩

/-- Both requested bounds, specialized to the explicit quantizer, without
postulating an error property of that quantizer. -/
theorem midtread_bounds (hΔ : 0 < Δ) (ha : |a| < 1)
    (hxy : Tracks a (midtread Δ) x y) :
    (∀ n : ℕ, |y n - x n| ≤
      |a| ^ n * |y 0 - x 0| +
        Δ / 2 * (∑ j ∈ Finset.range n, |a| ^ j)) ∧
    (Filter.limsup (fun n : ℕ => |y n - x n|) atTop ≤
      Δ / (2 * (1 - |a|))) :=
  ⟨finite_error (midtread_halfStep hΔ) hxy,
   limsup_error (midtread_halfStep hΔ) hxy ha⟩

/-! Exact trajectory test: Δ = 1, a = 1/2, x₀ = y₀ = 1.
The quantized state stays at 1 because every quantization is a tie at 1/2.
The exact state is (1/2)^n. -/

private theorem round_half_up : midtread 1 (1 / 2) = 1 := by
  have h : (1 / 2 : ℝ) / 1 + 1 / 2 = 1 := by norm_num
  unfold midtread
  rw [h] <;> norm_num

theorem half_tracks :
    Tracks (1 / 2) (midtread 1)
      (fun n : ℕ => (1 / 2 : ℝ) ^ n) (fun _ : ℕ => (1 : ℝ)) := by
  constructor
  · intro n
    change (1 / 2 : ℝ) ^ (n + 1) = (1 / 2) * (1 / 2) ^ n
    rw [pow_succ, mul_comm]
  · intro n
    change (1 : ℝ) = midtread 1 ((1 / 2) * 1)
    rw [mul_one, round_half_up]

/-- Since the initial error is zero, the right side here is precisely the
finite geometric error allowance. It is attained, not merely approached. -/
theorem half_exact (n : ℕ) :
    |(1 : ℝ) - (1 / 2 : ℝ) ^ n| =
      (1 / 2 : ℝ) * (∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j) := by
  have hg := sum_defect (1 / 2) n
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hg
  have hs : 0 ≤ (∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j) :=
    Finset.sum_nonneg fun j _ => pow_nonneg (by norm_num) j
  have hprod := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hs
  rw [← hg, abs_of_nonneg hprod]

theorem half_limit :
    Tendsto (fun n : ℕ => |(1 : ℝ) - (1 / 2 : ℝ) ^ n|) atTop (𝓝 1) := by
  have hp : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa using (hc.sub hp).abs

end Woomou

#print axioms Woomou.finite_error
#print axioms Woomou.error_envelope
#print axioms Woomou.eventual_error
#print axioms Woomou.limsup_error
#print axioms Woomou.midtread_halfStep
#print axioms Woomou.midtread_bounds
#print axioms Woomou.half_tracks
#print axioms Woomou.half_exact
#print axioms Woomou.half_limit
