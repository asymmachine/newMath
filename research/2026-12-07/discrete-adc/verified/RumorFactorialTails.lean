import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Asymptotics.Defs

/-!
Factorial obstruction component for A177356.
Credit: Woomou.

This file does not assert termination of a rumor sequence.
-/

open scoped BigOperators

namespace Woomou.FactorialObstruction

def den (h : ℤ) (n : ℕ) : ℤ :=
  h ^ n * (n.factorial : ℤ)

noncomputable def term (h : ℤ) (w : ℕ → ℤ) (n : ℕ) : ℝ :=
  (w n : ℝ) / (den h n : ℝ)

noncomputable def partialSum (h : ℤ) (w : ℕ → ℤ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, term h w j

private theorem den_pos {h : ℤ} (hh : 1 ≤ h) (n : ℕ) :
    0 < (den h n : ℝ) := by
  have hf : (0 : ℤ) < (n.factorial : ℤ) := by
    exact_mod_cast Nat.factorial_pos n
  have hd : (0 : ℤ) < den h n :=
    mul_pos (pow_pos (show 0 < h by omega) n) hf
  exact_mod_cast hd

private theorem den_step (h : ℤ) (n : ℕ) :
    (den h (n + 1) : ℝ) =
      (den h n : ℝ) * ((h : ℝ) * ((n : ℝ) + 1)) := by
  have hd : den h (n + 1) =
      den h n * (h * ((n : ℤ) + 1)) := by
    simp only [den, pow_succ, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_succ] <;> ring
  rw [hd] <;> push_cast <;> ring

private theorem prefix_step (h : ℤ) (w : ℕ → ℤ) (n : ℕ) :
    partialSum h w (n + 1) = partialSum h w n + term h w n := by
  simp only [partialSum, Finset.sum_range_succ]

private theorem den_mul_term {h : ℤ} (hh : 1 ≤ h) (w : ℕ → ℤ) (n : ℕ) :
    (den h n : ℝ) * term h w n = (w n : ℝ) := by
  unfold term
  field_simp [(den_pos hh n).ne'] <;> ring

/-- The partialSum *through* index `n` clears with denominator `den h n`. -/
theorem prefix_integer {h : ℤ} (hh : 1 ≤ h) (w : ℕ → ℤ) (n : ℕ) :
    ∃ a : ℤ, (den h n : ℝ) * partialSum h w (n + 1) = (a : ℝ) := by
  induction n with
  | zero =>
      exact ⟨w 0, by simp [partialSum, term, den]⟩
  | succ n ih =>
      obtain ⟨a, ha⟩ := ih
      refine ⟨a * (h * ((n : ℤ) + 1)) + w (n + 1), ?_⟩
      calc
        (den h (n + 1) : ℝ) * partialSum h w ((n + 1) + 1) =
            ((den h n : ℝ) * partialSum h w (n + 1)) *
              ((h : ℝ) * ((n : ℝ) + 1)) + (w (n + 1) : ℝ) := by
          rw [prefix_step h w (n + 1), mul_add, den_mul_term hh w (n + 1),
            den_step h n]
          ring
        _ = _ := by rw [ha] <;> push_cast <;> ring

/-- Arithmetic part; no assumption about convergence is needed. -/
theorem tail_integer {h : ℤ} (hh : 1 ≤ h) (w : ℕ → ℤ)
    (p : ℤ) {q : ℕ} (hq : 0 < q) (n : ℕ) :
    ∃ e : ℤ,
      ((p : ℝ) / (q : ℝ) - partialSum h w (n + 1)) *
        ((q : ℝ) * (den h n : ℝ)) = (e : ℝ) := by
  obtain ⟨a, ha⟩ := prefix_integer hh w n
  refine ⟨den h n * p - (q : ℤ) * a, ?_⟩
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  push_cast
  rw [← ha]
  field_simp [hqr.ne'] <;> ring

private theorem den_growth {h : ℤ} (hh : 1 ≤ h)
    {k : ℕ} (hk : 0 < k) (t : ℕ) :
    (2 : ℝ) ^ t * (den h k : ℝ) ≤ (den h (t + k) : ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
      have hj : 1 ≤ t + k := by omega
      have hjr : (1 : ℝ) ≤ ((t + k : ℕ) : ℝ) := by exact_mod_cast hj
      have hhr : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      have hf : ((t + k : ℕ) : ℝ) + 1 ≤
          (h : ℝ) * (((t + k : ℕ) : ℝ) + 1) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hhr
          (show (0 : ℝ) ≤ ((t + k : ℕ) : ℝ) + 1 by positivity)
      have htwo : (2 : ℝ) ≤ (h : ℝ) * (((t + k : ℕ) : ℝ) + 1) := by
        linarith only [hjr, hf]
      calc
        (2 : ℝ) ^ (t + 1) * (den h k : ℝ) =
            ((2 : ℝ) ^ t * (den h k : ℝ)) * 2 := by rw [pow_succ]; ring
        _ ≤ (den h (t + k) : ℝ) * ((h : ℝ) * (((t + k : ℕ) : ℝ) + 1)) :=
          mul_le_mul ih htwo (by norm_num) (den_pos hh (t + k)).le
        _ = _ := by rw [Nat.succ_add, den_step]

private theorem major {h : ℤ} (hh : 1 ≤ h) {w : ℕ → ℤ} {C : ℕ}
    (hw : ∀ j, |w j| ≤ (C : ℤ)) {k : ℕ} (hk : 0 < k) (t : ℕ) :
    ‖term h w (t + k)‖ ≤
      ((C : ℝ) / (den h k : ℝ)) * (1 / 2 : ℝ) ^ t := by
  have hwt : |(w (t + k) : ℝ)| ≤ (C : ℝ) := by
    exact_mod_cast hw (t + k)
  have hp : 0 < (2 : ℝ) ^ t * (den h k : ℝ) :=
    mul_pos (pow_pos (by norm_num) _) (den_pos hh k)
  rw [Real.norm_eq_abs, term, abs_div, abs_of_pos (den_pos hh (t + k))]
  calc
    _ ≤ (C : ℝ) / (den h (t + k) : ℝ) :=
      div_le_div_of_nonneg_right hwt (den_pos hh (t + k)).le
    _ ≤ (C : ℝ) / ((2 : ℝ) ^ t * (den h k : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) hp (den_growth hh hk t)
    _ = _ := by
      rw [div_pow, one_pow]
      field_simp [(den_pos hh k).ne', pow_ne_zero t (by norm_num : (2 : ℝ) ≠ 0)]
        <;> ring

private theorem geom_sum (v : ℝ) :
    HasSum (fun t : ℕ => v * (1 / 2 : ℝ) ^ t) (v * 2) := by
  have hs := hasSum_geometric_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num : (1/2 : ℝ) < 1)
  have he : (1-(1/2 : ℝ))⁻¹ = 2 := by norm_num
  rw [he] at hs
  exact hs.mul_left v

theorem summable_term {h : ℤ} (hh : 1 ≤ h) {w : ℕ → ℤ} {C : ℕ}
    (hw : ∀ j, |w j| ≤ (C : ℤ)) : Summable (term h w) := by
  have ht : Summable (fun t : ℕ => term h w (t + 1)) :=
    Summable.of_norm_bounded (geom_sum ((C : ℝ) / (den h 1 : ℝ))).summable
      (major hh hw (k := 1) (by decide))
  apply (summable_nat_add_iff 1).mp
  simpa only [Nat.add_comm] using ht

/-- Signed tail estimate, valid starting at index `k = 1`. -/
theorem tail_bound {h : ℤ} (hh : 1 ≤ h) {w : ℕ → ℤ} {C : ℕ}
    (hw : ∀ j, |w j| ≤ (C : ℤ)) {s : ℝ} (hs : HasSum (term h w) s)
    {k : ℕ} (hk : 0 < k) :
    |s - partialSum h w k| ≤ 2 * (C : ℝ) / (den h k : ℝ) := by
  let v : ℝ := (C : ℝ) / (den h k : ℝ)
  have hid : partialSum h w k + (∑' t : ℕ, term h w (t + k)) = s := by
    simpa only [partialSum, hs.tsum_eq, Nat.add_comm] using
      (hs.summable.sum_add_tsum_nat_add k)
  have he : s - partialSum h w k = ∑' t : ℕ, term h w (t + k) := by
    linarith only [hid]
  have hm : ∀ t : ℕ, ‖term h w (t + k)‖ ≤ v * (1 / 2 : ℝ) ^ t :=
    major hh hw hk
  have hb : ‖∑' t : ℕ, term h w (t + k)‖ ≤ v * 2 :=
    tsum_of_norm_bounded (geom_sum v) hm
  rw [he, ← Real.norm_eq_abs]
  calc
    _ ≤ v * 2 := hb
    _ = _ := by dsimp only [v]; ring

/-- Once the scaled tail is smaller than the integer gap, the partialSum is exact. -/
theorem prefix_exact {h : ℤ} (hh : 1 ≤ h) {w : ℕ → ℤ} {C : ℕ}
    (hw : ∀ j, |w j| ≤ (C : ℤ)) {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hs : HasSum (term h w) ((p : ℝ) / (q : ℝ))) (n : ℕ)
    (hn : (2 : ℤ) * (C : ℤ) * (q : ℤ) < h * ((n : ℤ) + 1)) :
    partialSum h w (n + 1) = (p : ℝ) / (q : ℝ) := by
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hd := den_pos hh n
  have hqd := mul_pos hqr hd
  have hnr : (2 : ℝ) * (C : ℝ) * (q : ℝ) < (h : ℝ) * ((n : ℝ) + 1) := by
    exact_mod_cast hn
  have ht := tail_bound hh hw hs (k := n + 1) (by omega)
  have hlt : |(p : ℝ) / (q : ℝ) - partialSum h w (n + 1)| <
      1 / ((q : ℝ) * (den h n : ℝ)) := by
    apply lt_of_le_of_lt ht
    apply (div_lt_div_iff₀ (den_pos hh (n + 1)) hqd).2
    rw [den_step h n]
    calc
      _ = (2 * (C : ℝ) * (q : ℝ)) * (den h n : ℝ) := by ring
      _ < ((h : ℝ) * ((n : ℝ) + 1)) * (den h n : ℝ) :=
        mul_lt_mul_of_pos_right hnr hd
      _ = _ := by ring
  obtain ⟨e, he⟩ := tail_integer hh w p hq n
  have her : |(e : ℝ)| < 1 := by
    rw [← he, abs_mul, abs_of_pos hqd]
    exact (lt_div_iff₀ hqd).mp hlt
  have hei : |e| < (1 : ℤ) := by exact_mod_cast her
  obtain ⟨hel, heu⟩ := abs_lt.mp hei
  have he0 : e = 0 := by omega
  rw [he0, Int.cast_zero] at he
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hqd.ne')).symm

theorem zero_succ {h : ℤ} (hh : 1 ≤ h) {w : ℕ → ℤ} {C : ℕ}
    (hw : ∀ j, |w j| ≤ (C : ℤ)) {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hs : HasSum (term h w) ((p : ℝ) / (q : ℝ))) (n : ℕ)
    (hn : (2 : ℤ) * (C : ℤ) * (q : ℤ) < h * ((n : ℤ) + 1)) :
    w (n + 1) = 0 := by
  have hn' : (2 : ℤ) * (C : ℤ) * (q : ℤ) <
      h * (((n + 1 : ℕ) : ℤ) + 1) := by
    push_cast <;> nlinarith only [hn, hh]
  have h0 := prefix_exact hh hw hq hs n hn
  have h1 := prefix_exact hh hw hq hs (n + 1) hn'
  rw [prefix_step h w (n + 1), h0] at h1
  have ht : term h w (n + 1) = 0 := by linarith only [h1]
  have hz : (w (n + 1) : ℝ) = 0 := by
    rw [← den_mul_term hh w (n + 1), ht, mul_zero]
  exact_mod_cast hz

theorem factorial_obstruction {h : ℤ} (hh : 1 ≤ h) {w : ℕ → ℤ}
    (bounded : ∃ C : ℕ, ∀ j, |w j| ≤ (C : ℤ))
    (rational_value : ∃ s : ℚ,
      (∑' j : ℕ, (w j : ℝ) / ((h : ℝ) ^ j * (j.factorial : ℝ))) = (s : ℝ)) :
    ∃ N : ℕ, ∀ j ≥ N, w j = 0 := by
  obtain ⟨C, hw⟩ := bounded
  obtain ⟨s, hs⟩ := rational_value
  have heq : (∑' j : ℕ, term h w j) = (s : ℝ) := by
    simpa [term, den] using hs
  have H := (summable_term hh hw).hasSum
  rw [heq] at H
  have HS : HasSum (term h w) ((s.num : ℝ) / (s.den : ℝ)) := by
    simpa only [Rat.cast_def] using H
  refine ⟨2 * C * s.den + 1, ?_⟩
  intro j hj
  cases j with
  | zero => omega
  | succ n =>
      apply zero_succ hh hw s.den_pos HS n
      have hn : 2 * C * s.den ≤ n := by omega
      have hn' : (2 : ℤ) * (C : ℤ) * (s.den : ℤ) ≤ (n : ℤ) := by
        exact_mod_cast hn
      have hf : (n : ℤ) + 1 ≤ h * ((n : ℤ) + 1) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hh
          (show (0 : ℤ) ≤ (n : ℤ) + 1 by positivity)
      omega

end Woomou.FactorialObstruction

#print axioms Woomou.FactorialObstruction.factorial_obstruction
