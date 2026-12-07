The main comparison theorem is `TauCetiRows.law_vs_stationary` below. It proves that the iterate is a probability row, its difference from the stationary row has mass zero, and both its L1 and TV distances satisfy the requested bound. The underlying `pair_bounds` theorem needs only **equal mass** of the two initial rows; neither row needs to be stationary or nonnegative.

The candidate is a separate file importing `DoeblinFloor.lean`. Its only proof dependency from that file is `RBMFiniteFloor.signed_l1_contraction`. The local `step` and `iter` use exactly the row convention and recursion of the supplied `RBMFiniteFloor.matrixStep` and `RBMFiniteFloor.matrixIter`, so the candidate also works against a base module ending immediately after the one-step theorem. Unlike the supplied `RBMFiniteFloor.signed_l1_iterate_contraction` statement, the signed bound below does not require `[Nonempty X]`. I have no Lean 4.33.1 compilation log for this extension.

```lean
import DoeblinFloor

open scoped BigOperators

namespace TauCetiRows

variable {X : Type*} [Fintype X]

noncomputable def step (Q : X → X → ℝ) (u : X → ℝ) (z : X) : ℝ :=
  ∑ x, u x * Q x z

noncomputable def iter (Q : X → X → ℝ) (u : X → ℝ) : ℕ → X → ℝ
  | 0 => u
  | k + 1 => step Q (iter Q u k)

def IsProb (u : X → ℝ) : Prop :=
  (∀ z, 0 ≤ u z) ∧ (∑ z, u z) = 1

noncomputable def l1Gap (u v : X → ℝ) : ℝ :=
  ∑ z, |u z - v z|

-- Half-L1, i.e. the event-distance normalization on probability rows.
noncomputable def tvGap (u v : X → ℝ) : ℝ :=
  l1Gap u v / 2

theorem step_mass (Q : X → X → ℝ) (hq : ∀ x, (∑ z, Q x z) = 1)
    (u : X → ℝ) :
    (∑ z, step Q u z) = ∑ x, u x := by
  classical
  unfold step
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hq, mul_one]

theorem iter_mass (Q : X → X → ℝ) (hq : ∀ x, (∑ z, Q x z) = 1)
    (u : X → ℝ) (k : ℕ) :
    (∑ z, iter Q u k z) = ∑ x, u x := by
  induction k with
  | zero => rfl
  | succ k ih => exact (step_mass Q hq (iter Q u k)).trans ih

theorem iter_zero_mass (Q : X → X → ℝ) (hq : ∀ x, (∑ z, Q x z) = 1)
    (d : X → ℝ) (hd : (∑ x, d x) = 0) (k : ℕ) :
    (∑ z, iter Q d k z) = 0 :=
  (iter_mass Q hq d k).trans hd

theorem iter_prob (Q : X → X → ℝ) (hq : ∀ x, (∑ z, Q x z) = 1)
    (hq0 : ∀ x z, 0 ≤ Q x z) (u : X → ℝ) (hu : IsProb u) (k : ℕ) :
    IsProb (iter Q u k) := by
  constructor
  · induction k with
    | zero => exact hu.1
    | succ k ih =>
        intro z
        change 0 ≤ ∑ x, iter Q u k x * Q x z
        exact Finset.sum_nonneg fun x _ => mul_nonneg (ih x) (hq0 x z)
  · exact (iter_mass Q hq u k).trans hu.2

-- Needed for multiplying an induction inequality. No sign assumption on L
-- is needed for this direction.
theorem floor_mass_le_one (Q : X → X → ℝ) (L : X → ℝ)
    (hq : ∀ x, (∑ z, Q x z) = 1) (hf : ∀ x z, L z ≤ Q x z) :
    (∑ z, L z) ≤ 1 := by
  classical
  by_cases hx : Nonempty X
  · obtain ⟨x⟩ := hx
    calc
      (∑ z, L z) ≤ ∑ z, Q x z := Finset.sum_le_sum fun z _ => hf x z
      _ = 1 := hq x
  · calc
      (∑ z, L z) = 0 := Finset.sum_eq_zero fun z _ => (hx ⟨z⟩).elim
      _ ≤ 1 := zero_le_one

theorem signed_iter_bound (Q : X → X → ℝ) (L : X → ℝ)
    (hq : ∀ x, (∑ z, Q x z) = 1) (hf : ∀ x z, L z ≤ Q x z)
    (d : X → ℝ) (hd : (∑ x, d x) = 0) (k : ℕ) :
    (∑ z, |iter Q d k z|) ≤ (1 - ∑ z, L z) ^ k * ∑ x, |d x| := by
  have ha : 0 ≤ 1 - ∑ z, L z := sub_nonneg.mpr (floor_mass_le_one Q L hq hf)
  induction k with
  | zero => simp only [iter, pow_zero, one_mul, le_refl]
  | succ k ih =>
      calc
        (∑ z, |iter Q d (k + 1) z|) ≤
            (1 - ∑ z, L z) * ∑ z, |iter Q d k z| :=
          RBMFiniteFloor.signed_l1_contraction
            (iter Q d k) (iter_zero_mass Q hq d hd k) Q L hq hf
        _ ≤ (1 - ∑ z, L z) * ((1 - ∑ z, L z) ^ k * ∑ x, |d x|) :=
          mul_le_mul_of_nonneg_left ih ha
        _ = (1 - ∑ z, L z) ^ (k + 1) * ∑ x, |d x| := by
          rw [pow_succ]
          ring

theorem step_sub (Q : X → X → ℝ) (u v : X → ℝ) :
    step Q (fun x => u x - v x) = (fun z => step Q u z - step Q v z) := by
  funext z
  simp only [step, sub_mul, Finset.sum_sub_distrib]

theorem iter_sub (Q : X → X → ℝ) (u v : X → ℝ) (k : ℕ) :
    iter Q (fun x => u x - v x) k =
      (fun z => iter Q u k z - iter Q v k z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simpa only [iter, ih] using (step_sub Q (iter Q u k) (iter Q v k))

theorem pair_bounds (Q : X → X → ℝ) (L : X → ℝ)
    (hq : ∀ x, (∑ z, Q x z) = 1) (hf : ∀ x z, L z ≤ Q x z)
    (u v : X → ℝ) (hm : (∑ x, u x) = ∑ x, v x) (k : ℕ) :
    l1Gap (iter Q u k) (iter Q v k) ≤
        (1 - ∑ z, L z) ^ k * l1Gap u v ∧
    tvGap (iter Q u k) (iter Q v k) ≤
        (1 - ∑ z, L z) ^ k * tvGap u v := by
  have hd : (∑ x, (u x - v x)) = 0 := by
    rw [Finset.sum_sub_distrib, hm, sub_self]
  have h := signed_iter_bound Q L hq hf (fun x => u x - v x) hd k
  rw [iter_sub Q u v k] at h
  change l1Gap (iter Q u k) (iter Q v k) ≤
    (1 - ∑ z, L z) ^ k * l1Gap u v at h
  refine ⟨h, ?_⟩
  unfold tvGap
  calc
    l1Gap (iter Q u k) (iter Q v k) / 2 ≤
        ((1 - ∑ z, L z) ^ k * l1Gap u v) / 2 :=
      div_le_div_of_nonneg_right h (by norm_num)
    _ = _ := by ring

theorem iter_fixed (Q : X → X → ℝ) (p : X → ℝ) (hfix : step Q p = p)
    (k : ℕ) : iter Q p k = p := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [iter, ih] using hfix

/-- Probability preservation and comparison to a stationary probability.
    The nonnegative common floor also supplies nonnegativity of Q. -/
theorem law_vs_stationary (Q : X → X → ℝ) (L : X → ℝ)
    (hq : ∀ x, (∑ z, Q x z) = 1)
    (hL : ∀ z, 0 ≤ L z) (hf : ∀ x z, L z ≤ Q x z)
    (u p : X → ℝ) (hu : IsProb u) (hp : IsProb p) (hfix : step Q p = p)
    (k : ℕ) :
    IsProb (iter Q u k) ∧
    (∑ z, (iter Q u k z - p z)) = 0 ∧
    l1Gap (iter Q u k) p ≤ (1 - ∑ z, L z) ^ k * l1Gap u p ∧
    tvGap (iter Q u k) p ≤ (1 - ∑ z, L z) ^ k * tvGap u p := by
  have hpr := iter_prob Q hq (fun x z => (hL z).trans (hf x z)) u hu k
  have hm : (∑ x, u x) = ∑ x, p x := hu.2.trans hp.2.symm
  have hb := pair_bounds Q L hq hf u p hm k
  rw [iter_fixed Q p hfix k] at hb
  refine ⟨hpr, ?_, hb⟩
  rw [Finset.sum_sub_distrib, hpr.2, hp.2, sub_self]

-- At time zero there is equality, even for a mass-one floor.
theorem tv_time_zero (Q : X → X → ℝ) (L u v : X → ℝ) :
    tvGap (iter Q u 0) (iter Q v 0) =
      (1 - ∑ z, L z) ^ (0 : ℕ) * tvGap u v := by
  simp only [iter, pow_zero, one_mul]

-- At every strictly positive time a mass-one floor gives actual equality
-- of the rows, not just a bound on their distances.
theorem full_floor_succ (Q : X → X → ℝ) (L : X → ℝ)
    (hq : ∀ x, (∑ z, Q x z) = 1) (hf : ∀ x z, L z ≤ Q x z)
    (hfull : (∑ z, L z) = 1)
    (u v : X → ℝ) (hm : (∑ x, u x) = ∑ x, v x) (k : ℕ) :
    iter Q u (k + 1) = iter Q v (k + 1) := by
  classical
  have hb := (pair_bounds Q L hq hf u v hm (k + 1)).1
  have hle : l1Gap (iter Q u (k + 1)) (iter Q v (k + 1)) ≤ 0 := by
    simpa only [hfull, sub_self, pow_succ, mul_zero, zero_mul] using hb
  funext z
  have hz : |iter Q u (k + 1) z - iter Q v (k + 1) z| ≤
      l1Gap (iter Q u (k + 1)) (iter Q v (k + 1)) := by
    unfold l1Gap
    exact Finset.single_le_sum
      (fun i _ => abs_nonneg (iter Q u (k + 1) i - iter Q v (k + 1) i))
      (Finset.mem_univ z)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (hz.trans hle) (abs_nonneg _)))

end TauCetiRows
```

**Why the hypotheses matter.** Writing \(\epsilon=\sum_z L(z)\), the induction needs \(1-\epsilon\ge 0\) to multiply its induction inequality. This follows by summing the floor inequality along **one** stochastic row; for an empty state type the floor sum is zero instead. Nonnegativity of \(L\) is not needed for that argument, but it ensures \(1-\epsilon\le 1\) in `law_vs_stationary`. Strict decay requires \(\epsilon>0\). Stationarity is an input fixed-point equation, not a conclusion inferred about an arbitrary reference law. No proof divides by \(1-\epsilon\): at \(\epsilon=1\) the factor is one at time zero and zero at every successor time.

**Sharpness check from the supplied example.** For `RBMStandardVisible.Q`, take the column minima \(L=(5/16,5/8)\). Then \(\epsilon=15/16\), and subtracting \(L\) from each row leaves exactly \((1/16)I_2\). Thus every zero-mass row \(d\) satisfies \(dQ=d/16\), as witnessed in row coordinates by `RBMStandardVisible.signed_step`. Induction gives equality in the \(k\)-step bound for every such difference. In particular, `RBMStandardVisible.point_mass_zero_check` gives initial TV \(2/3\) against `piRow` and one-step TV \(1/24=(1/16)(2/3)\), while the one-step **L1** gap is \(1/12\). This tests both the rate and the TV normalization; a ratio test alone cannot distinguish L1 from half-L1.