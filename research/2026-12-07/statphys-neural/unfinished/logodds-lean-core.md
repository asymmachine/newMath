The file below isolates a single weight \(W_{ij}\) from four **full joint configuration** masses. The algebra distinguishes two steps: the multiplicative identity holds for any common divisor `z`, even zero in Lean’s totalized division; recovering the odds ratio requires a nonzero off-diagonal product. For the RBM, `partition_pos` proves the required positivity rather than assuming it.

The source references are `TauCeti.RestrictedBoltzmannMachine.energy_def` for the energy and `TauCeti.RestrictedBoltzmannMachine.jointLaw_real_singleton` for the normalized mass. This standalone file defines those quantities directly, keeps the weight coordinate `Sum.inl (i, j)` with the visible index second, and does not depend on a Tau Ceti checkout. It targets Lean 4.33.1 with matching Mathlib; no compilation log is available.

```lean
import Mathlib

open scoped BigOperators

noncomputable section

namespace RBMRectangleCore

/-! Common-normalizer and positive-table algebra. -/

/-- Mass for a negative energy `s` and a common normalizer `z`. -/
def mass (z s : ℝ) : ℝ := Real.exp s / z

theorem mass_pos {z : ℝ} (hz : 0 < z) (s : ℝ) : 0 < mass z s :=
  div_pos (Real.exp_pos s) hz

/-- Multiplicative identity before cancellation. -/
theorem exp_cross (w b c z : ℝ) :
    mass z (w + b + c) * mass z 0 =
      Real.exp w * (mass z b * mass z c) := by
  simp only [mass, Real.exp_add, Real.exp_zero, div_eq_mul_inv] <;> ring

theorem cancel_of_cross {n q r : ℝ} (hq : q ≠ 0) (hc : n = r * q) :
    n / q = r := by
  rw [hc] <;> field_simp [hq]

/-- Only the two denominator cells need positivity hypotheses. -/
theorem table_odds {p11 p00 p10 p01 w : ℝ}
    (h10 : 0 < p10) (h01 : 0 < p01)
    (hc : p11 * p00 = Real.exp w * (p10 * p01)) :
    (p11 * p00) / (p10 * p01) = Real.exp w :=
  cancel_of_cross (ne_of_gt (mul_pos h10 h01)) hc

theorem table_flat_iff {p11 p00 p10 p01 w : ℝ}
    (h10 : 0 < p10) (h01 : 0 < p01)
    (hc : p11 * p00 = Real.exp w * (p10 * p01)) :
    p11 * p00 = p10 * p01 ↔ w = 0 := by
  constructor
  · intro hf
    have hr := table_odds h10 h01 hc
    rw [hf, div_self (ne_of_gt (mul_pos h10 h01))] at hr
    apply Real.exp_strictMono.injective
    simpa only [Real.exp_zero] using hr.symm
  · intro hw
    simpa only [hw, Real.exp_zero, one_mul] using hc

theorem exp_odds (w b c : ℝ) {z : ℝ} (hz : 0 < z) :
    (mass z (w + b + c) * mass z 0) / (mass z b * mass z c) =
      Real.exp w :=
  table_odds (mass_pos hz b) (mass_pos hz c) (exp_cross w b c z)

theorem exp_flat_iff (w b c : ℝ) {z : ℝ} (hz : 0 < z) :
    mass z (w + b + c) * mass z 0 = mass z b * mass z c ↔ w = 0 :=
  table_flat_iff (mass_pos hz b) (mass_pos hz c) (exp_cross w b c z)

/-! Finite Boolean configurations and singleton selection. -/

def allOff (α : Type*) : α → Bool := fun _ => false

def oneHot {α : Type*} [DecidableEq α] (t : α) : α → Bool :=
  fun s => if s = t then true else false

def bit (x : Bool) : ℝ := if x then 1 else 0

def weighted {α : Type*} [Fintype α] (a : α → ℝ) (x : α → Bool) : ℝ :=
  ∑ s, a s * bit (x s)

@[simp] theorem weighted_allOff {α : Type*} [Fintype α] (a : α → ℝ) :
    weighted a (allOff α) = 0 := by
  simp [weighted, allOff, bit]

@[simp] theorem weighted_oneHot {α : Type*} [Fintype α] [DecidableEq α]
    (a : α → ℝ) (t : α) :
    weighted a (oneHot t) = a t := by
  unfold weighted
  calc
    (∑ s, a s * bit (oneHot t s)) = a t * bit (oneHot t t) := by
      apply Finset.sum_eq_single t
      · intro s _ hst
        simp [oneHot, hst, bit]
      · simp
    _ = a t := by simp [oneHot, bit]

/-! `V` indexes visible units; `H` indexes hidden units. -/

abbrev Params (V H : Type*) := ((H × V) ⊕ (V ⊕ H)) → ℝ

variable {V H : Type*} [Fintype V] [Fintype H]

/-- The interaction sums over visible indices inside each hidden row.
The other two terms are the visible and hidden bias sums. -/
def energy (θ : Params V H) (v : V → Bool) (h : H → Bool) : ℝ :=
  -(weighted (fun i => weighted (fun j => θ (Sum.inl (i, j))) v) h
    + weighted (fun j => θ (Sum.inr (Sum.inl j))) v
    + weighted (fun i => θ (Sum.inr (Sum.inr i))) h)

/- These four theorems are for the energy itself, not its negative. -/

theorem energy00 (θ : Params V H) :
    energy θ (allOff V) (allOff H) = 0 := by
  simp [energy]

theorem energy10 [DecidableEq V] (θ : Params V H) (j : V) :
    energy θ (oneHot j) (allOff H) = -(θ (Sum.inr (Sum.inl j))) := by
  simp [energy]

theorem energy01 [DecidableEq H] (θ : Params V H) (i : H) :
    energy θ (allOff V) (oneHot i) = -(θ (Sum.inr (Sum.inr i))) := by
  simp [energy]

theorem energy11 [DecidableEq V] [DecidableEq H]
    (θ : Params V H) (i : H) (j : V) :
    energy θ (oneHot j) (oneHot i) =
      -(θ (Sum.inl (i, j)) + θ (Sum.inr (Sum.inl j)) +
        θ (Sum.inr (Sum.inr i))) := by
  simp [energy]

/-- Sum over configurations, not over unit indices. -/
def partition (θ : Params V H) : ℝ := by
  classical
  exact ∑ v : V → Bool, ∑ h : H → Bool, Real.exp (-energy θ v h)

theorem partition_pos (θ : Params V H) : 0 < partition θ := by
  classical
  unfold partition
  refine Finset.sum_pos (fun v _ => ?_) Finset.univ_nonempty
  exact Finset.sum_pos (fun h _ => Real.exp_pos _) Finset.univ_nonempty

def jointMass (θ : Params V H) (v : V → Bool) (h : H → Bool) : ℝ :=
  mass (partition θ) (-energy θ v h)

theorem jointMass_pos (θ : Params V H) (v : V → Bool) (h : H → Bool) :
    0 < jointMass θ v h :=
  mass_pos (partition_pos θ) (-energy θ v h)

section Corners

variable [DecidableEq V] [DecidableEq H]

theorem joint_cross (θ : Params V H) (i : H) (j : V) :
    jointMass θ (oneHot j) (oneHot i) * jointMass θ (allOff V) (allOff H) =
      Real.exp (θ (Sum.inl (i, j))) *
        (jointMass θ (oneHot j) (allOff H) *
         jointMass θ (allOff V) (oneHot i)) := by
  simpa only [jointMass, energy11, energy00, energy10, energy01,
    neg_neg, neg_zero] using
    (exp_cross (θ (Sum.inl (i, j))) (θ (Sum.inr (Sum.inl j)))
      (θ (Sum.inr (Sum.inr i))) (partition θ))

theorem joint_odds (θ : Params V H) (i : H) (j : V) :
    (jointMass θ (oneHot j) (oneHot i) * jointMass θ (allOff V) (allOff H)) /
      (jointMass θ (oneHot j) (allOff H) * jointMass θ (allOff V) (oneHot i)) =
        Real.exp (θ (Sum.inl (i, j))) :=
  table_odds (jointMass_pos θ (oneHot j) (allOff H))
    (jointMass_pos θ (allOff V) (oneHot i)) (joint_cross θ i j)

theorem joint_flat_iff (θ : Params V H) (i : H) (j : V) :
    jointMass θ (oneHot j) (oneHot i) * jointMass θ (allOff V) (allOff H) =
      jointMass θ (oneHot j) (allOff H) * jointMass θ (allOff V) (oneHot i) ↔
        θ (Sum.inl (i, j)) = 0 :=
  table_flat_iff (jointMass_pos θ (oneHot j) (allOff H))
    (jointMass_pos θ (allOff V) (oneHot i)) (joint_cross θ i j)

/-- Equality of full joint tables identifies each labelled weight,
without assuming that either bias vector is known. -/
theorem weight_eq_of_jointMass_eq (θ η : Params V H)
    (hm : ∀ v h, jointMass θ v h = jointMass η v h) (i : H) (j : V) :
    θ (Sum.inl (i, j)) = η (Sum.inl (i, j)) := by
  apply Real.exp_strictMono.injective
  have hr := joint_odds θ i j
  simp only [hm] at hr
  exact hr.symm.trans (joint_odds η i j)

end Corners

end RBMRectangleCore
```

`weight_eq_of_jointMass_eq` uses `hm` only at the four corners for the requested \(i,j\). There is no nonempty-index hypothesis: even when a layer has no units, it has an all-off configuration, so its configuration sum is nonempty.

The full-configuration restriction cannot be dropped. In the source’s two-by-two example with zero biases, \(W_{11}=0\), and the other weights \(\log 2\), summing out \(v_2,h_2\) gives the unnormalized marginal cells \(5,8,8,13\). Their odds ratio is \(65/64\), not \(\exp(W_{11})=1\). The Lean result fixes the other units off; it does not sum them out.