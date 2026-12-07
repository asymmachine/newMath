import Mathlib.Tactic

open scoped ENNReal Pointwise
open MeasureTheory

namespace ChainCovol

universe u
variable {G : Type u} [Group G]

inductive Tower {G : Type u} [Group G] (R : Subgroup G) :
    Subgroup G → Type u where
  | root : Tower R R
  | step (A B : Subgroup G) (prev : Tower R B)
      (inc : A ≤ B) (fin : A.IsFiniteRelIndex B) : Tower R A

structure Rules (D : Subgroup G → Prop) (v : Subgroup G → ℝ≥0∞) : Prop where
  lower : ∀ {A B : Subgroup G}, A ≤ B → D B → D A
  edge : ∀ {A B : Subgroup G}, D B → A ≤ B → A.IsFiniteRelIndex B →
    v A = (A.relIndex B : ℝ≥0∞) * v B

private theorem edgeComm {A B : Subgroup G} (i : A ≤ B)
    (f : A.IsFiniteRelIndex B) : A.Commensurable B := by
  have ht : B.subgroupOf A = ⊤ := by
    apply top_unique
    intro x _
    exact i x.property
  refine ⟨f, ⟨?_⟩⟩
  simp [Subgroup.relIndex, ht]

namespace Tower

variable {R A : Subgroup G}

noncomputable def wt (t : Tower R A) : ℕ :=
  match t with
  | .root => 1
  | .step C B prev _ _ => C.relIndex B * wt prev

theorem wt0 (t : Tower R A) : t.wt ≠ 0 := by
  induction t with
  | root => simp [wt]
  | step C B prev i f ih => exact mul_ne_zero f.relIndex_ne_zero ih

theorem leRoot (t : Tower R A) : A ≤ R := by
  induction t with
  | root => exact le_rfl
  | step C B prev i f ih => exact le_trans i ih

theorem lowerComm {S : Subgroup G} (t : Tower R A)
    (h : R.Commensurable S) : A.Commensurable S := by
  induction t with
  | root => exact h
  | step C B prev i f ih => exact (edgeComm i f).trans ih

theorem eval (t : Tower R A) {D : Subgroup G → Prop}
    {v : Subgroup G → ℝ≥0∞} (r : Rules D v) (hR : D R) :
    D A ∧ v A = (t.wt : ℝ≥0∞) * v R := by
  induction t with
  | root => exact ⟨hR, by simp [wt]⟩
  | step C B prev i f ih =>
    refine ⟨r.lower i ih.1, ?_⟩
    calc
      v C = (C.relIndex B : ℝ≥0∞) * v B := r.edge ih.1 i f
      _ = (C.relIndex B : ℝ≥0∞) * ((prev.wt : ℝ≥0∞) * v R) :=
        congrArg (fun y : ℝ≥0∞ => (C.relIndex B : ℝ≥0∞) * y) ih.2
      _ = _ := by simp only [wt, Nat.cast_mul, mul_assoc]

end Tower

theorem Rules.meetEq {D : Subgroup G → Prop} {v : Subgroup G → ℝ≥0∞}
    (r : Rules D v) {A B : Subgroup G} (ha : D A) (hb : D B)
    (c : A.Commensurable B) :
    (B.relIndex A : ℝ≥0∞) * v A = (A.relIndex B : ℝ≥0∞) * v B := by
  have fa : (A ⊓ B).IsFiniteRelIndex A :=
    ⟨by rw [Subgroup.inf_relIndex_left]; exact c.right.relIndex_ne_zero⟩
  have fb : (A ⊓ B).IsFiniteRelIndex B :=
    ⟨by rw [Subgroup.inf_relIndex_right]; exact c.left.relIndex_ne_zero⟩
  have ea := r.edge ha (show A ⊓ B ≤ A from inf_le_left) fa
  have eb := r.edge hb (show A ⊓ B ≤ B from inf_le_right) fb
  simpa only [Subgroup.inf_relIndex_left, Subgroup.inf_relIndex_right]
    using ea.symm.trans eb

private theorem cast0 {n : ℕ} (h : n ≠ 0) : (n : ℝ≥0∞) ≠ 0 := by
  exact_mod_cast h

private theorem cancelR {a b x : ℝ≥0∞} (x0 : x ≠ 0) (xt : x ≠ ⊤)
    (e : a * x = b * x) : a = b := by
  have k := congrArg (fun y : ℝ≥0∞ => y * x⁻¹) e
  simpa only [mul_assoc, ENNReal.mul_inv_cancel x0 xt, mul_one] using k

private theorem fractions {a b c d : ℝ≥0∞}
    (b0 : b ≠ 0) (bt : b ≠ ⊤) (d0 : d ≠ 0) (dt : d ≠ ⊤)
    (e : a * d = c * b) : a / b = c / d := by
  calc
    a / b = (a * b⁻¹) * (d * d⁻¹) := by
      simp only [div_eq_mul_inv, ENNReal.mul_inv_cancel d0 dt, mul_one]
    _ = (a * d) * (b⁻¹ * d⁻¹) := by ac_rfl
    _ = (c * b) * (b⁻¹ * d⁻¹) := by rw [e]
    _ = (c * d⁻¹) * (b * b⁻¹) := by ac_rfl
    _ = c / d := by
      simp only [div_eq_mul_inv, ENNReal.mul_inv_cancel b0 bt, mul_one]

abbrev conjSub (g : G) (A : Subgroup G) : Subgroup G :=
  ConjAct.toConjAct g • A

private theorem conjMono (g : G) {A B : Subgroup G} (i : A ≤ B) :
    conjSub g A ≤ conjSub g B := by
  rintro x ⟨a, ha, rfl⟩
  exact ⟨a, i ha, rfl⟩

structure Report (v : Subgroup G → ℝ≥0∞) (A L : Subgroup G)
    (p q : ℕ) : Prop where
  comm : A.Commensurable L
  degrees : L.relIndex A * p = A.relIndex L * q
  towerRatio : v A / v L = (p : ℝ≥0∞) / (q : ℝ≥0∞)
  meetRatio : v A / v L = (A.relIndex L : ℝ≥0∞) / (L.relIndex A : ℝ≥0∞)

theorem moved {D : Subgroup G → Prop} {v : Subgroup G → ℝ≥0∞}
    (r : Rules D v) (g : G)
    (good : ∀ {Y : Subgroup G}, D Y → D (conjSub g Y))
    (cv : ∀ {Y : Subgroup G}, D Y → v (conjSub g Y) = v Y)
    (detect : ∀ {X Y : Subgroup G}, D Y → X ≤ Y → v Y ≠ 0 →
      v X ≠ ⊤ → X.IsFiniteRelIndex Y)
    {R A B : Subgroup G} (t : Tower R A) (u : Tower R B)
    (c : R.Commensurable (conjSub g R)) (hR : D R)
    (z : v R ≠ 0) (nt : v R ≠ ⊤) :
    Report v A (conjSub g B) t.wt u.wt := by
  let S := conjSub g R
  let L := conjSub g B
  obtain ⟨hA, eA⟩ := t.eval r hR
  obtain ⟨hB, eB⟩ := u.eval r hR
  have eL : v L = (u.wt : ℝ≥0∞) * v R := (cv hB).trans eB
  have eS : v S = v R := cv hR
  have s0 : v S ≠ 0 := fun h => z (eS.symm.trans h)
  have l0 : v L ≠ 0 := by
    rw [eL]
    exact mul_ne_zero (cast0 u.wt0) z
  have lt' : v L ≠ ⊤ := by simp [eL, ENNReal.mul_eq_top, nt]
  have i : L ≤ S := conjMono g u.leRoot
  have f : L.IsFiniteRelIndex S := detect (good hR) i s0 lt'
  have cas : A.Commensurable S := t.lowerComm c
  have cal : A.Commensurable L := cas.trans (edgeComm i f).symm
  have cross := r.meetEq hA (good hB) cal
  have prod :
      ((L.relIndex A * t.wt : ℕ) : ℝ≥0∞) * v R =
      ((A.relIndex L * u.wt : ℕ) : ℝ≥0∞) * v R := by
    simpa only [eA, eL, Nat.cast_mul, mul_assoc] using cross
  refine ⟨cal, ?_, ?_, ?_⟩
  · have h := cancelR z nt prod
    exact_mod_cast h
  · apply fractions l0 lt' (cast0 u.wt0) (by simp)
    rw [eA, eL]
    ac_rfl
  · apply fractions l0 lt' (cast0 cal.right.relIndex_ne_zero) (by simp)
    exact (mul_comm _ _).trans cross

-- This applies to the two evaluations in Tower.eval WITHOUT cancellation.
theorem singularRatio {x : ℝ≥0∞} (p q : ℕ) (hp : p ≠ 0) (hq : q ≠ 0)
    (hx : x = 0 ∨ x = ⊤) :
    ((p : ℝ≥0∞) * x) / ((q : ℝ≥0∞) * x) = 0 := by
  rcases hx with h | h
  · simp [h, div_eq_mul_inv]
  · rw [h, ENNReal.mul_top (cast0 hp), ENNReal.mul_top (cast0 hq)]
    simp [div_eq_mul_inv]

-- The natural-valued index loses the infinite cardinal.
example {A B : Subgroup G} [Infinite (B ⧸ A.subgroupOf B)] :
    A.relIndex B = 0 := by
  change Nat.card (B ⧸ A.subgroupOf B) = 0
  simp

example : (⊥ : Subgroup (Multiplicative ℤ)).index = 0 := by
  calc
    _ = Nat.card (Multiplicative ℤ) := by exact?
    _ = 0 := by simp

example : (⊤ : ℝ≥0∞) * 1 ≠ (0 : ℝ≥0∞) * 1 := by simp

example (H X : Type*) [Group H] [Countable H] [MulAction H X]
    [MeasurableSpace X] [MeasurableConstSMul H X] :
    covolume H X (0 : Measure X) = 0 := by
  classical
  by_cases h : HasFundamentalDomain H X (0 : Measure X) <;>
    simp [covolume, h]

end ChainCovol
