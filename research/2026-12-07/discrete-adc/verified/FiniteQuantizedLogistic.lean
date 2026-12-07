import Mathlib.Tactic

/-!
Woomou: finite quantized logistic dynamics.

`rawCode` is in units of one grid spacing, so the quantizer clamps to
[0,N], not [0,1]. All model arithmetic is rational. For N = 0 the
state space is a singleton; Lean's rational division by zero gives
decoded level zero.

The finite orbit argument uses `Fintype.card_le_of_injective`.
It does not use any properties specific to the logistic update.
-/

namespace WoomouBifADC

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-! ### Exact quantizer -/

def clampCode (N : ℕ) (z : ℚ) : ℚ :=
  min (N : ℚ) (max 0 z)

theorem clampCode_bounds (N : ℕ) (z : ℚ) :
    0 ≤ clampCode N z ∧ clampCode N z ≤ (N : ℚ) := by
  unfold clampCode
  constructor
  · exact le_min (by positivity) (le_max_left _ _)
  · exact min_le_left _ _

/-- Applied *after* clamping, hence to a nonnegative rational. -/
def halfUp (z : ℚ) : ℕ :=
  Nat.floor (z + 1 / 2)

theorem halfUp_clamp_le (N : ℕ) (z : ℚ) :
    halfUp (clampCode N z) ≤ N := by
  obtain ⟨hlo, hhi⟩ := clampCode_bounds N z
  have ha : 0 ≤ clampCode N z + 1 / 2 := by linarith
  have hf : (halfUp (clampCode N z) : ℚ) ≤ clampCode N z + 1 / 2 :=
    Nat.floor_le ha
  by_contra hn
  have hbad : N + 1 ≤ halfUp (clampCode N z) := by omega
  have hq : ((N + 1 : ℕ) : ℚ) ≤ (halfUp (clampCode N z) : ℚ) := by
    exact_mod_cast hbad
  rw [Nat.cast_add, Nat.cast_one] at hq
  linarith only [hhi, hf, hq]

/-- There is no modulo reduction or unproved range check here. -/
def quantize (N : ℕ) (z : ℚ) : Fin (N + 1) :=
  ⟨halfUp (clampCode N z), Nat.lt_succ_of_le (halfUp_clamp_le N z)⟩

/-! ### Logistic update on grid codes -/

def level (N : ℕ) (i : Fin (N + 1)) : ℚ :=
  (i.val : ℚ) / (N : ℚ)

theorem level_bounds (N : ℕ) (i : Fin (N + 1)) :
    0 ≤ level N i ∧ level N i ≤ 1 := by
  by_cases hz : N = 0
  · subst N
    norm_num [level]
  · have hn : 0 < N := Nat.pos_of_ne_zero hz
    have hq : 0 < (N : ℚ) := by exact_mod_cast hn
    have hi : i.val ≤ N := Nat.le_of_lt_succ i.isLt
    have hiq : (i.val : ℚ) ≤ (N : ℚ) := by exact_mod_cast hi
    unfold level
    constructor
    · exact div_nonneg (by positivity) hq.le
    · apply (div_le_iff₀ hq).2
      simpa only [one_mul] using hiq

def logistic (r x : ℚ) : ℚ :=
  r * x * (1 - x)

theorem logistic_bounds (r x : ℚ)
    (hr0 : 0 ≤ r) (hr4 : r ≤ 4) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ logistic r x ∧ logistic r x ≤ 1 := by
  have hc : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  constructor
  · exact mul_nonneg (mul_nonneg hr0 hx0) hc
  · calc
      logistic r x = r * (x * (1 - x)) := mul_assoc _ _ _
      _ ≤ 4 * (x * (1 - x)) :=
        mul_le_mul_of_nonneg_right hr4 (mul_nonneg hx0 hc)
      _ ≤ 1 := by nlinarith only [sq_nonneg (2 * x - 1)]

def rawCode (N : ℕ) (r : ℚ) (i : Fin (N + 1)) : ℚ :=
  (N : ℚ) * logistic r (level N i)

def gridStep (N : ℕ) (r : ℚ) (i : Fin (N + 1)) : Fin (N + 1) :=
  quantize N (rawCode N r i)

theorem rawCode_bounds (N : ℕ) (r : ℚ) (hr0 : 0 ≤ r) (hr4 : r ≤ 4)
    (i : Fin (N + 1)) :
    0 ≤ rawCode N r i ∧ rawCode N r i ≤ (N : ℚ) := by
  obtain ⟨hx0, hx1⟩ := level_bounds N i
  obtain ⟨hl, hu⟩ := logistic_bounds r (level N i) hr0 hr4 hx0 hx1
  have hn : (0 : ℚ) ≤ (N : ℚ) := by positivity
  constructor
  · exact mul_nonneg hn hl
  · simpa only [rawCode, mul_one] using (mul_le_mul_of_nonneg_left hu hn)

/-- On admissible parameters the explicit clamp is inactive. -/
theorem gridStep_val (N : ℕ) (r : ℚ) (hr0 : 0 ≤ r) (hr4 : r ≤ 4)
    (i : Fin (N + 1)) :
    (gridStep N r i).val = Nat.floor (rawCode N r i + 1 / 2) := by
  obtain ⟨hl, hu⟩ := rawCode_bounds N r hr0 hr4 i
  have hc : clampCode N (rawCode N r i) = rawCode N r i := by
    unfold clampCode
    rw [max_eq_right hl, min_eq_right hu]
  change halfUp (clampCode N (rawCode N r i)) = halfUp (rawCode N r i)
  exact congrArg halfUp hc

/-! ### Finite orbit bound -/

def orbit {α : Type*} (f : α → α) (x : α) : ℕ → α
  | 0 => x
  | n + 1 => f (orbit f x n)

theorem orbit_add {α : Type*} (f : α → α) (x : α) (a b : ℕ) :
    orbit f x (a + b) = orbit f (orbit f x a) b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg f ih

/-- Positivity of the period is imposed separately by the orbit theorem. -/
def PeriodFrom {α : Type*} (f : α → α) (x : α) (m p : ℕ) : Prop :=
  ∀ n : ℕ, m ≤ n → orbit f x (n + p) = orbit f x n

theorem periodFrom_of_return {α : Type*} (f : α → α) (x : α)
    (m p : ℕ) (h : orbit f x (m + p) = orbit f x m) :
    PeriodFrom f x m p := by
  intro n hn
  have hnp : n + p = (m + p) + (n - m) := by omega
  have hmn : m + (n - m) = n := by omega
  calc
    orbit f x (n + p) = orbit f x ((m + p) + (n - m)) :=
      congrArg (orbit f x) hnp
    _ = orbit f (orbit f x (m + p)) (n - m) := orbit_add f x _ _
    _ = orbit f (orbit f x m) (n - m) :=
      congrArg (fun y => orbit f y (n - m)) h
    _ = orbit f x (m + (n - m)) := (orbit_add f x _ _).symm
    _ = orbit f x n := congrArg (orbit f x) hmn

private theorem ascending_collision {α : Type*} [Fintype α]
    (g : Fin (Fintype.card α + 1) → α) :
    ∃ i j : Fin (Fintype.card α + 1), i < j ∧ g i = g j := by
  classical
  apply Classical.byContradiction
  intro h
  have hinj : Function.Injective g := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | he | hgt
    · exact False.elim (h ⟨i, j, hlt, hij⟩)
    · exact he
    · exact False.elim (h ⟨j, i, hgt, hij.symm⟩)
  have hcard := Fintype.card_le_of_injective g hinj
  simp only [Fintype.card_fin] at hcard
  omega

theorem finite_orbit_bound {α : Type*} [Fintype α] (f : α → α) (x : α) :
    ∃ m p : ℕ, 0 < p ∧ m + p ≤ Fintype.card α ∧ PeriodFrom f x m p := by
  let g : Fin (Fintype.card α + 1) → α := fun i => orbit f x i.val
  obtain ⟨i, j, hij, he⟩ := ascending_collision g
  have hij' : i.val < j.val := hij
  have hj : j.val < Fintype.card α + 1 := j.isLt
  have hend : orbit f x j.val = orbit f x i.val := he.symm
  have hd : i.val + (j.val - i.val) = j.val := by omega
  refine ⟨i.val, j.val - i.val, by omega, by omega, ?_⟩
  apply periodFrom_of_return
  simpa only [hd] using hend

/-- The exact step formula and the preperiod-plus-period bound. -/
theorem grid_dynamics (N : ℕ) (r : ℚ) (hr0 : 0 ≤ r) (hr4 : r ≤ 4)
    (x : Fin (N + 1)) :
    (∀ i : Fin (N + 1),
      (gridStep N r i).val = Nat.floor (rawCode N r i + 1 / 2)) ∧
    (∃ m p : ℕ, 0 < p ∧ m + p ≤ N + 1 ∧ PeriodFrom (gridStep N r) x m p) := by
  constructor
  · exact gridStep_val N r hr0 hr4
  · simpa only [Fintype.card_fin] using (finite_orbit_bound (gridStep N r) x)

/-! ### Exact cycle certificate, N = 16 and r = 7/2 -/

def step16 : Fin 17 → Fin 17 := gridStep 16 (7 / 2)

theorem inputs16 :
    0 ≤ (7 / 2 : ℚ) ∧ (7 / 2 : ℚ) ≤ 4 ∧
    rawCode 16 (7 / 2) 4 = 21 / 2 ∧
    rawCode 16 (7 / 2) 11 = 385 / 32 ∧
    rawCode 16 (7 / 2) 12 = 21 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | decide
    | norm_num [rawCode, logistic, level]

theorem edges16 : step16 4 = 11 ∧ step16 11 = 12 ∧ step16 12 = 11 := by
  obtain ⟨_, _, h4, h11, h12⟩ := inputs16
  change quantize 16 (rawCode 16 (7 / 2) 4) = 11 ∧
    quantize 16 (rawCode 16 (7 / 2) 11) = 12 ∧
    quantize 16 (rawCode 16 (7 / 2) 12) = 11
  rw [h4, h11, h12]
  have hf : ⌊(401/32 : ℚ)⌋₊=12 :=
    (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  all_goals
    apply Fin.ext
    norm_num [quantize, halfUp, clampCode, min_def, max_def, hf]

theorem certificate16 :
    orbit step16 4 0 = 4 ∧
    orbit step16 4 1 = 11 ∧
    orbit step16 4 2 = 12 ∧
    PeriodFrom step16 4 1 2 ∧
    (∀ p : ℕ, 0 < p → ¬ PeriodFrom step16 4 0 p) ∧
    (∀ m : ℕ, ¬ PeriodFrom step16 4 m 1) := by
  obtain ⟨h4, h11, h12⟩ := edges16
  have h1 : orbit step16 4 1 = 11 := h4
  have h2 : orbit step16 4 2 = 12 := (congrArg step16 h1).trans h11
  have h3 : orbit step16 4 3 = 11 := (congrArg step16 h2).trans h12
  have hin : ∀ k : ℕ,
      orbit step16 4 (k + 1) = 11 ∨ orbit step16 4 (k + 1) = 12 := by
    intro k
    induction k with
    | zero => exact Or.inl h1
    | succ k ih =>
      rcases ih with hh | hh
      · exact Or.inr ((congrArg step16 hh).trans h11)
      · exact Or.inl ((congrArg step16 hh).trans h12)
  refine ⟨rfl, h1, h2, periodFrom_of_return step16 4 1 2 (h3.trans h1.symm),
    ?_, ?_⟩
  · intro p hp h
    have hret : orbit step16 4 p = 4 := by
      simpa only [Nat.zero_add, orbit, Function.iterate_zero, id_eq] using (h 0 (Nat.le_refl 0))
    cases p with
    | zero => omega
    | succ k =>
      rcases hin k with hh | hh
      · have hne : (11 : Fin 17) ≠ 4 := by decide
        exact hne (hh.symm.trans hret)
      · have hne : (12 : Fin 17) ≠ 4 := by decide
        exact hne (hh.symm.trans hret)
  · intro m h
    have e : step16 (orbit step16 4 (m + 1)) = orbit step16 4 (m + 1) :=
      h (m + 1) (by omega)
    rcases hin m with hh | hh
    · have hbad : (12 : Fin 17) = 11 := by simpa only [hh, h11] using e
      have hne : (12 : Fin 17) ≠ 11 := by decide
      exact hne hbad
    · have hbad : (11 : Fin 17) = 12 := by simpa only [hh, h12] using e
      have hne : (11 : Fin 17) ≠ 12 := by decide
      exact hne hbad

end

end WoomouBifADC

#print axioms WoomouBifADC.halfUp_clamp_le
#print axioms WoomouBifADC.rawCode_bounds
#print axioms WoomouBifADC.gridStep_val
#print axioms WoomouBifADC.finite_orbit_bound
#print axioms WoomouBifADC.grid_dynamics
#print axioms WoomouBifADC.inputs16
#print axioms WoomouBifADC.edges16
#print axioms WoomouBifADC.certificate16
