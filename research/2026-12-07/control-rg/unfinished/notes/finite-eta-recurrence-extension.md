```lean
/-!
Append after the certificate source. This takes the finite-row route and needs
no derivative import. `EtaTable.table_spec` certifies *every* entry of one
computed row, not just its last entry.

The optional `etaRows%` elaborator supplies intermediate rows as integer
literals. It supplies no proofs: the kernel checks each transition against the
preceding literal row, so checking row 100 does not require recursively
expanding 100 nested row updates inside each lookup.

I don't have a Lean runner or external API client in this session; the code
below is not a report of a completed build.
-/

namespace LeanMathContribution.EtaTable

/-- Lookup with zero outside the stored row. -/
def readAt : List ℤ → ℕ → ℤ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => readAt xs i

private def delay : ℕ → List ℤ → List ℤ
  | 0, xs => xs
  | e + 1, xs => 0 :: delay e xs

private theorem length_delay (e : ℕ) (xs : List ℤ) :
    (delay e xs).length = e + xs.length := by
  induction e with
  | zero => simp [delay]
  | succ e ih => simp [delay, ih, Nat.succ_add]

private theorem read_delay (e : ℕ) (xs : List ℤ) (i : ℕ) :
    readAt (delay e xs) i =
      if e ≤ i then readAt xs (i - e) else 0 := by
  induction e generalizing i with
  | zero => simp [delay]
  | succ e ih =>
    cases i with
    | zero => simp [delay, readAt]
    | succ i =>
      change readAt (delay e xs) i =
        if e.succ ≤ i.succ then readAt xs (i.succ - e.succ) else 0
      simpa only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub] using ih i

/-- Subtract the second row from the first, retaining the first row's width. -/
private def diffRow : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x - y) :: diffRow xs ys

private theorem length_diffRow (xs ys : List ℤ) :
    (diffRow xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys <;> simp [diffRow, ih]

private theorem read_diffRow (xs ys : List ℤ) (i : ℕ) (hi : i < xs.length) :
    readAt (diffRow xs ys) i = readAt xs i - readAt ys i := by
  induction xs generalizing ys i with
  | nil => simp at hi
  | cons x xs ih =>
    cases ys with
    | nil => simp [diffRow, readAt]
    | cons y ys =>
      cases i with
      | zero => rfl
      | succ i => exact ih ys i (by simpa using hi)

/-- Multiply a truncated coefficient row by `1 - X^e`. In particular, no
padding of length `11 * e` is allocated if the entire shift is out of range. -/
def subShift (e : ℕ) (xs : List ℤ) : List ℤ :=
  if xs.length ≤ e then xs else diffRow xs (delay e xs)

private theorem length_subShift (e : ℕ) (xs : List ℤ) :
    (subShift e xs).length = xs.length := by
  by_cases h : xs.length ≤ e <;> simp [subShift, h, length_diffRow]

private theorem read_subShift (e : ℕ) (xs : List ℤ) (i : ℕ)
    (hi : i < xs.length) :
    readAt (subShift e xs) i =
      if e ≤ i then readAt xs i - readAt xs (i - e) else readAt xs i := by
  by_cases hskip : xs.length ≤ e
  · simp only [subShift, if_pos hskip, if_neg (show ¬ e ≤ i by omega)]
  · rw [subShift, if_neg hskip, read_diffRow _ _ _ hi, read_delay]
    by_cases h : e ≤ i <;> simp [h]

private def Fits (xs : List ℤ) (P : PowerSeries ℤ) : Prop :=
  ∀ i, i < xs.length → readAt xs i = PowerSeries.coeff i P

/-- The only power-series multiplication rule needed by the evaluator. -/
private theorem subShift_fits (e : ℕ) {xs : List ℤ} {P : PowerSeries ℤ}
    (h : Fits xs P) :
    Fits (subShift e xs) (P * (1 - (PowerSeries.X : PowerSeries ℤ) ^ e)) := by
  intro i hi
  rw [length_subShift] at hi
  have hj : i - e < xs.length := by omega
  rw [read_subShift e xs i hi, mul_sub, mul_one, map_sub,
    PowerSeries.coeff_mul_X_pow']
  by_cases he : e ≤ i <;> simp [he, h i hi, h (i - e) hj]

/-- One stage, indexed by the *positive exponent*, not by the prefix index. -/
def etaStage (e : ℕ) (xs : List ℤ) : List ℤ :=
  subShift (11 * e) (subShift (11 * e) (subShift e (subShift e xs)))

private theorem length_etaStage (e : ℕ) (xs : List ℤ) :
    (etaStage e xs).length = xs.length := by
  simp only [etaStage, length_subShift]

private theorem etaStage_fits (k : ℕ) (xs : List ℤ)
    (h : Fits xs (etaPref k)) :
    Fits (etaStage (k + 1) xs) (etaPref (k + 1)) := by
  have hp : etaPref (k + 1) = etaPref k * etaFac k := by
    simp only [etaPref, Finset.prod_range_succ]
  rw [hp]
  simpa only [etaStage, etaFac, pow_two, ← mul_assoc] using
    (subShift_fits (11 * (k + 1))
      (subShift_fits (11 * (k + 1))
        (subShift_fits (k + 1) (subShift_fits (k + 1) h))))

/-- Degrees `0,...,cap` of the empty product. -/
def seed (cap : ℕ) : List ℤ := 1 :: delay cap []

private theorem length_seed (cap : ℕ) : (seed cap).length = cap + 1 := by
  simp [seed, length_delay]

private theorem seed_fits (cap : ℕ) : Fits (seed cap) (etaPref 0) := by
  intro i _
  cases i with
  | zero => simp [seed, readAt, etaPref, PowerSeries.coeff_one]
  | succ i =>
    change readAt (delay cap []) i = PowerSeries.coeff (i + 1) (etaPref 0)
    simp [read_delay, readAt, etaPref, PowerSeries.coeff_one]

/-- Apply `n` successive stages, starting at exponent `e`. -/
def runRows : ℕ → ℕ → List ℤ → List ℤ
  | 0, _, xs => xs
  | n + 1, e, xs => runRows n (e + 1) (etaStage e xs)

private theorem length_runRows (n e : ℕ) (xs : List ℤ) :
    (runRows n e xs).length = xs.length := by
  induction n generalizing e xs with
  | zero => rfl
  | succ n ih => simp only [runRows, ih, length_etaStage]

private theorem runRows_fits (n k : ℕ) (xs : List ℤ)
    (h : Fits xs (etaPref k)) :
    Fits (runRows n (k + 1) xs) (etaPref (k + n)) := by
  induction n generalizing k xs with
  | zero => exact h
  | succ n ih =>
    change Fits (runRows n ((k + 1) + 1) (etaStage (k + 1) xs))
      (etaPref (k + (n + 1)))
    rw [show k + (n + 1) = (k + 1) + n by omega]
    exact ih (k + 1) (etaStage (k + 1) xs) (etaStage_fits k xs h)

/-- A single table for original indices `1,...,cap+1`. Building it takes
`cap` stages of a constant number of linear row traversals each. -/
def table (cap : ℕ) : List ℤ := runRows cap 1 (seed cap)

theorem table_length (cap : ℕ) : (table cap).length = cap + 1 := by
  simp only [table, length_runRows, length_seed]

theorem table_spec {i cap : ℕ} (hi : i ≤ cap) :
    originalA006571 (i + 1) = readAt (table cap) i := by
  have hf : Fits (table cap) (etaPref cap) := by
    simpa only [table, Nat.zero_add] using
      (runRows_fits cap 0 (seed cap) (seed_fits cap))
  have hin : i < (table cap).length := by
    rw [table_length]
    omega
  calc
    originalA006571 (i + 1) = a006571 (i + 1) := originalA006571_eq _
    _ = PowerSeries.coeff i etaBody := a006571_succ_body i
    _ = PowerSeries.coeff i (etaPref cap) := coeff_etaBody i cap hi
    _ = readAt (table cap) i := (hf i hin).symm

/-- Total, computable replacement, including the exceptional original index `0`. -/
def coefficient : ℕ → ℤ
  | 0 => 0
  | i + 1 => readAt (table i) i

theorem original_eq_coefficient (m : ℕ) : originalA006571 m = coefficient m := by
  cases m with
  | zero => simp [originalA006571, coefficient]
  | succ i => exact table_spec (le_refl i)

/-! Optional certificate interface for closed numerical goals. -/

/-- Check exactly `n` supplied rows; reject both missing and extra rows.
Only one stage is computed between comparisons to supplied literals. -/
def checkRows (i : ℕ) (v : ℤ) :
    ℕ → ℕ → List ℤ → List (List ℤ) → Bool
  | 0, _, xs, [] => decide (readAt xs i = v)
  | 0, _, _, _ :: _ => false
  | _ + 1, _, _, [] => false
  | n + 1, e, xs, y :: ys =>
      decide (etaStage e xs = y) && checkRows i v n (e + 1) y ys

private theorem checkRows_sound (i : ℕ) (v : ℤ) (n e : ℕ)
    (xs : List ℤ) (rows : List (List ℤ)) :
    checkRows i v n e xs rows = true → readAt (runRows n e xs) i = v := by
  induction n generalizing e xs rows with
  | zero =>
    cases rows <;> simp [checkRows, runRows]
  | succ n ih =>
    cases rows with
    | nil => simp [checkRows]
    | cons y ys =>
      intro h
      have hp : etaStage e xs = y ∧ checkRows i v n (e + 1) y ys = true := by
        simpa only [checkRows, Bool.and_eq_true, decide_eq_true_eq] using h
      change readAt (runRows n (e + 1) (etaStage e xs)) i = v
      rw [hp.1]
      exact ih (e + 1) y ys hp.2

theorem of_checked_rows {i cap : ℕ} (hi : i ≤ cap) (v : ℤ)
    (rows : List (List ℤ)) (ok : checkRows i v cap 1 (seed cap) rows = true) :
    originalA006571 (i + 1) = v :=
  (table_spec hi).trans (checkRows_sound i v cap 1 (seed cap) rows ok)

/-- Untrusted witness producer. Soundness does not use any property of it. -/
private def makeHistory : ℕ → ℕ → List ℤ → List (List ℤ)
  | 0, _, _ => []
  | n + 1, e, xs =>
      let y := etaStage e xs
      y :: makeHistory n (e + 1) y

open Lean Elab Term in
elab "etaRows% " d:num : term => do
  let cap := d.getNat
  return Lean.toExpr (makeHistory cap 1 (seed cap))

section
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem originalA006571_31 : originalA006571 31 = 7 :=
  of_checked_rows (i := 30) (cap := 30) (by decide) 7
    (etaRows% 30) (by decide +kernel)

theorem originalA006571_37 : originalA006571 37 = 3 :=
  of_checked_rows (i := 36) (cap := 36) (by decide) 3
    (etaRows% 36) (by decide +kernel)

theorem originalA006571_101 : originalA006571 101 = 2 :=
  of_checked_rows (i := 100) (cap := 100) (by decide) 2
    (etaRows% 100) (by decide +kernel)

end

end LeanMathContribution.EtaTable
```