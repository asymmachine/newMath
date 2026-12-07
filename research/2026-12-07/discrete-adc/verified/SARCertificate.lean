import Mathlib.Tactic

/-!
# Woomou: woomou-bifadc-sar-interval-halving

Exact arithmetic, exact comparisons, and a fixed input `x` throughout the
search. The only input-range hypotheses are `L ≤ x` and `x ≤ U`.
In particular `L = U` and `N = 0` are allowed.

Trace order is chronological. Reconstruction is the midpoint of the
final cell. This is an ideal mathematical model, not a hardware claim.
-/

namespace Woomou.SAR

structure Cell (K : Type*) where
  lo : K
  hi : K

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def Inside (x : K) (c : Cell K) : Prop :=
  c.lo ≤ x ∧ x ≤ c.hi

def width (c : Cell K) : K :=
  c.hi - c.lo

def mid (c : Cell K) : K :=
  (c.lo + c.hi) / 2

def nextBit (x : K) (c : Cell K) : Bool :=
  if x ≤ mid c then false else true

def half (c : Cell K) : Bool → Cell K
  | false => ⟨c.lo, mid c⟩
  | true  => ⟨mid c, c.hi⟩

/-- Generate the decisions, updating the comparison cell after each bit. -/
def traceBits (x : K) : ℕ → Cell K → List Bool
  | 0, _ => []
  | n + 1, c =>
      let b := nextBit x c
      b :: traceBits x n (half c b)

/-- Decode a trace. This function does not have access to `x`. -/
def replay : List Bool → Cell K → Cell K
  | [], c => c
  | b :: bs, c => replay bs (half c b)

/-- Check every supplied bit against the comparison in its own prefix cell. -/
def checkTrace (x : K) : List Bool → Cell K → Bool
  | [], _ => true
  | b :: bs, c =>
      if b = nextBit x c then checkTrace x bs (half c b) else false

theorem trace_length (x : K) (n : ℕ) (c : Cell K) :
    (traceBits x n c).length = n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp [traceBits, ih]

theorem check_generated (x : K) (n : ℕ) (c : Cell K) :
    checkTrace x (traceBits x n c) c = true := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp [traceBits, checkTrace, ih]

theorem inside_chosen {x : K} {c : Cell K} (hc : Inside x c) :
    Inside x (half c (nextBit x c)) := by
  by_cases h : x ≤ mid c
  · simpa only [nextBit, if_pos h, half, Inside] using (And.intro hc.1 h)
  · have hl : mid c ≤ x := le_of_lt (lt_of_not_ge h)
    simpa only [nextBit, if_neg h, half, Inside] using (And.intro hl hc.2)

theorem width_half (c : Cell K) (b : Bool) :
    width (half c b) = width c / 2 := by
  cases b <;> dsimp [half, width, mid] <;> field_simp <;> ring

/-- Width is exact even for a trace whose decisions were not checked. -/
theorem replay_width (bs : List Bool) (c : Cell K) :
    width (replay bs c) = width c / (2 : K) ^ bs.length := by
  induction bs generalizing c with
  | nil => simp [replay]
  | cons b bs ih =>
      change width (replay bs (half c b)) =
        width c / (2 : K) ^ (bs.length + 1)
      rw [ih, width_half, pow_succ]
      have hn : (2 : K) ^ bs.length ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [hn] <;> ring

/-- Containment, unlike the width formula, uses decision consistency. -/
theorem replay_inside (x : K) (bs : List Bool) (c : Cell K) :
    Inside x c → checkTrace x bs c = true → Inside x (replay bs c) := by
  induction bs generalizing c with
  | nil =>
      intro hc _
      exact hc
  | cons b bs ih =>
      intro hc hok
      by_cases e : b = nextBit x c
      · have ht : checkTrace x bs (half c b) = true := by
          simpa only [checkTrace, if_pos e] using hok
        have hs : Inside x (half c b) := by
          rw [e]
          exact inside_chosen hc
        exact ih (half c b) hs ht
      · simp [checkTrace, e] at hok

theorem midpoint_bound {x : K} {c : Cell K} (hc : Inside x c) :
    |x - mid c| ≤ width c / 2 := by
  rcases hc with ⟨hl, hu⟩
  change |x - (c.lo + c.hi) / 2| ≤ (c.hi - c.lo) / 2
  apply abs_le.mpr
  constructor <;> linarith

/-- Soundness of a full decision certificate, at its actual trace length. -/
theorem checked_certificate (x : K) (bs : List Bool) (c : Cell K)
    (hc : Inside x c) (hok : checkTrace x bs c = true) :
    Inside x (replay bs c) ∧
    width (replay bs c) = width c / (2 : K) ^ bs.length ∧
    |x - mid (replay bs c)| ≤ width c / (2 : K) ^ (bs.length + 1) := by
  have hi := replay_inside x bs c hc hok
  have hw := replay_width bs c
  refine ⟨hi, hw, ?_⟩
  calc
    |x - mid (replay bs c)| ≤ width (replay bs c) / 2 := midpoint_bound hi
    _ = width c / (2 : K) ^ (bs.length + 1) := by
      rw [hw, pow_succ]
      have hn : (2 : K) ^ bs.length ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [hn] <;> ring

/-- The ideal SAR theorem, with the original endpoints explicit. -/
theorem sar_spec (L x U : K) (N : ℕ) (hL : L ≤ x) (hU : x ≤ U) :
    let c : Cell K := ⟨L, U⟩
    let w := traceBits x N c
    let t := replay w c
    w.length = N ∧
    checkTrace x w c = true ∧
    (t.lo ≤ x ∧ x ≤ t.hi) ∧
    t.hi - t.lo = (U - L) / (2 : K) ^ N ∧
    |x - mid t| ≤ (U - L) / (2 : K) ^ (N + 1) := by
  let c : Cell K := ⟨L, U⟩
  let w := traceBits x N c
  have hw : w.length = N := trace_length x N c
  have hok : checkTrace x w c = true := check_generated x N c
  have hc : Inside x c := ⟨hL, hU⟩
  have hs := checked_certificate x w c hc hok
  refine ⟨hw, hok, ?_⟩
  simpa [Inside, width, c, hw] using hs

/- Closed rational computation: a five-bit accepted trace, its decoded
endpoints and midpoint, and a trace rejected for taking a tie upward. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rational_witness :
    let c : Cell ℚ := ⟨-1, 2⟩
    let w := [false, true, true, false, false]
    let t := replay w c
    traceBits (1 / 5 : ℚ) 5 c = w ∧
    checkTrace (1 / 5 : ℚ) w c = true ∧
    t.lo = 1 / 8 ∧ t.hi = 7 / 32 ∧ mid t = 11 / 64 ∧
    checkTrace (1 / 2 : ℚ) [true, false, false, false] c = false := by
  norm_num [traceBits, nextBit, half, mid, replay, checkTrace]

end Woomou.SAR

#print axioms Woomou.SAR.checked_certificate
#print axioms Woomou.SAR.sar_spec
#print axioms Woomou.SAR.rational_witness
