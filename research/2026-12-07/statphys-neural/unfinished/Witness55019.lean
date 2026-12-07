import Mathlib.Tactic

open Matrix
open scoped BigOperators

namespace Witness55019

abbrev M (R : Type*) := Matrix (Fin 2) (Fin 2) R

variable {R : Type*} [CommRing R]

private theorem tr_two (A : M R) : A.trace = A 0 0 + A 1 1 := by
  change (∑ i : Fin 2, A i i) = _
  rw [Fin.sum_univ_two]

def adj2 (A : M R) : M R :=
  !![A 1 1, -(A 0 1); -(A 1 0), A 0 0]

local macro "entry_ring" : tactic =>
  `(tactic|
    (simp [tr_two, adj2, Matrix.det_fin_two, pow_succ,
      Matrix.mul_apply, Fin.sum_univ_two] <;> ring))

set_option maxHeartbeats 4000000

theorem pairTrace (B X Y : M R) :
    (B * X * B * Y).trace =
      (B * X).trace * (B * Y).trace - B.det * (X * adj2 Y).trace := by
  entry_ring

private theorem squareTrace (B X : M R) :
    (B * X * B * X).trace = (B * X).trace ^ 2 - 2 * B.det * X.det := by
  entry_ring

private theorem thirdTrace (B U : M R) :
    (B * U ^ 3).trace =
      (U.trace ^ 2 - U.det) * (B * U).trace -
        U.trace * U.det * B.trace := by
  entry_ring

private theorem adjThirdTrace (B U : M R) :
    (B * (adj2 U) ^ 3).trace =
      (U.trace ^ 3 - 2 * U.det * U.trace) * B.trace -
        (U.trace ^ 2 - U.det) * (B * U).trace := by
  entry_ring

private theorem middleTrace (B U L : M R) :
    (B * (U * L * U)).trace =
      (L * U).trace * (B * U).trace - U.det * (B * adj2 L).trace := by
  entry_ring

private theorem capTrace (U L : M R) :
    ((adj2 U) ^ 3 * adj2 (U * L * U)).trace =
      (U.trace ^ 4 - 3 * U.det * U.trace ^ 2 + U.det ^ 2) * (L * U).trace -
        U.det * (U.trace ^ 3 - 2 * U.det * U.trace) * L.trace := by
  entry_ring

theorem deformedPolynomials (B U L : M R) (hB : B.det = 1) (hU : U.det = 1) :
    (B * U ^ 3 * B * U ^ 3).trace =
        ((U.trace ^ 2 - 1) * (B * U).trace - U.trace * B.trace) ^ 2 - 2 ∧
    (-(B * (adj2 U) ^ 3 * B * (U * L * U))).trace =
        (U.trace ^ 4 - 3 * U.trace ^ 2 + 1) * (L * U).trace -
        (U.trace ^ 3 - 2 * U.trace) * L.trace -
        ((U.trace ^ 3 - 2 * U.trace) * B.trace -
          (U.trace ^ 2 - 1) * (B * U).trace) *
        ((L * U).trace * (B * U).trace - (B * adj2 L).trace) := by
  have h3 : (U ^ (3 : ℕ)).det = 1 := by
    simp [pow_succ, Matrix.det_mul, hU]
  constructor
  · rw [squareTrace B (U ^ 3), thirdTrace B U, hB, h3, hU] <;> ring
  · rw [Matrix.trace_neg, pairTrace B ((adj2 U) ^ 3) (U * L * U),
        adjThirdTrace B U, middleTrace B U L, capTrace U L, hB, hU] <;> ring

def lo (a : R) : M R := !![1, 0; a, 1]
def up (a : R) : M R := !![1, a; 0, 1]

def twist (s x k : R) : M R :=
  let p := 3 * s + x
  !![1 + x * p, 3 * p;
     p * (x * (2 * s + 1) + k * (1 + x * p)),
     1 + (2 + 3 * k) * p ^ 2 - x * p]

theorem mulWordOne (s k : R) :
    lo (k * (3 * s + 1)) *
        (-(lo (2 * s) * up 3 * lo (-s - 1) * up 3)) =
      twist s 1 k := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lo, up, twist, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem mulWordTwo (s k : R) :
    lo (k * (3 * s + 2)) *
        (lo (2 * s + 1) * up (-3) * lo (-s - 1) * up 1 * lo 1 * up 1) =
      twist s 2 k := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lo, up, twist, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem twistDet (s x k : R) (hx : x = 1 ∨ x = 2) :
    (twist s x k).det = 1 := by
  rcases hx with rfl | rfl <;> simp [twist, Matrix.det_fin_two] <;> ring

theorem twistTrace (s x k : R) :
    (twist s x k).trace = 2 + (2 + 3 * k) * (3 * s + x) ^ 2 := by
  simp [tr_two, twist] <;> ring

theorem shortTrace (s x : R) :
    (twist s x (-1)).trace = 2 - (3 * s + x) ^ 2 := by
  rw [twistTrace] <;> ring

-- Entry form of I + pD. Over ℤ this uses signed p without a cast from ℕ.
def liftAt (p : R) (D : M R) : M R :=
  !![1 + p * D 0 0, p * D 0 1; p * D 1 0, 1 + p * D 1 1]

theorem twistAsLift (s x k : R) :
    twist s x k = liftAt (3 * s + x)
      !![x, 3; x * (2 * s + 1) + k * (1 + x * (3 * s + x)),
               (2 + 3 * k) * (3 * s + x) - x] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [liftAt, twist] <;> ring

private theorem liftDet (p : R) (D : M R) :
    (liftAt p D).det = 1 + p * D.trace + p ^ 2 * D.det := by
  simp [liftAt, tr_two, Matrix.det_fin_two] <;> ring

private theorem liftTrace (p : R) (D : M R) :
    (liftAt p D).trace = 2 + p * D.trace := by
  simp [liftAt, tr_two] <;> ring

theorem congruenceTrace (p : R) (D : M R) (h : (liftAt p D).det = 1) :
    (liftAt p D).trace = 2 - p ^ 2 * D.det := by
  rw [liftDet] at h
  rw [liftTrace]
  linear_combination h

theorem signedLower (p d : ℤ) (hd : d ≠ 0) :
    p ^ 2 - 2 ≤ |2 - p ^ 2 * d| := by
  by_cases h : 0 < d
  · have ha : 0 ≤ d - 1 := by omega
    calc
      p ^ 2 - 2 ≤ -(2 - p ^ 2 * d) := by
        nlinarith only [mul_nonneg ha (sq_nonneg p)]
      _ ≤ _ := neg_le_abs _
  · have ha : 0 ≤ -d - 1 := by omega
    calc
      p ^ 2 - 2 ≤ 2 - p ^ 2 * d := by
        nlinarith only [mul_nonneg ha (sq_nonneg p)]
      _ ≤ _ := le_abs_self _

theorem subgroupLower (p : ℤ) (D : M ℤ) (h : (liftAt p D).det = 1)
    (hh : 2 < |(liftAt p D).trace|) :
    p ^ 2 - 2 ≤ |(liftAt p D).trace| := by
  rw [congruenceTrace p D h] at hh ⊢
  apply signedLower
  intro hz
  norm_num [hz] at hh

theorem levelBoundary (p : ℤ) :
    2 < |2 - p ^ 2| ↔ p ≤ -3 ∨ 3 ≤ p := by
  constructor
  · intro h
    by_contra hn
    have ha : -2 ≤ p := by omega
    have hb : p ≤ 2 := by omega
    interval_cases p <;> norm_num at h
  · intro h
    have hq : 9 ≤ p ^ 2 := by
      rcases h with h | h
      · have ha : 0 ≤ -p - 3 := by omega
        have hb : 0 ≤ -p + 3 := by omega
        nlinarith only [mul_nonneg ha hb]
      · have ha : 0 ≤ p - 3 := by omega
        have hb : 0 ≤ p + 3 := by omega
        nlinarith only [mul_nonneg ha hb]
    calc
      2 < -(2 - p ^ 2) := by omega
      _ ≤ _ := neg_le_abs _

theorem sharpIndex (s x : ℤ) (hx : x = 1 ∨ x = 2) :
    2 < |(twist s x (-1)).trace| ↔ s ≤ -2 ∨ 1 ≤ s := by
  rw [shortTrace, levelBoundary]
  rcases hx with rfl | rfl <;> omega

theorem minimalTrace (s x : ℤ) (hx : x = 1 ∨ x = 2)
    (hs : s ≤ -2 ∨ 1 ≤ s) (D : M ℤ)
    (hD : (liftAt (3 * s + x) D).det = 1)
    (hh : 2 < |(liftAt (3 * s + x) D).trace|) :
    |(twist s x (-1)).trace| ≤ |(liftAt (3 * s + x) D).trace| := by
  have ht := (sharpIndex s x hx).2 hs
  rw [shortTrace] at ht ⊢
  have hn : 2 - (3 * s + x) ^ 2 < 0 := by
    by_contra! h
    rw [abs_of_nonneg h] at ht
    nlinarith only [ht, sq_nonneg (3 * s + x)]
  calc
    |2 - (3 * s + x) ^ 2| = (3 * s + x) ^ 2 - 2 := by
      rw [abs_of_neg hn] <;> ring
    _ ≤ _ := subgroupLower _ D hD hh

end Witness55019
