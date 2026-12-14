import Mathmatica.SpatialRG
open OrbitCost SpatialRG
namespace LocalCone
-- At the left endpoint only the right edge of the backward cone matters.
def Local (F : Input → Input) (r : Nat) : Prop :=
  ∀ (x y : Input) (i : Nat), (∀ j, j ≤ i+r → i ≤ j+r → x j = y j) → F x i = F y i

theorem cone (F : Input → Input) (r : Nat) (loc : Local F r) (x y : Input)
    (t i : Nat) (agree : ∀ j ≤ i+r*t, x j = y j) :
    advance F t x i = advance F t y i := by
  induction t generalizing i with
  | zero => exact agree i (by simp)
  | succ t ih =>
    rw [Nat.mul_succ] at agree
    rw [Nat.add_comm t 1, advance_add, advance_add]
    apply loc
    intro j hj _
    exact ih j (fun k hk => agree k (by omega))

theorem endpoint (F : Input → Input) (r t n : Nat) (loc : Local F r)
    (ok : ∀ x, advance F t x 0 = oddFn (n+1) x) : n ≤ r*t := by
  apply Classical.byContradiction
  intro miss
  have h := cone F r loc zero (unitAt n) t 0 (by
    intro j hj
    have ne : j ≠ n := by omega
    simp [zero, unitAt, ne])
  simp [ok, base, single] at h
end LocalCone
namespace LocalCone
def shift (x : Input) : Input
  | 0 => x 0 ^^ x 1
  | i+1 => x (i+2)

theorem nearest : Local shift 1 := by
  intro x y i h
  cases i with
  | zero => simp [shift, h 0 (by decide) (by decide), h 1 (by decide) (by decide)]
  | succ i => exact h (i+2) (by omega) (by omega)

theorem achieve (n : Nat) (x : Input) :
    advance shift n x 0 = oddFn (n+1) x ∧
    ∀ i, advance shift n x (i+1) = x (n+i+1) := by
  induction n with
  | zero => simp [advance, oddFn, List.range_succ, parity]
  | succ n ih =>
    rw [Nat.add_comm n 1, advance_add]
    change shift (advance shift n x) 0 = oddFn (1+n+1) x ∧
      ∀ i, shift (advance shift n x) (i+1) = x (1+n+i+1)
    constructor
    · rw [shift, ih.1, ih.2 0, Nat.add_comm 1 n]
      unfold oddFn
      rw [List.range_succ (n := n+1), join]
      simp [parity]
    · intro i
      rw [shift, ih.2 (i+1)]
      congr 1
      omega
end LocalCone

namespace LocalCone
/-- Blocking time preserves the radius-times-atomic-rounds obstruction. -/
theorem blocked_endpoint (F : Input → Input) (r b k t n : Nat) (loc : Local F r)
    (ok : ∀ x, advance (rescale F b k) t x 0 = oddFn (n+1) x) :
    n ≤ r * (b^k*t) := by
  apply endpoint F r _ n loc
  intro x
  rw [← scale_law]
  exact ok x

theorem nearest_optimal (n t : Nat) :
    (∃ F : Input → Input, Local F 1 ∧ ∃ u ≤ t, ∀ x,
      advance F u x 0 = oddFn (n+1) x) ↔ n ≤ t := by
  constructor
  · rintro ⟨F, loc, u, h, ok⟩
    have lb := endpoint F 1 u n loc ok
    omega
  · intro h
    exact ⟨shift, nearest, n, h, fun x => (achieve n x).1⟩
end LocalCone
