The cast `x ↦ (x : ZMod m)` is the forward reindexing map. Its inverse on `Finset.Icc 1 m` is `rho`: residue zero goes to `m`, not `0`. The two inverse identities below let `Finset.sum_bij'` reindex the sum without any assumptions on the summand beyond an `AddCommMonoid` codomain.

This is a Lean 4.33.1 **candidate** based on the supplied source; I could not run Lean or query a live mathlib checkout here.

```lean
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open scoped BigOperators

namespace PositiveResidues

variable {m : ℕ}

/-- Representative in `1, ..., m` when `m ≠ 0`. -/
def rho (z : ZMod m) : ℕ :=
  if z.val = 0 then m else z.val

theorem rho_mem [NeZero m] (z : ZMod m) :
    rho z ∈ Finset.Icc 1 m := by
  by_cases hz : z.val = 0
  · rw [rho, if_pos hz]
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (NeZero.ne m), le_rfl⟩
  · rw [rho, if_neg hz]
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hz, (ZMod.val_lt z).le⟩

/-- Casting the positive representative recovers the residue. -/
theorem natCast_rho [NeZero m] (z : ZMod m) :
    (rho z : ZMod m) = z := by
  by_cases hz : z.val = 0
  · rw [rho, if_pos hz]
    exact ((ZMod.natCast_eq_zero_iff m m).2 (dvd_refl m)).trans
      ((ZMod.val_eq_zero z).1 hz).symm
  · simp only [rho, if_neg hz, ZMod.natCast_val, ZMod.cast_id]

/-- On the interval, taking the representative after casting is the identity.
No `NeZero` instance is needed in this direction. -/
theorem rho_natCast_of_mem {x : ℕ} (hx : x ∈ Finset.Icc 1 m) :
    rho (x : ZMod m) = x := by
  obtain ⟨hx1, hxm⟩ := Finset.mem_Icc.mp hx
  rcases lt_or_eq_of_le hxm with hlt | heq
  · have hx0 : x ≠ 0 := ne_of_gt (show 0 < x from hx1)
    simp only [rho, ZMod.val_natCast_of_lt hlt, if_neg hx0]
  · subst x
    simp only [rho, ZMod.val_natCast, Nat.mod_self, if_pos rfl]

variable {R : Type*} [AddCommMonoid R] [NeZero m]

/-- Reindex any residue-dependent summand by the positive representatives. -/
theorem sum_Icc (h : ZMod m → R) :
    (∑ x ∈ Finset.Icc 1 m, h (x : ZMod m)) = ∑ z : ZMod m, h z := by
  refine Finset.sum_bij' (fun x _ => (x : ZMod m)) (fun z _ => rho z)
    (fun _ _ => Finset.mem_univ _) (fun z _ => rho_mem z)
    ?_ ?_ ?_
  · intro x hx
    exact rho_natCast_of_mem hx
  · intro z _
    exact natCast_rho z
  · intro _ _
    rfl

/-- For a weight originally defined on naturals, `rho` preserves the exact
input to the weight, including the endpoint `m`. -/
theorem sum_Icc_eq_sum_rho (f : ℕ → R) :
    (∑ x ∈ Finset.Icc 1 m, f x) = ∑ z : ZMod m, f (rho z) := by
  calc
    (∑ x ∈ Finset.Icc 1 m, f x) =
        ∑ x ∈ Finset.Icc 1 m, f (rho (x : ZMod m)) := by
          refine Finset.sum_congr rfl ?_
          intro x hx
          rw [rho_natCast_of_mem hx]
    _ = ∑ z : ZMod m, f (rho z) := sum_Icc (fun z : ZMod m => f (rho z))

variable {n : ℕ} [NeZero n]

/-- Two coordinates, allowing different moduli. Take `n = m` for a square. -/
theorem sum_Icc_pair (H : ZMod m → ZMod n → R) :
    (∑ x ∈ Finset.Icc 1 m, ∑ y ∈ Finset.Icc 1 n,
      H (x : ZMod m) (y : ZMod n)) =
    ∑ z : ZMod m, ∑ w : ZMod n, H z w := by
  calc
    (∑ x ∈ Finset.Icc 1 m, ∑ y ∈ Finset.Icc 1 n,
        H (x : ZMod m) (y : ZMod n)) =
        ∑ x ∈ Finset.Icc 1 m, ∑ w : ZMod n, H (x : ZMod m) w := by
          refine Finset.sum_congr rfl ?_
          intro x _
          exact sum_Icc (H (x : ZMod m))
    _ = ∑ z : ZMod m, ∑ w : ZMod n, H z w :=
      sum_Icc (fun z : ZMod m => ∑ w : ZMod n, H z w)

/-- The pair version with a single sum over the product type. -/
theorem sum_Icc_prod (H : ZMod m × ZMod n → R) :
    (∑ x ∈ Finset.Icc 1 m, ∑ y ∈ Finset.Icc 1 n,
      H ((x : ZMod m), (y : ZMod n))) =
    ∑ p : ZMod m × ZMod n, H p := by
  rw [Fintype.sum_prod_type]
  exact sum_Icc_pair (fun z w => H (z, w))

end PositiveResidues
```

For `m : ℕ`, the hypothesis `hm : 0 < m` supplies exactly the instance needed: `letI : NeZero m := ⟨ne_of_gt hm⟩`. It must be in scope when Lean elaborates the unrestricted sum `∑ z : ZMod m, ...`, since that sum needs `Fintype (ZMod m)`.

For a polynomial or gcd weight already expressed on residues, use `sum_Icc` directly. For a weight `f : ℕ → R`, use `sum_Icc_eq_sum_rho`: it needs **no periodicity proof**, because the right side evaluates `f` on the exact original representatives. Replacing `rho z` there by `z.val` would change the zero-residue term from `f m` to `f 0` and requires a separate justification.