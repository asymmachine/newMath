import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace LeanMathContribution
open scoped BigOperators

/-- The integers 1,...,m form a complete residue system, including m for zero. -/
def iccOneFinEquiv (m : ℕ) : (↥(Finset.Icc 1 m)) ≃ Fin m where
  toFun x := ⟨x.1 - 1, by have hx := Finset.mem_Icc.mp x.2; omega⟩
  invFun x := ⟨x.1 + 1, by simp only [Finset.mem_Icc]; omega⟩
  left_inv := by
    intro x
    apply Subtype.ext
    have hx := Finset.mem_Icc.mp x.2
    dsimp
    omega
  right_inv := by
    intro x
    apply Fin.ext
    simp

noncomputable def iccOneResidueEquiv (m : ℕ) [NeZero m] :
    (↥(Finset.Icc 1 m)) ≃ ZMod m :=
  (iccOneFinEquiv m).trans ((ZMod.finEquiv m).toEquiv.trans (Equiv.addRight 1))

theorem iccOneResidueEquiv_apply (m : ℕ) [NeZero m] (x : ↥(Finset.Icc 1 m)) :
    iccOneResidueEquiv m x = (x.1 : ZMod m) := by
  have hv (i : Fin m) : (ZMod.finEquiv m i).val = i.val := by
    cases m with
    | zero => exact Fin.elim0 i
    | succ m => rfl
  have hi : ZMod.finEquiv m (iccOneFinEquiv m x) = ((x.1 - 1 : ℕ) : ZMod m) := by
    have hh := ZMod.natCast_zmod_val (ZMod.finEquiv m (iccOneFinEquiv m x))
    rw [hv] at hh
    exact hh.symm
  change ZMod.finEquiv m (iccOneFinEquiv m x) + 1 = (x.1 : ZMod m)
  rw [hi]
  have h := Nat.sub_add_cancel (Finset.mem_Icc.mp x.2).1
  simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun n : ℕ => (n : ZMod m)) h

theorem sum_icc_one_eq_sum_residues {R : Type*} [AddCommMonoid R]
    (m : ℕ) [NeZero m] (h : ZMod m → R) :
    (∑ x ∈ Finset.Icc 1 m, h (x : ZMod m)) = ∑ z : ZMod m, h z := by
  rw [← Finset.sum_coe_sort]
  simpa only [iccOneResidueEquiv_apply] using (iccOneResidueEquiv m).sum_comp h

theorem sum_icc_pair_eq_sum_residue_pairs {R : Type*} [AddCommMonoid R]
    (m : ℕ) [NeZero m] (h : ZMod m × ZMod m → R) :
    (∑ x ∈ Finset.Icc 1 m, ∑ y ∈ Finset.Icc 1 m, h (x, y)) =
      ∑ z : ZMod m × ZMod m, h z := by
  calc
    _ = ∑ z : ZMod m, ∑ y ∈ Finset.Icc 1 m, h (z, y) :=
      sum_icc_one_eq_sum_residues m (fun x => ∑ y ∈ Finset.Icc 1 m, h (x, y))
    _ = ∑ z : ZMod m, ∑ w : ZMod m, h (z, w) := by
      apply Finset.sum_congr rfl
      intro z _
      exact sum_icc_one_eq_sum_residues m (fun w => h (z, w))
    _ = ∑ z : ZMod m × ZMod m, h z := (Fintype.sum_prod_type h).symm

theorem sum_icc_product_eq_sum_residue_pairs {R : Type*} [AddCommMonoid R]
    (m : ℕ) [NeZero m] (h : ZMod m × ZMod m → R) :
    (∑ xy ∈ Finset.Icc 1 m ×ˢ Finset.Icc 1 m, h (xy.1, xy.2)) =
      ∑ z : ZMod m × ZMod m, h z := by
  rw [Finset.sum_product]
  exact sum_icc_pair_eq_sum_residue_pairs m h

end LeanMathContribution
