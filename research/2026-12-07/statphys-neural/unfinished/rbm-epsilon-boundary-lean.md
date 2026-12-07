The constant in `roadmap.md` §4.1 satisfies
\[
0<\varepsilon\le 1,\qquad
\varepsilon=1\ \Longleftrightarrow\
(\forall j,\ b_j=0)\ \land\ (\forall i,j,\ W_{ij}=0).
\]
There is no condition on \(c_i\). In fact, there is a **sharp quantitative version**: for every \(0<r\le\varepsilon\),
\[
\forall j,\qquad |b_j|+\sum_i|W_{ij}|
   \ \le\ \log(2/r-1).
\]

### Proof

Write \(g(a)=2\sigma(-a)=2/(1+e^a)\). This function is positive, strictly decreasing, and \(g(0)=1\). Since \(A_j=|b_j|+\sum_i|W_{ij}|\ge0\), every factor \(g(A_j)\) belongs to \((0,1]\).

Two finite-set facts separate the equality questions:

1. **Product equality.** If \(0<f_i\le1\) on a finite set \(S\), then \(0<\prod_{i\in S}f_i\le1\). For each \(j\in S\), deleting \(j\) gives the stronger bound
   \[
   \prod_{i\in S}f_i=f_j\prod_{i\in S\setminus\{j\}}f_i\le f_j.
   \]
   Thus a product of one forces every factor to be one; the converse follows by substitution. This proof does not need to select an element of \(S\).
2. **Absolute-value zero sum.** \(\sum_{i\in S}|w_i|=0\) iff \(w_i=0\) for every \(i\in S\). Indeed, for each such \(i\), its absolute value lies between zero and the whole sum. The converse is substitution again.

By the first fact, \(\varepsilon=1\) iff every \(g(A_j)=1\), hence by strict decrease iff every \(A_j=0\). The two terms \(|b_j|\) and \(\sum_i|W_{ij}|\) in \(A_j\) are nonnegative. Their sum vanishes iff both vanish, and the second fact now gives exactly the asserted coordinate conditions.

For the quantitative version, the deletion bound gives \(r\le\varepsilon\le g(A_j)=2/(1+e^{A_j})\). Rearranging gives \(e^{A_j}\le 2/r-1\); taking logs proves the claim. It is sharp even for one visible unit and no hidden units: for any \(r\in(0,1]\), set \(b=\log(2/r-1)\ge0\). Then \(\varepsilon=r\) and the bound on \(A=|b|\) is equality.

If the visible type is empty, the product is one and both coordinate conditions are vacuous, even when hidden biases are nonzero. If only the hidden type is empty, \(A_j=|b_j|\), so equality tests exactly the visible biases.

### Lean modules

The following are two local modules targeting Lean 4.33.1 with Mathlib. The second uses the exact `EuclideanSpace` type of `TauCeti.RestrictedBoltzmannMachine.Params` in the supplied `Basic.lean`, without redeclaring `Params` or importing Tau Ceti. The formal quantitative result is the bound *before* taking logs, `epsilon_le_factor_of_le_radius`. No compilation log is available; I am not claiming a checked build.

**`RBMRigidity/Finite.lean`**
```lean
import Mathlib

open scoped BigOperators

namespace RBMRigidity

variable {α : Type*}

theorem prod_bounds (s : Finset α) (f : α → ℝ)
    (hf : ∀ i ∈ s, 0 < f i ∧ f i ≤ 1) :
    0 < (∏ i ∈ s, f i) ∧ (∏ i ∈ s, f i) ≤ 1 := by
  classical
  constructor
  · exact Finset.prod_pos (fun i hi => (hf i hi).1)
  · calc
      (∏ i ∈ s, f i) ≤ ∏ _i ∈ s, (1 : ℝ) :=
        Finset.prod_le_prod (fun i hi => (hf i hi).1.le)
          (fun i hi => (hf i hi).2)
      _ = 1 := by simp

theorem prod_le_entry (s : Finset α) (f : α → ℝ)
    (hf : ∀ i ∈ s, 0 < f i ∧ f i ≤ 1) {j : α} (hj : j ∈ s) :
    (∏ i ∈ s, f i) ≤ f j := by
  classical
  have hrest : (∏ i ∈ s.erase j, f i) ≤ 1 :=
    (prod_bounds (s.erase j) f
      (fun i hi => hf i (Finset.mem_erase.mp hi).2)).2
  calc
    (∏ i ∈ s, f i) = ∏ i ∈ insert j (s.erase j), f i :=
      congrArg (fun t : Finset α => ∏ i ∈ t, f i)
        (Finset.insert_erase hj).symm
    _ = f j * (∏ i ∈ s.erase j, f i) := Finset.prod_insert (by simp)
    _ ≤ f j * 1 := mul_le_mul_of_nonneg_left hrest (hf j hj).1.le
    _ = f j := mul_one _

theorem prod_eq_one_iff_entries (s : Finset α) (f : α → ℝ)
    (hf : ∀ i ∈ s, 0 < f i ∧ f i ≤ 1) :
    (∏ i ∈ s, f i) = 1 ↔ ∀ i ∈ s, f i = 1 := by
  classical
  constructor
  · intro h j hj
    have hle := prod_le_entry s f hf hj
    rw [h] at hle
    exact le_antisymm (hf j hj).2 hle
  · intro h
    calc
      (∏ i ∈ s, f i) = ∏ _i ∈ s, (1 : ℝ) := Finset.prod_congr rfl h
      _ = 1 := by simp

theorem sum_abs_eq_zero_iff_entries (s : Finset α) (w : α → ℝ) :
    (∑ i ∈ s, |w i|) = 0 ↔ ∀ i ∈ s, w i = 0 := by
  classical
  constructor
  · intro h i hi
    have hle : |w i| ≤ ∑ k ∈ s, |w k| :=
      Finset.single_le_sum (fun k _ => abs_nonneg (w k)) hi
    rw [h] at hle
    exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
  · intro h
    calc
      (∑ i ∈ s, |w i|) = ∑ _i ∈ s, (0 : ℝ) :=
        Finset.sum_congr rfl (fun i hi => by rw [h i hi, abs_zero])
      _ = 0 := by simp

end RBMRigidity
```

**`RBMRigidity/Minorization.lean`**
```lean
import RBMRigidity.Finite
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sigmoid

open scoped BigOperators

noncomputable section

namespace RBMRigidity

def factor (a : ℝ) : ℝ := 2 * Real.sigmoid (-a)

theorem factor_zero : factor 0 = 1 := by
  norm_num [factor, Real.sigmoid]

theorem factor_strictAnti : StrictAnti factor := by
  intro x y h
  exact mul_lt_mul_of_pos_left
    (Real.sigmoid_strictMono (neg_lt_neg h)) (by norm_num : (0 : ℝ) < 2)

theorem factor_bounds {a : ℝ} (ha : 0 ≤ a) :
    0 < factor a ∧ factor a ≤ 1 := by
  constructor
  · exact mul_pos (by norm_num : (0 : ℝ) < 2) (Real.sigmoid_pos (-a))
  · simpa only [factor_zero] using factor_strictAnti.antitone ha

theorem factor_eq_one_iff {a : ℝ} : factor a = 1 ↔ a = 0 := by
  constructor
  · intro h
    exact factor_strictAnti.injective (h.trans factor_zero.symm)
  · rintro rfl
    exact factor_zero

section Columns

variable {V H : Type*} [Fintype H] (W : H → V → ℝ) (b : V → ℝ)

def radius (j : V) : ℝ := |b j| + ∑ i, |W i j|

theorem radius_nonneg (j : V) : 0 ≤ radius W b j :=
  add_nonneg (abs_nonneg _) (Finset.sum_nonneg (fun i _ => abs_nonneg (W i j)))

theorem radius_eq_zero_iff (j : V) :
    radius W b j = 0 ↔ b j = 0 ∧ ∀ i, W i j = 0 := by
  constructor
  · intro h
    change |b j| + (∑ i, |W i j|) = 0 at h
    have hb : 0 ≤ |b j| := abs_nonneg _
    have hs : 0 ≤ ∑ i, |W i j| :=
      Finset.sum_nonneg (fun i _ => abs_nonneg (W i j))
    have hz : (∑ i, |W i j|) = 0 := by linarith
    refine ⟨abs_eq_zero.mp (by linarith), ?_⟩
    intro i
    exact (sum_abs_eq_zero_iff_entries Finset.univ
      (fun k => W k j)).mp hz i (Finset.mem_univ i)
  · rintro ⟨hb, hw⟩
    simp [radius, hb, hw]

variable [Fintype V]

def epsilon : ℝ := ∏ j, factor (radius W b j)

theorem epsilon_bounds : 0 < epsilon W b ∧ epsilon W b ≤ 1 :=
  prod_bounds Finset.univ (fun j => factor (radius W b j))
    (fun j _ => factor_bounds (radius_nonneg W b j))

/-- A lower bound on any one column radius gives an upper bound
    on the whole minorization constant. -/
theorem epsilon_le_factor_of_le_radius (j : V) {t : ℝ}
    (ht : t ≤ radius W b j) : epsilon W b ≤ factor t := by
  exact (prod_le_entry Finset.univ (fun k => factor (radius W b k))
    (fun k _ => factor_bounds (radius_nonneg W b k))
    (Finset.mem_univ j)).trans (factor_strictAnti.antitone ht)

theorem epsilon_eq_one_iff :
    epsilon W b = 1 ↔ (∀ j, b j = 0) ∧ (∀ i j, W i j = 0) := by
  have hall : epsilon W b = 1 ↔
      ∀ j ∈ (Finset.univ : Finset V), factor (radius W b j) = 1 :=
    prod_eq_one_iff_entries Finset.univ (fun j => factor (radius W b j))
      (fun j _ => factor_bounds (radius_nonneg W b j))
  constructor
  · intro h
    have hcol (j : V) : b j = 0 ∧ ∀ i, W i j = 0 :=
      (radius_eq_zero_iff W b j).mp
        (factor_eq_one_iff.mp (hall.mp h j (Finset.mem_univ j)))
    exact ⟨fun j => (hcol j).1, fun i j => (hcol j).2 i⟩
  · rintro ⟨hb, hw⟩
    apply hall.mpr
    intro j _
    exact factor_eq_one_iff.mpr
      ((radius_eq_zero_iff W b j).mpr ⟨hb j, fun i => hw i j⟩)

end Columns
end RBMRigidity

namespace TauCeti.RestrictedBoltzmannMachine

-- Definitionally the `Params ι κ` of Basic.lean.
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable (θ : EuclideanSpace ℝ ((κ × ι) ⊕ ι ⊕ κ))

def minorizationConst : ℝ :=
  RBMRigidity.epsilon
    (fun (i : κ) (j : ι) => θ (Sum.inl (i, j)))
    (fun (j : ι) => θ (Sum.inr (Sum.inl j)))

theorem minorizationConst_bounds :
    0 < minorizationConst θ ∧ minorizationConst θ ≤ 1 := by
  unfold minorizationConst
  exact RBMRigidity.epsilon_bounds _ _

theorem minorizationConst_eq_one_iff :
    minorizationConst θ = 1 ↔
      (∀ j : ι, θ (Sum.inr (Sum.inl j)) = 0) ∧
      (∀ (i : κ) (j : ι), θ (Sum.inl (i, j)) = 0) := by
  unfold minorizationConst
  exact RBMRigidity.epsilon_eq_one_iff _ _

end TauCeti.RestrictedBoltzmannMachine
```

**What the endpoint characterizes.** In the supplied `DoeblinFloor.lean`, `RBMFiniteFloor.mix_minorizes_fair` uses the coefficient \(\prod_j 2a_j\) against the *fair* product law. Taking \(a_j=\sigma(-A_j)\) gives exactly the coefficient analyzed here. At equality, `TauCeti.RestrictedBoltzmannMachine.visibleField_def` makes every visible field zero, and `TauCeti.RestrictedBoltzmannMachine.visibleKernel_real_singleton` gives mass \(2^{-m}\) to every visible atom, regardless of the hidden biases.

The converse **from one-step mixing** would be false. With one visible unit, no hidden units and \(b=\log 3\), the same singleton formula gives the row \((1/4,3/4)\) from every starting state: there is only one hidden configuration through which to update. Thus the visible chain reaches its stationary law in one step, yet \(\varepsilon=2/(1+3)=1/2\). The rigidity theorem concerns saturation of the roadmap’s fair-law floor, not vanishing of the chain’s true contraction coefficient.