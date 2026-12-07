The finite-product result needs no sigmoid API. The RBM-specific input is just the pair of inequalities \(\ell_0(j)\le p(h,j,0)\) and \(\ell_1(j)\le p(h,j,1)\). For the comparison, let \(a(j)\ge 0\) be a floor valid for **both** bits. Then
\[
2a(j)=a(j)+a(j)\le \ell_0(j)+\ell_1(j).
\]
This covers both \(a(j)=\min(\ell_0(j),\ell_1(j))\) and the possibly smaller roadmap floor.

Here is a standalone mathlib file targeting Lean 4.33.1. The three conclusions are separate theorems so that, in particular, the mass identity has no unnecessary positivity or kernel hypotheses. No compilation log was supplied; I am not claiming a checked build.

```lean
import Mathlib

open scoped BigOperators

namespace FiniteProductFloor

noncomputable section

variable {I : Type*}

def bitFloor (ell0 ell1 : I → ℝ) (j : I) : Bool → ℝ
  | false => ell0 j
  | true  => ell1 j

def commonFloor [Fintype I] (ell0 ell1 : I → ℝ) (z : I → Bool) : ℝ :=
  ∏ j, bitFloor ell0 ell1 j (z j)

private theorem sumBits (f : Bool → ℝ) :
    (∑ t : Bool, f t) = f false + f true := by
  have e : (Finset.univ : Finset Bool) = {false, true} := by decide
  simp [e, add_comm]

/-- Exact mass on the entire Boolean cube, including the empty-index cube. -/
theorem commonFloor_mass [Fintype I] [DecidableEq I] (ell0 ell1 : I → ℝ) :
    (∑ z : I → Bool, commonFloor ell0 ell1 z) =
      ∏ j, (ell0 j + ell1 j) := by
  classical
  calc
    (∑ z : I → Bool, commonFloor ell0 ell1 z) =
        ∏ j, ∑ t : Bool, bitFloor ell0 ell1 j t :=
      (Fintype.prod_sum (bitFloor ell0 ell1)).symm
    _ = ∏ j, (ell0 j + ell1 j) := by
      apply Finset.prod_congr rfl
      intro j _
      exact sumBits (bitFloor ell0 ell1 j)

/-- A common singleton floor for every product row. No finiteness of H
    or normalization of p is needed for this inequality. -/
theorem commonFloor_le [Fintype I] {H : Type*}
    (ell0 ell1 : I → ℝ) (p : H → I → Bool → ℝ)
    (n0 : ∀ j, 0 ≤ ell0 j) (n1 : ∀ j, 0 ≤ ell1 j)
    (b0 : ∀ h j, ell0 j ≤ p h j false)
    (b1 : ∀ h j, ell1 j ≤ p h j true)
    (h : H) (z : I → Bool) :
    commonFloor ell0 ell1 z ≤ ∏ j, p h j (z j) := by
  unfold commonFloor
  apply Finset.prod_le_prod
  · intro j _
    cases z j with
    | false => exact n0 j
    | true  => exact n1 j
  · intro j _
    cases z j with
    | false => exact b0 h j
    | true  => exact b1 h j

/-- Uniform epsilon ≤ refined epsilon. The uniform singleton floor uses
    the same a j at both bit values, hence contributes 2 * a j to mass. -/
theorem uniformEpsilon_le [Fintype I] (a ell0 ell1 : I → ℝ)
    (na : ∀ j, 0 ≤ a j)
    (a0 : ∀ j, a j ≤ ell0 j) (a1 : ∀ j, a j ≤ ell1 j) :
    (∏ j, 2 * a j) ≤ ∏ j, (ell0 j + ell1 j) := by
  apply Finset.prod_le_prod
  · intro j _
    exact mul_nonneg (by norm_num) (na j)
  · intro j _
    rw [two_mul]
    exact add_le_add (a0 j) (a1 j)

namespace SharedHiddenBit

-- false indexes the first visible coordinate, true the second.
-- Lookup order: 00, 01, 10, 11.
def cell (a b c d : ℝ) (x y : Bool) : ℝ :=
  if x then (if y then d else c) else (if y then b else a)

private theorem prodBits (f : Bool → ℝ) :
    (∏ t : Bool, f t) = f false * f true := by
  have e : (Finset.univ : Finset Bool) = {false, true} := by decide
  simp [e, mul_comm]

-- Given h = 0 the on-probabilities are (1/2, 1/2);
-- given h = 1 they are (3/4, 1/4).
def prob (h j t : Bool) : ℝ :=
  let q := cell (1/2) (1/2) (3/4) (1/4) h j
  if t then q else 1 - q

def lower (t j : Bool) : ℝ :=
  min (prob false j t) (prob true j t)

def condRow (h : Bool) (z : Bool → Bool) : ℝ :=
  ∏ j, prob h j (z j)

def condMin (z : Bool → Bool) : ℝ :=
  min (condRow false z) (condRow true z)

def mixedRow (x y : Bool) (z : Bool → Bool) : ℝ :=
  let w := cell (1/2) (1/4) (3/4) (1/2) x y
  (1 - w) * condRow false z + w * condRow true z

def mixedMin (z : Bool → Bool) : ℝ :=
  min (min (mixedRow false false z) (mixedRow false true z))
      (min (mixedRow true false z) (mixedRow true true z))

/-- All four floors, computed from the rows rather than supplied as bounds. -/
theorem exact_columns (z : Bool → Bool) :
    commonFloor (fun _ => 1/4) (fun _ => 1/4) z = 4/64 ∧
    commonFloor (lower false) (lower true) z =
      cell 8 4 16 8 (z false) (z true) / 64 ∧
    condMin z = cell 12 4 16 12 (z false) (z true) / 64 ∧
    mixedMin z = cell 13 7 21 13 (z false) (z true) / 64 := by
  simp only [commonFloor, condMin, mixedMin, mixedRow, condRow, prodBits]
  cases h0 : z false <;> cases h1 : z true <;>
    norm_num [bitFloor, lower, prob, cell, h0, h1, min_def]

theorem exact_epsilons :
    (∏ _j : Bool, 2 * (1/4 : ℝ)) = 1/4 ∧
    (∑ z : Bool → Bool, commonFloor (lower false) (lower true) z) =
      9/16 := by
  rw [commonFloor_mass]
  simp only [prodBits]
  norm_num [lower, prob, cell, min_def]

end SharedHiddenBit
end
end FiniteProductFloor
```

**Source connection.** `commonFloor_mass` uses exactly the distributive identity `Fintype.prod_sum` used in `RBMFiniteFloor.atom_mass` in the supplied `DoeblinFloor.lean`. `commonFloor_le` uses `Finset.prod_le_prod` as in `RBMFiniteFloor.atom_floor`. The uniform mass here is \(\prod_j 2a(j)\), the scaling in `RBMFiniteFloor.scale_fair` and `RBMFiniteFloor.mix_minorizes_fair`; the comparison is between **unnormalized** floors. For a stochastic first step, the resulting singleton inequality passes to the mixture by `RBMFiniteFloor.mix_floor`. None of these project declarations is needed as an import.

**Why the example matters.** It is the shared-hidden-bit example of `refined-product-minorization.md`, “Exact rational separations,” item 2. The code starts at the rational conditional probabilities, not at a formal evaluation of \(\sigma(\log 3)\). Summing the four columns in `exact_columns` gives the strict chain
\[
\underbrace{\tfrac14}_{\text{uniform}}
<
\underbrace{\tfrac9{16}}_{\text{product floor}}
<
\underbrace{\tfrac{11}{16}}_{\text{conditional column minima}}
<
\underbrace{\tfrac{27}{32}}_{\text{mixed column minima}} .
\]
In column \(00\), the two smallest off-probabilities occur at *different* hidden states. Their product is \(8/64\), but the smaller of the two actual row entries is \(12/64\). Thus even taking the best floor for each bit does not, in general, give the greatest common singleton floor.