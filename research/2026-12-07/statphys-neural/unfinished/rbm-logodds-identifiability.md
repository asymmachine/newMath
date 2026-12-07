Let \(p(v,h)=(\texttt{jointLaw}\ \theta).\mathrm{real}\{(v,h)\}\). Write \(0_V,0_H\) for the all-false configurations, \(e_j\) for the visible configuration with only \(j\) true, and \(f_i\) for the hidden configuration with only \(i\) true. Then the identity, with the visible index **second** in the weight coordinate, is
\[
\boxed{\displaystyle
\frac{p(e_j,f_i)\,p(0_V,0_H)}
     {p(e_j,0_H)\,p(0_V,f_i)}
=\exp\!\big(\theta(\mathrm{Sum.inl}(i,j))\big).}
\]
These are four atoms of the **full joint law**, not four atoms of the marginal law of \((v_j,h_i)\).

### Proof and independence criterion

All Tau Ceti theorem references in this proof are in `TauCeti.RestrictedBoltzmannMachine`. Set \(W_{ij}=\theta(\mathrm{Sum.inl}(i,j))\), and denote the visible and hidden biases by \(b_j,c_i\). By `energy_def`, the following is the table of **negative** energies:
\[
\begin{array}{c|cc}
 -E & 0_H & f_i\\ \hline
 0_V & 0 & c_i\\
 e_j & b_j & W_{ij}+b_j+c_i .
\end{array}
\]
Indeed, at \((e_j,f_i)\) the only surviving term of the double sum is the term indexed by \((i,j)\); with either layer off the entire double sum vanishes. The bias sums select the indicated singleton terms.

By `jointLaw_real_singleton`, each cell mass is the exponential of its entry divided by the same \(Z=\sum_{v,h}\exp(-E(v,h))\). This is a finite sum of positive terms containing the term \(1\) at \((0_V,0_H)\). Thus \(Z>0\), and the off-diagonal product is strictly positive (also directly by `jointLaw_real_singleton_pos`). Before dividing, we have
\[
 p(e_j,f_i)p(0_V,0_H)
 =\frac{\exp(W_{ij})\exp(b_j)\exp(c_i)}{Z^2}
 =\exp(W_{ij})\,p(e_j,0_H)p(0_V,f_i).
\]
This proves the boxed identity.

**The layers are independent if and only if every \(W_{ij}=0\).** Here independence means the measure equality
\[
 \texttt{jointLaw}\ \theta
 =(\texttt{visibleLaw}\ \theta).\mathrm{prod}(\texttt{hiddenLaw}\ \theta);
\]
`visibleLaw_def` and `hiddenLaw_def` identify these factors as the two projection marginals.

* If the layers are independent, write \(p(v,h)=p_V(v)p_H(h)\). The two diagonal products of the displayed rectangle are equal: each is \(p_V(e_j)p_V(0_V)p_H(f_i)p_H(0_H)\). Hence its odds ratio is \(1\). The identity gives \(\exp(W_{ij})=1=\exp(0)\), so \(W_{ij}=0\) by injectivity, for each \(i,j\).
* Conversely, suppose all weights vanish. Put \(a(v)=\exp(\sum_j b_j\,\mathrm{bit}(v,j))\) and \(d(h)=\exp(\sum_i c_i\,\mathrm{bit}(h,i))\). By `energy_def`, \(\exp(-E(v,h))=a(v)d(h)\). With \(A=\sum_v a(v)>0\) and \(D=\sum_h d(h)>0\), finite distributivity gives \(Z=AD\). The row and column masses are \(a(v)D/Z\) and \(A d(h)/Z\), respectively (`visibleLaw_real_singleton`, `hiddenLaw_real_singleton`). Their product is \(a(v)d(h)/Z=p(v,h)\). Singleton masses determine a measure on this finite configuration space, proving the measure equality.

Thus **one anchored rectangle per weight suffices**; there is no need to test all minors of the joint table. Empty index types need no exception: the weight condition is then vacuous, and the corresponding configuration space still has its all-off element. Neither direction uses a logarithm, a conditional kernel, `GibbsResearch.pair_balance_iff_joint_product`, or `not_isReversible_visibleUpdate_comp_hiddenUpdate`.

The full-atom qualification matters. For example, take two units per layer, zero biases, \(W_{11}=0\), and the other three weights equal to \(\log 2\). For \(x=v_1,y=h_1\), summing over \(s=v_2,t=h_2\) gives unnormalized marginal mass
\[
 \sum_{s,t\in\{0,1\}}2^{ys+ts+tx}=1+2^x+2^y+2^{x+y+1}.
\]
The marginal odds ratio is \(5\cdot13/(8\cdot8)=65/64\), whereas the anchored joint-atom odds ratio is exactly \(1\).

### Lean candidates

The first file is standalone with Mathlib; the second is the Tau Ceti adapter, importing the first as `RBMRectangle`. The adapter states the result for `jointLaw` itself, not for an abstract table assumed to satisfy a balance hypothesis. These are Lean 4.33.1 **candidates**; no compilation logs are available.

**`RBMRectangle.lean`**

```lean
import Mathlib

open scoped BigOperators

namespace RBMRectangle

-- Multiplicative identity first: no cancellation hypothesis needed here.
theorem exp_cross (w b c z : ℝ) :
    (Real.exp (w + b + c) / z) * (Real.exp 0 / z) =
      Real.exp w * ((Real.exp b / z) * (Real.exp c / z)) := by
  simp only [Real.exp_add, Real.exp_zero, div_eq_mul_inv] <;> ring

theorem ratio_of_cross {n q w : ℝ} (hq : q ≠ 0)
    (hc : n = Real.exp w * q) : n / q = Real.exp w := by
  rw [hc]
  field_simp [hq]

theorem zero_of_flat {n q w : ℝ} (hq : q ≠ 0)
    (hr : n / q = Real.exp w) (hf : n = q) : w = 0 := by
  rw [hf, div_self hq] at hr
  apply Real.exp_strictMono.injective
  simpa only [Real.exp_zero] using hr.symm

-- A normalized outer product equals the product of its normalized
-- row and column sums, exactly in the form of the Laws.lean formulas.
theorem outer_marginals {V H : Type*} [Fintype V] [Fintype H]
    (a : V → ℝ) (d : H → ℝ)
    (ha : (∑ u, a u) ≠ 0) (hd : (∑ k, d k) ≠ 0) (v : V) (h : H) :
    a v * d h / (∑ u, ∑ k, a u * d k) =
      ((∑ k, a v * d k) / (∑ u, ∑ k, a u * d k)) *
      ((∑ u, a u * d h) / (∑ u, ∑ k, a u * d k)) := by
  have row (u : V) : (∑ k, a u * d k) = a u * (∑ k, d k) :=
    (Finset.mul_sum _ _ _).symm
  have col (k : H) : (∑ u, a u * d k) = (∑ u, a u) * d k :=
    (Finset.sum_mul _ _ _).symm
  have total : (∑ u, ∑ k, a u * d k) = (∑ u, a u) * (∑ k, d k) := by
    calc
      _ = ∑ u, a u * (∑ k, d k) := Finset.sum_congr rfl fun u _ => row u
      _ = _ := (Finset.sum_mul _ _ _).symm
  rw [total, row, col]
  field_simp [ha, hd] <;> ring

end RBMRectangle
```

**Tau Ceti adapter**

```lean
import RBMRectangle
import TauCeti.Probability.RestrictedBoltzmannMachine.Laws

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace TauCeti.RestrictedBoltzmannMachine.Rectangle

def off (α : Type*) : α → Bool := fun _ => false

def on {α : Type*} [DecidableEq α] (t : α) : α → Bool :=
  fun s => decide (s = t)

private theorem bit_off {α : Type*} (s : α) :
    bit (off α) s = 0 := by
  simp [off, bit_def]

private theorem sum_on {α : Type*} [Fintype α] [DecidableEq α]
    (a : α → ℝ) (t : α) :
    (∑ s, a s * bit (on t) s) = a t := by
  calc
    _ = a t * bit (on t) t :=
      Finset.sum_eq_single t
        (fun s _ hst => by simp [on, bit_def, hst])
        (by simp)
    _ = _ := by simp [on, bit_def]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

abbrev cell (θ : Params ι κ) (v : ι → Bool) (h : κ → Bool) : ℝ :=
  (jointLaw θ).real {(v, h)}

section Corners

variable [DecidableEq ι] [DecidableEq κ]

theorem cross (θ : Params ι κ) (i : κ) (j : ι) :
    cell θ (on j) (on i) * cell θ (off ι) (off κ) =
      Real.exp (θ (Sum.inl (i, j))) *
        (cell θ (on j) (off κ) * cell θ (off ι) (on i)) := by
  let w : ℝ := θ (Sum.inl (i, j))
  let b : ℝ := θ (Sum.inr (Sum.inl j))
  let c : ℝ := θ (Sum.inr (Sum.inr i))
  have s00 : -energy θ (off ι) (off κ) = 0 := by
    simp [energy_def, bit_off]
  have s10 : -energy θ (on j) (off κ) = b := by
    simp [energy_def, bit_off, sum_on, b]
  have s01 : -energy θ (off ι) (on i) = c := by
    simp [energy_def, bit_off, sum_on, c]
  have s11 : -energy θ (on j) (on i) = w + b + c := by
    simp only [energy_def, sum_on, w, b, c] <;> ring
  simp only [cell, jointLaw_real_singleton, s11, s00, s10, s01]
  exact RBMRectangle.exp_cross w b c _

private theorem offDiag_ne (θ : Params ι κ) (i : κ) (j : ι) :
    cell θ (on j) (off κ) * cell θ (off ι) (on i) ≠ 0 :=
  mul_ne_zero (jointLaw_real_singleton_pos θ (on j, off κ)).ne'
    (jointLaw_real_singleton_pos θ (off ι, on i)).ne'

theorem odds (θ : Params ι κ) (i : κ) (j : ι) :
    (cell θ (on j) (on i) * cell θ (off ι) (off κ)) /
        (cell θ (on j) (off κ) * cell θ (off ι) (on i)) =
      Real.exp (θ (Sum.inl (i, j))) :=
  RBMRectangle.ratio_of_cross (offDiag_ne θ i j) (cross θ i j)

end Corners

private theorem prod_cell (θ : Params ι κ) (v : ι → Bool) (h : κ → Bool) :
    ((visibleLaw θ).prod (hiddenLaw θ)).real {(v, h)} =
      (visibleLaw θ).real {v} * (hiddenLaw θ).real {h} := by
  simp only [measureReal_def, ← Set.singleton_prod_singleton,
    Measure.prod_prod, ENNReal.toReal_mul]

theorem jointLaw_eq_prod_iff_weights_zero (θ : Params ι κ) :
    jointLaw θ = (visibleLaw θ).prod (hiddenLaw θ) ↔
      ∀ (i : κ) (j : ι), θ (Sum.inl (i, j)) = 0 := by
  classical
  constructor
  · intro hind i j
    have hp (v : ι → Bool) (h : κ → Bool) :
        cell θ v h = (visibleLaw θ).real {v} * (hiddenLaw θ).real {h} := by
      change (jointLaw θ).real {(v, h)} = _
      rw [hind, prod_cell]
    apply RBMRectangle.zero_of_flat (offDiag_ne θ i j) (odds θ i j)
    simp only [hp] <;> ring
  · intro hw
    let a (v : ι → Bool) : ℝ :=
      Real.exp (∑ j, θ (Sum.inr (Sum.inl j)) * bit v j)
    let d (h : κ → Bool) : ℝ :=
      Real.exp (∑ i, θ (Sum.inr (Sum.inr i)) * bit h i)
    have sep (v : ι → Bool) (h : κ → Bool) :
        Real.exp (-energy θ v h) = a v * d h := by
      dsimp only [a, d]
      rw [← Real.exp_add]
      apply congrArg Real.exp
      simp [energy_def, hw] <;> ring
    have ha : (∑ v, a v) ≠ 0 :=
      (Finset.sum_pos (fun v _ => show 0 < a v from Real.exp_pos _)
        Finset.univ_nonempty).ne'
    have hd : (∑ h, d h) ≠ 0 :=
      (Finset.sum_pos (fun h _ => show 0 < d h from Real.exp_pos _)
        Finset.univ_nonempty).ne'
    refine Measure.ext_of_measureReal_singleton fun ⟨v, h⟩ => ?_
    rw [prod_cell, jointLaw_real_singleton, visibleLaw_real_singleton,
      hiddenLaw_real_singleton]
    simp only [sep]
    exact RBMRectangle.outer_marginals a d ha hd v h

end TauCeti.RestrictedBoltzmannMachine.Rectangle
```