The sharp condition is **zero cross-layer weights**, not zero parameters. The intermediate API result below identifies pair-sweep reversibility with factorization of every joint atom. This lets the weight theorem reuse `not_isReversible_visibleUpdate_comp_hiddenUpdate` in one direction and use the supplied generic theorem in the other.

### Lean module candidate

This targets the declarations in the supplied diff and assumes the supplied `GibbsBalance.lean` is importable as `GibbsBalance`. I have no compilation log for this integration module. In particular, it uses the **public** ENNReal disintegration theorems from `Laws.lean`, not its private real-valued lemmas.

```lean
import GibbsBalance
import TauCeti.Probability.RestrictedBoltzmannMachine.BlockGibbs
import TauCeti.Probability.Kernel.Invariance
import TauCeti.MeasureTheory.Measure.Prod

noncomputable section

open MeasureTheory ProbabilityTheory

namespace TauCeti.RestrictedBoltzmannMachine

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem sum_real_atoms {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsProbabilityMeasure μ] :
    ∑ x : X, μ.real {x} = 1 := by
  classical
  have e : ∫⁻ _ : X, (1 : ENNReal) ∂μ = 1 := by simp
  rw [lintegral_fintype] at e
  have s : ∑ x : X, μ {x} = 1 := by simpa only [one_mul, mul_one] using e
  simpa [measureReal_def, ENNReal.toReal_sum, measure_ne_top] using
    congrArg ENNReal.toReal s

private theorem finite_eq_iff_real_eq {a b : ENNReal} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    a = b ↔ a.toReal = b.toReal := by
  refine ⟨congrArg ENNReal.toReal, fun e ↦ ?_⟩
  simpa only [ENNReal.ofReal_toReal ha, ENNReal.ofReal_toReal hb] using
    congrArg ENNReal.ofReal e

private theorem joint_atom (θ : Params ι κ) (v : ι → Bool) (h : κ → Bool) :
    (jointLaw θ).real {(v, h)} = (visibleLaw θ).real {v} * (hiddenKernel θ v).real {h} := by
  simpa only [measureReal_def, ENNReal.toReal_mul] using
    congrArg ENNReal.toReal (jointLaw_singleton_eq_mul_hiddenKernel θ v h)

/-- Pair-sweep reversibility is exactly factorization of the joint atoms. -/
theorem isReversible_visibleUpdate_comp_hiddenUpdate_iff_joint_atoms (θ : Params ι κ) :
    (visibleUpdate θ ∘ₖ hiddenUpdate θ).IsReversible (jointLaw θ) ↔
      ∀ v h, (jointLaw θ).real {(v, h)} = (visibleLaw θ).real {v} * (hiddenLaw θ).real {h} := by
  classical
  have bayes (v : ι → Bool) (h : κ → Bool) :
      (visibleLaw θ).real {v} * (hiddenKernel θ v).real {h} =
        (hiddenLaw θ).real {h} * (visibleKernel θ h).real {v} := by
    simpa only [measureReal_def, ENNReal.toReal_mul] using congrArg ENNReal.toReal
      ((jointLaw_singleton_eq_mul_hiddenKernel θ v h).symm.trans
        (jointLaw_singleton_eq_mul_visibleKernel θ v h))

  have alg := GibbsResearch.pair_balance_iff_joint_product
    (fun v ↦ (visibleLaw θ).real {v}) (fun h ↦ (hiddenLaw θ).real {h})
    (fun v h ↦ (hiddenKernel θ v).real {h}) (fun h v ↦ (visibleKernel θ h).real {v})
    (visibleLaw_real_singleton_pos θ) (hiddenLaw_real_singleton_pos θ)
    (fun v h ↦ ENNReal.toReal_pos (hiddenKernel_singleton_pos θ v h).ne' (measure_ne_top _ _))
    (sum_real_atoms (hiddenLaw θ)) (fun v ↦ sum_real_atoms (hiddenKernel θ v)) bayes

  have fin (x y : (ι → Bool) × (κ → Bool)) :
      jointLaw θ {x} * (visibleUpdate θ ∘ₖ hiddenUpdate θ) x {y} ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  have flux (x y : (ι → Bool) × (κ → Bool)) :=
    finite_eq_iff_real_eq (fin x y) (fin y x)
  simp only [Kernel.isReversible_iff_singleton, flux]
  simpa only [Prod.forall, measureReal_def, visibleUpdate_comp_hiddenUpdate_singleton,
    jointLaw_singleton_eq_mul_hiddenKernel, ENNReal.toReal_mul] using alg

theorem isReversible_visibleUpdate_comp_hiddenUpdate_iff_weights_zero (θ : Params ι κ) :
    (visibleUpdate θ ∘ₖ hiddenUpdate θ).IsReversible (jointLaw θ) ↔
      ∀ (i : κ) (j : ι), θ (Sum.inl (i, j)) = 0 := by
  classical
  constructor
  · intro hr i j
    by_contra hn
    exact not_isReversible_visibleUpdate_comp_hiddenUpdate hn hr
  · intro hw
    apply (isReversible_visibleUpdate_comp_hiddenUpdate_iff_joint_atoms θ).2
    intro v h
    have c (u : ι → Bool) : (hiddenKernel θ u).real {h} = (hiddenKernel θ v).real {h} := by
      simp [hiddenKernel_real_singleton, hiddenField_def, hw]
    have hm : (hiddenLaw θ).real {h} = (hiddenKernel θ v).real {h} := calc
      _ = ∑ u, (jointLaw θ).real {(u, h)} := by
        rw [hiddenLaw_def, Measure.map_snd_real_singleton]
      _ = ∑ u, (visibleLaw θ).real {u} * (hiddenKernel θ v).real {h} :=
        Finset.sum_congr rfl fun u _ ↦ by rw [joint_atom, c u]
      _ = _ := by rw [← Finset.sum_mul, sum_real_atoms, one_mul]
    rw [joint_atom, hm]

/-- Covers either empty unit type, including both empty. -/
theorem isReversible_visibleUpdate_comp_hiddenUpdate_of_empty_weights
    [IsEmpty (κ × ι)] (θ : Params ι κ) :
    (visibleUpdate θ ∘ₖ hiddenUpdate θ).IsReversible (jointLaw θ) :=
  (isReversible_visibleUpdate_comp_hiddenUpdate_iff_weights_zero θ).2
    fun i j ↦ isEmptyElim (i, j)

end TauCeti.RestrictedBoltzmannMachine
```

### Version-independent proof

Let \(V=\mathrm{Bool}^{\iota}\), \(H=\mathrm{Bool}^{\kappa}\), and set
\[
B(v,h)=e^{-E_\theta(v,h)},\qquad
R_v=\sum_h B(v,h),\qquad C_h=\sum_v B(v,h),\qquad
Z=\sum_v R_v=\sum_h C_h .
\]
The last equality interchanges two finite sums. Both configuration spaces contain the all-off function, even when a unit type is empty. Thus each row and column sum and \(Z\) are finite and strictly positive.

**Normalization and disintegration.** The joint atom is \(J(v,h)=B(v,h)/Z\) by `jointLaw_real_singleton`. Projection sums atoms over a fiber, giving \(p(v)=R_v/Z\) and \(q(h)=C_h/Z\), precisely `visibleLaw_real_singleton` and `hiddenLaw_real_singleton`. The existing kernels have atoms
\[
A_v(h)=B(v,h)/R_v,\qquad D_h(v)=B(v,h)/C_h
\]
by `hiddenKernel_real_singleton_eq_exp_div` and `visibleKernel_real_singleton_eq_exp_div`. Consequently \(\sum_h q(h)=1\), \(\sum_h A_v(h)=1\), and likewise \(\sum_v p(v)=\sum_v D_h(v)=1\). Cancellation of the positive row or column sum gives, at **every** pair,
\[
p(v)A_v(h)=J(v,h)=q(h)D_h(v).
\]
There are no exceptional conditioning states. In Lean the same normalizations follow by integrating \(1\) against the respective probability measures; the same cancellations are already packaged as `jointLaw_singleton_eq_mul_hiddenKernel` and `jointLaw_singleton_eq_mul_visibleKernel`.

**Pair balance.** For a move \((v,h)\to(u,k)\), the intermediate state must be \((v,k)\). The transition atom is therefore \(A_v(k)D_k(u)\), as stated by `visibleUpdate_comp_hiddenUpdate_singleton`. By `Kernel.isReversible_iff_singleton`, reversibility says exactly that \(J(v,h)A_v(k)D_k(u)\) equals the reverse flux for every pair. Passing to reals preserves **and reflects** these equalities: each flux is a product of finite masses, and `ofReal` recovers a finite ENNReal from its `toReal`. Substitution of the first disintegration now gives precisely the left side of `GibbsResearch.pair_balance_iff_joint_product`. Its positivity, normalization and Bayes hypotheses were verified above. Its conclusion identifies reversibility with \(J(v,h)=p(v)q(h)\) for all \(v,h\). On these finite spaces this is also equality of the joint measure with the product measure, since the two agree on every singleton.

**Which parameters factorize?** There is a direct check of necessity independent of the source's sigmoid argument. Fix actual coordinates \(i,j\); let \(e_i,e_j\) be the corresponding one-hot hidden and visible configurations. From `energy_def`, writing \(W_{ij}=\theta(\mathrm{Sum.inl}(i,j))\), the four-atom ratio is
\[
\frac{J(e_j,e_i)J(0,0)}{J(e_j,0)J(0,e_i)}
=\frac{\exp(b_j+c_i+W_{ij})}{\exp(b_j)\exp(c_i)}
=\exp(W_{ij}).
\]
All denominators are positive and the factors \(Z^{-2}\) cancel. For product atoms the same ratio is \(1\); hence \(W_{ij}=0\). The module uses the already-proved coordinate obstruction `not_isReversible_visibleUpdate_comp_hiddenUpdate` for this implication.

Conversely, if every \(W_{ij}=0\), `hiddenField_def` gives `hiddenField θ v i` equal to the hidden bias \(c_i\), independent of \(v\). By `hiddenKernel_real_singleton`, the **whole** hidden conditional atom is then a common value \(a(h)\), not just a collection of common one-unit marginals. Summing the disintegration over \(v\) gives
\[
q(h)=\sum_v J(v,h)=\sum_v p(v)a(h)=a(h).
\]
Thus \(J(v,h)=p(v)q(h)\), proving reversibility by the concrete atom criterion. Neither bias vector had to vanish.

If either unit type is empty, there is no weight coordinate, so the converse applies vacuously. The empty layer has **one configuration**, not zero configurations: its conditional atom is the empty product \(1\). The sweep then draws the nonempty layer from its bias law and keeps the unique empty configuration; if both layers are empty it is the unique one-state chain. This criterion concerns the **pair sweep** only: `isReversible_visibleChain` in the supplied `BlockGibbs.lean` holds without the weight restriction.