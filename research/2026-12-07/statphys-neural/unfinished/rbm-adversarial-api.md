**Verdict:** I find no mathematical counterexample or circular dependency in the supplied source for `f539a4211440167da2d808b6541fde8dd31a24b6`. There is a stronger check than enumeration: **each individual weight is recoverable from four directed stationary fluxes of the pair sweep**, regardless of all the other weights and biases. This also explains which smaller tests can miss nonreversibility. I audited the supplied text; I did not independently fetch the commit, rerun the reported 64 and 81 cases, or compile Lean.

### A four-flux certificate for one weight

Write \(H_v(h)=p(h\mid v)\), \(V_h(v)=p(v\mid h)\), and \(\pi(v,h)=p(v,h)\), using real masses. Fix indices \(i,j\). Let \(0_H,e_i\) be the all-off and \(i\)-only hidden configurations; define \(0_V,e_j\) similarly. For each \(v\), let \(F(v)\) be the stationary flux from \((v,0_H)\) to \((v,e_i)\), and \(B(v)\) the reverse flux.

By `visibleUpdate_comp_hiddenUpdate_singleton` and `jointLaw_singleton_eq_mul_hiddenKernel`,
\[
 F(v)=a_v V_{e_i}(v),\qquad B(v)=a_v V_{0_H}(v),\qquad
 a_v=p_V(v)H_v(0_H)H_v(e_i)>0.
\]
The conditioning in the last factor is on the **destination hidden state**. Define \(S(h)=\sum_u\exp(-E(u,h))\). By `visibleKernel_real_singleton_eq_exp_div` and `energy_def`,
\[
 \log\frac{F(v)}{B(v)}
 =\log\frac{S(0_H)}{S(e_i)}+c_i+\sum_\ell W_{i\ell}\operatorname{bit}(v_\ell).
\]
All logs are of positive finite reals. Subtracting at two visible configurations gives the exact identity
\[
 \boxed{\quad
 \log\frac{F(e_j)}{B(e_j)}-\log\frac{F(0_V)}{B(0_V)}=W_{ij}.
 \quad}
\]
Thus, if \(W_{ij}\ne0\), at least one of **two specified state pairs** violates balance. In fact at least one absolute log flux ratio is at least \(|W_{ij}|/2\); this is a relative imbalance, not a lower bound on absolute probability flow. The hidden flip selects the row and the visible difference selects the column. No assumption on signs, distinct biases, or other entries is involved.

**Why testing only the all-off visible state is insufficient.** Take two visible units, one hidden unit, \(a=\log 2\), visible biases \((0,a)\), and weight row \((a,-a)\). Switching on the hidden unit exchanges the visible fields from \((0,a)\) to \((a,0)\). The two visible conditional normalizers after removing the hidden bias factor are both \((1+1)(1+2)=6\). Consequently \(F(00)/B(00)=F(11)/B(11)=1\), but \(F(10)/B(10)=2\) and \(F(01)/B(01)=1/2\). This is a genuine cancellation for a *particular comparison*, not for the kernel. The PR avoids it: `not_isReversible_visibleUpdate_comp_hiddenUpdate` proves its local `hv` for **every** \(v\), then tests the event `{v | v j = true}`. The reported finite checks, including the opposing-sign cases, are consistent with both arguments.

### Proof and Lean API audit

- **Singleton extensionality is used in two different forms.** In `not_isReversible_visibleUpdate_comp_hiddenUpdate`, `hv` is equality of ENNReal masses, and `Measure.ext_of_singleton hv` needs to identify the two *measures* `visibleKernel θ h₁` and `visibleKernel θ h₀`, not two kernels or just two coordinate expectations. This is valid: the configuration space is finite with measurable singletons, so each event is a disjoint union of its points. Rewriting the measures in `visibleKernel_real_setOf_eq_true` is then legitimate. In `jointLaw_eq_compProd`, `map_swap_jointLaw_eq_compProd`, and `visibleLaw_eq_gibbs_freeEnergy`, the proof instead uses `Measure.ext_of_measureReal_singleton`. Here finiteness of the masses matters: `toReal` alone does not distinguish infinity from zero. The objects compared are probabilities (including a probability composed with a Markov kernel). The swap proof also uses the correct preimage: the hidden-first atom \((h,v)\) pulls back to \((v,h)\).
- **ENNReal cancellation has both guards.** In the local proof of `hv`, `visibleLaw_singleton_pos` and `hiddenKernel_singleton_pos` give `ha : a ≠ 0`. Separately, `measure_ne_top` on the three probability masses and two uses of `ENNReal.mul_ne_top` give `ha' : a ≠ ⊤`. The equation supplied to `(ENNReal.mul_right_inj ha ha').1` has the common factor on the **left**: `a * x = a * y`. Neither guard is redundant for that cancellation rule; e.g. \(\top\cdot1=\top\cdot2\). The `ring` steps around `hflux` need only reassociation and permutation after unfolding `a`, not subtraction or division in ENNReal.
- **No disintegration is assumed to prove itself.** `jointLaw` is defined from `gibbs` and `energy`; the marginals are projection maps. In `Laws.lean`, the private `jointLaw_real_singleton_eq_mul_hiddenKernel` and `jointLaw_real_singleton_eq_mul_visibleKernel` use the marginal sum formulas and the independently proved `*_real_singleton_eq_exp_div` formulas from `Basic.lean`. Their local `hZ` is the **fiber** normalizer, exactly the factor being canceled in \((S/Z)(q/S)=q/Z\). Both \(S\) and \(Z\) are positive sums of exponentials. Only **after** real-atom extensionality establishes the measure identities do the public `jointLaw_singleton_eq_mul_hiddenKernel` and `jointLaw_singleton_eq_mul_visibleKernel` read off the ENNReal atoms. Likewise, `invariant_visibleUpdate_comp_hiddenUpdate` composes invariance, not reversibility. `isReversible_visibleChain` proves its own balance: the flux is \(\sum_h p_H(h)V_h(v)V_h(v')\), symmetric term by term.
- **Empty indices do not produce empty configuration sums.** `Fin 0 → Bool` has one element. A product *over units* of an empty layer is 1; a sum *over configurations* of that layer has one summand. This accounts for `Finset.prod_pos` in `hiddenKernel_singleton_pos` / `visibleKernel_singleton_pos`, `Finset.univ_nonempty` in the fiber-normalizer proofs, and the all-false witness in `visibleChain_singleton_pos`. With either layer empty the sweep refreshes the nonempty layer from its marginal; with both empty its sole transition has mass 1. There cannot be an `i,j` witness for `hW` in either case.
- **Elaboration surface, not demonstrated errors.** The steps where the precise library API matters are the finite-measure and measurable-singleton instances for extensionality, the orientation of the cancellation equation above, and the `Measure.dirac_prod` / `lintegral_map` rewrite in `visibleUpdate_comp_hiddenUpdate_singleton` (the mapped hidden state must be \(g\mapsto(v,g)\)). The resulting mathematical integrand is \(1_{g=h'}V_g(v')\), giving the claimed atom. Also distinguish enumerating `κ → Bool` in `visibleChain_singleton`, whose statement supplies `[DecidableEq κ]`, from comparing two such functions for equality, which can be decided coordinatewise over a `Fintype`. I see no basis in the supplied text for calling any of these a compilation failure.

### Sharp scope and a Lean regression module

For the stated finite, real-parameter RBM at inverse temperature **1**, the pair sweep is reversible **iff every weight coordinate vanishes**. The PR states the nonzero-weight obstruction. For the converse, when all weights vanish the two fields depend only on biases, so both conditionals are constant in their inputs. Then \(\pi=p_V\otimes p_H\), a sweep has row \(\pi\) from every starting state, and the flux is \(\pi(s)\pi(t)\). In particular `θ ≠ 0` is **not** a valid replacement for `hW`: a nonzero visible bias suffices for a counterexample. Nor is this a temperature-independent obstruction for unscaled weights: at inverse temperature zero the Gibbs law and its matching conditionals would be uniform.

Here is a **proposed, uncompiled** standalone check. Rather than invoke the nonreversibility theorem on an impossible empty-layer hypothesis, it proves the converse by two atom-factorization rewrites and specializes it in both empty directions. The helper is new to the check, not a claimed PR declaration. The explicit invariance import avoids relying on re-export of a proof-only helper.

```lean
import TauCeti.Probability.RestrictedBoltzmannMachine.BlockGibbs
import TauCeti.Probability.Kernel.Invariance

open MeasureTheory ProbabilityTheory
open TauCeti.RestrictedBoltzmannMachine

private theorem rev_of_zero_weights {ι κ : Type*} [Fintype ι] [Fintype κ]
    (θ : Params ι κ) (z : ∀ (i : κ) (j : ι), θ (Sum.inl (i, j)) = 0) :
    (visibleUpdate θ ∘ₖ hiddenUpdate θ).IsReversible (jointLaw θ) := by
  classical
  have H (v w : ι → Bool) : hiddenKernel θ v = hiddenKernel θ w := by
    simp [hiddenKernel_apply, hiddenField_def, z]
  have V (h g : κ → Bool) : visibleKernel θ h = visibleKernel θ g := by
    simp [visibleKernel_apply, visibleField_def, z]
  refine Kernel.isReversible_iff_singleton.2 fun ⟨v, h⟩ ⟨w, g⟩ ↦ ?_
  rw [visibleUpdate_comp_hiddenUpdate_singleton, visibleUpdate_comp_hiddenUpdate_singleton]
  calc
    jointLaw θ {(v, h)} * (hiddenKernel θ v {g} * visibleKernel θ g {w})
        = jointLaw θ {(v, g)} * (hiddenKernel θ v {h} * visibleKernel θ g {w}) := by
            simp only [jointLaw_singleton_eq_mul_hiddenKernel] <;> ac_rfl
    _ = jointLaw θ {(w, g)} * (hiddenKernel θ v {h} * visibleKernel θ g {v}) := by
            simp only [jointLaw_singleton_eq_mul_visibleKernel] <;> ac_rfl
    _ = _ := by rw [H v w, V g h]

example {ι : Type*} [Fintype ι] (θ : Params ι (Fin 0)) :
    (visibleUpdate θ ∘ₖ hiddenUpdate θ).IsReversible (jointLaw θ) :=
  rev_of_zero_weights θ fun i _ ↦ Fin.elim0 i

example {κ : Type*} [Fintype κ] (θ : Params (Fin 0) κ) :
    (visibleUpdate θ ∘ₖ hiddenUpdate θ).IsReversible (jointLaw θ) :=
  rev_of_zero_weights θ fun _ j ↦ Fin.elim0 j

example {ι : Type*} [Fintype ι] (θ : Params ι (Fin 0))
    (v : ι → Bool) (h : Fin 0 → Bool) : (hiddenKernel θ v).real {h} = 1 := by
  simp [hiddenKernel_real_singleton]
```

The first two `calc` equalities do not use zero weights: they exchange the hidden endpoints at fixed \(v\), then the visible endpoints at fixed \(g\). It is precisely the **last** equality, identifying reverse-order conditionals with forward-order ones, that uses the parameter restriction.