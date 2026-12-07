**Verdict: no blocking mathematical issue found in the supplied patch for PR55023 at `f539a4211440167da2d808b6541fde8dd31a24b6`.** The nonreversibility proof detects a single nonzero weight, not a row sum or a change in an aggregate probability. The visible-chain reversibility proof is a separate detailed-balance argument on the correct state space. This is a source review: I did not fetch the head, compile the modules, or verify Lean kernel acceptance. Declaration names below are in `TauCeti.RestrictedBoltzmannMachine`.

### 1. Deterministic scan: the nonzero-weight hypothesis is sufficient and sharp

`BlockGibbs.lean`’s `hiddenUpdate_apply` and `visibleUpdate_apply` keep the indicated coordinate by a Dirac measure. Consequently `visibleUpdate_comp_hiddenUpdate_singleton` has the right scan order:
\[
K((v,h),(v',h'))=p(h'\mid v)\,p(v'\mid h').
\]
In particular the last factor conditions on the **new** hidden configuration, not the old one. `isReversible_hiddenUpdate` and `isReversible_visibleUpdate` establish balance for each block separately; `invariant_visibleUpdate_comp_hiddenUpdate` composes their **invariance**, not their reversibility.

The critical step in `not_isReversible_visibleUpdate_comp_hiddenUpdate` is its local assertion `hv`, quantified over **every** visible configuration. Fix the witness `i : κ`, `j : ι` in `hW`, and compare \((v,0)\) with \((v,e_i)\). Using `jointLaw_singleton_eq_mul_hiddenKernel`, balance would give
\[
a_v\,p(v\mid e_i)=a_v\,p(v\mid 0),\qquad
a_v=p_V(v)\,p(0\mid v)\,p(e_i\mid v).
\]
The cancellation is valid even in `ℝ≥0∞`: `visibleLaw_singleton_pos` and `hiddenKernel_singleton_pos` exclude zero, and `measure_ne_top` for the probability measures, followed by `ENNReal.mul_ne_top`, excludes infinity. There is no exception for a rare hidden configuration.

Equality at every visible singleton gives equality of the two conditional measures by `Measure.ext_of_singleton`. Evaluating them on `{v | v j = true}` via `visibleKernel_real_setOf_eq_true` gives
\[
\sigma(b_j+W_{ij})=\sigma(b_j).
\]
Here `visibleField_def` and `bit_def` matter: switching on **only** \(i\) removes every other row from that field, and taking the **\(j\)-coordinate event** removes any possibility of compensation by another column. `Real.sigmoid_strictMono.injective` now contradicts exactly `θ (Sum.inl (i, j)) ≠ 0`. Equality of masses for just one chosen \(v\) would not justify this argument; the code does not make that mistake.

The boundary cases also agree with the statement. If either index type is empty there is no `i,j` witness, but the corresponding configuration space is a **singleton**, not empty. More generally, if all weights vanish, even with arbitrary nonzero biases, both conditional kernels are independent of their inputs. A sweep then draws a fresh pair from the product joint law, with symmetric flux \(p(s)p(t)\). Thus replacing `hW` by `θ ≠ 0` would be false; a machine with one visible bias equal to 1 and all other parameters zero is a counterexample.

### 2. Visible chain: detailed balance survives summation over the hidden layer

`visibleChain` is `visibleKernel θ ∘ₖ hiddenKernel θ`. Summing the pair transition above over the final hidden state gives `visibleChain_singleton`, independent of the starting \(h\). In `isReversible_visibleChain`, the two singleton disintegrations rewrite each summand:
\[
p_V(v)Q(v,v')
=\sum_h p(v,h)p(v'\mid h)
=\sum_h p_H(h)p(v\mid h)p(v'\mid h).
\]
The last expression is symmetric term by term. This proves balance via `Kernel.isReversible_iff_singleton`; it does not assume that projecting a nonreversible chain makes it reversible. `visibleChain_singleton_pos` lower-bounds the sum by its all-false hidden term, which exists even when `κ` is empty. When `ι` is empty the visible chain has one state and its only transition has mass one.

**Concrete cross-check.** With one unit per layer, \(W=\log 3\), \(b=c=0\), the pair states \((0,0)\) and \((0,1)\) each have mass \(1/6\). Their forward and reverse fluxes are respectively \((1/6)(1/2)(1/4)=1/48\) and \((1/6)(1/2)(1/2)=1/24\). Yet the visible cross-fluxes are \((1/3)(5/8)=(2/3)(5/16)=5/24\). The same model therefore distinguishes the two assertions. The supplied 64-case rational computation is consistent with them, but tests only selected one-by-one machines; it neither rules out higher-dimensional cancellation nor checks any Lean proof.

### 3. Laws, proof dependencies, and roadmap scope

- `Laws.lean` defines `jointLaw` from the **energy** at inverse temperature 1 and the marginals by `map Prod.fst` and `map Prod.snd`. `jointLaw_real_singleton`, `visibleLaw_real_singleton`, and `hiddenLaw_real_singleton` use the same global normalizer. In the two private `jointLaw_real_singleton_eq_mul_*Kernel` proofs the conditional normalizer is a nonempty sum of positive exponentials, including for an empty layer. Thus `jointLaw_eq_compProd` and `map_swap_jointLaw_eq_compProd` identify the independently defined Bernoulli-product kernels with the actual conditionals, rather than assuming that identification. The swap on the hidden-first side is necessary and present.
- `visibleLaw_eq_gibbs_freeEnergy` uses `sum_exp_neg_energy_eq_exp_neg_freeEnergy` for the numerator **and** the hidden sums in the denominator. This identifies normalized measures, not just proportional weights. The `DecidableEq` instances on the explicit configuration-sum statements are enumeration requirements, not nonemptiness or parameter restrictions on the reversibility results.
- The source supports the main theorem targets of §§1.1–1.3 and §§3.1–3.2. I would narrow “covers every item” to **“covers the main theorem statements.”** The checks are not all standard-example numerics: §1.1 also calls out empty-layer identifications. Section 3.2’s irreducibility and aperiodicity follow from strict positivity (one-step access and positive self-loops), but are not separately stated declarations here. Neither omission invalidates the theorems. The gradient, quantitative mixing rate, CD bias, and representation results are not established by this patch.

**Optional follow-up:** expose the sharp criterion as an iff: the pair sweep is reversible for `jointLaw θ` iff `∀ i j, θ (Sum.inl (i, j)) = 0`. The difficult direction is already present; the converse is the constant-row argument above. That would record the arbitrary-bias and empty-layer cases in one usable theorem without making them prerequisites for this PR.