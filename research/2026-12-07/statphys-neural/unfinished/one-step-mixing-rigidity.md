**The claim is true. In fact, it suffices to test the diagonal:** \(Q(v,v)=p_V(v)\) for every \(v\) if and only if the two layers are independent. The reason is that each diagonal excess is a weighted sum of squares; dependence cannot cancel between hidden states.

### Finite data-augmentation rigidity

Write \(\pi_v=p_V(v)\), \(\rho_h=p_H(h)\), \(a_v(h)=p(h\mid v)\), and \(r_h(u)=p(u\mid h)\). Strict positivity makes both marginals positive. By the two disintegrations of the same joint law,
\[
\pi_v Q(v,u)
=\sum_h\pi_v a_v(h)r_h(u)
=\sum_h\rho_h r_h(v)r_h(u).                                      \tag{1}
\]
This is a Gram matrix, not just a symmetric flux matrix. In conditional-expectation notation, \(Tf(h)=\sum_u r_h(u)f(u)\) maps \(L^2(\pi)\) to \(L^2(\rho)\). Bayes' identity gives \(T^*g(v)=\sum_h a_v(h)g(h)\), so \(Q=T^*T\) in the convention where kernels act on functions.

Let \(\Pi(v,u)=\pi_u\). Since \(\sum_h\rho_h r_h(v)=\pi_v\) and \(\sum_h\rho_h=1\), centering (1) gives the exact identity
\[
\pi_v\bigl(Q(v,u)-\pi_u\bigr)
=\sum_h\rho_h\bigl(r_h(v)-\pi_v\bigr)\bigl(r_h(u)-\pi_u\bigr).
\]
In particular,
\[
\boxed{\quad \pi_v\bigl(Q(v,v)-\pi_v\bigr)
=\sum_h\rho_h\bigl(r_h(v)-\pi_v\bigr)^2. \quad}                    \tag{2}
\]

If every row equals \(\pi\), then every left side in (2) vanishes. Even assuming only the diagonal equalities, positivity of each \(\rho_h\) forces \(r_h(v)=\pi_v\) for every \(h,v\). Thus \(p(v,h)=\rho_h r_h(v)=\rho_h\pi_v\). Conversely, under independence \(r_h(u)=\pi_u\), so \(Q(v,u)=\pi_u\sum_h a_v(h)=\pi_u\). This proves both equivalences. Row equality is exactly one-step mixing **from every starting state**. If the rows are merely known to be identical, their common value is necessarily \(\pi\), since (1) gives stationarity.

There is also an exact scalar dependence certificate. Dividing (2) by \(\pi_v\) and summing yields
\[
\operatorname{tr}(Q)-1
=\sum_{v,h}\frac{(p(v,h)-\pi_v\rho_h)^2}{\pi_v\rho_h}
=\chi^2\!\left(p\,\middle\|\,\pi\otimes\rho\right).
\]
Thus every dependent joint has at least one **strictly excessive return probability** \(Q(v,v)>\pi_v\). The proof only needs positive marginals; individual joint entries may be zero if both conditionals are still defined on every state.

### What the source establishes, and what the Gram argument adds

In `pr55023.diff`, in namespace `TauCeti.RestrictedBoltzmannMachine`, `visibleChain_singleton` gives the sum defining \(Q\). The public `jointLaw_singleton_eq_mul_hiddenKernel` and `jointLaw_singleton_eq_mul_visibleKernel` give the Bayes substitution in (1). Indeed the proof of `isReversible_visibleChain` derives (1) as its **local** `hflux` and uses symmetry. The extra step here is to **center that same flux and use its diagonal**, not to deduce independence from reversibility. The visible chain is reversible even for dependent layers.

By contrast, `GibbsResearch.pair_balance_iff_joint_product` in `GibbsBalance.lean` assumes or concludes balance of the **systematic sweep on pairs**. Its cancellation lemma `GibbsResearch.visible_conditional_eq_of_pair_balance` uses a pair-balance equation with the visible state fixed. That equation is not the visible detailed-balance equation. Likewise, the diff's `not_isReversible_visibleUpdate_comp_hiddenUpdate` concerns the pair sweep, not \(Q\).

The Gram structure matters when interpreting finite-time mixing or eigenvalues. For this Gibbs kernel, \(Q\) is self-adjoint and positive semidefinite. If \(Q^k=\Pi\) for some \(k\ge1\), its restriction to the mean-zero subspace is self-adjoint with \(k\)-th power zero, hence is zero by diagonalization. Thus \(Q=\Pi\) already. For a strictly positive **nonreversible** chain the analogous inference fails. For example, let
\[
P=\frac1{12}\begin{pmatrix}5&5&2\\3&3&6\\4&4&4\end{pmatrix}.
\]
It is doubly stochastic but nonsymmetric, hence nonreversible for its uniform stationary law. With \(U\) the uniform-row matrix,
\[
P-U=\tfrac1{12}(1,-1,0)^{\mathsf T}(1,1,-2).
\]
The two vectors have dot product zero, so \((P-U)^2=0\); their coordinate sums vanish, so \(U(P-U)=(P-U)U=0\). Consequently \(P^2=U\) but \(P\ne U\). Vanishing nonstationary eigenvalues alone do not give one-step mixing. This is a two-step counterexample to that inference, not a nonreversible one-step reset: a kernel with every row equal to its stationary law is necessarily reversible.

### Binary RBM: zero weights, not zero biases

For the finite Boolean RBM of the diff, exact visible one-step mixing implies layer independence by (2). Fix a hidden unit \(i\) and a visible unit \(j\). Independence makes the probability of the event \(v_j=\mathrm{true}\) identical under the all-off hidden configuration and the configuration with only \(i\) on. By `TauCeti.RestrictedBoltzmannMachine.visibleKernel_real_setOf_eq_true` and `visibleField_def` in that namespace, this says
\[
\sigma(b_j)=\sigma(b_j+W_{ij}).
\]
Injectivity (`Real.sigmoid_strictMono.injective`) gives \(W_{ij}=0\). Testing one hidden bit at a time rules out any cancellation among weights. Conversely, if \(W=0\), the conditional visible law is the product of Bernoulli laws with parameters \(\sigma(b_j)\), independent of \(h\); this follows from the product formula `visibleKernel_real_singleton`. It therefore equals the visible marginal, and every row of \(Q\) equals that marginal. **Both visible and hidden biases are arbitrary.** The same criterion holds if one asks for the whole hidden-then-visible sweep to reset the pair: necessity follows by taking its visible marginal, and at zero weights both draws are fresh draws from their respective marginals.

This is different from `RBMRigidity.epsilon_eq_one_iff`. The particular minorization constant in `RBMRigidity.lean` is
\[
\epsilon=\prod_j 2\sigma\!\left(-|b_j|-\sum_i|W_{ij}|\right);
\]
its saturation requires \(W=0\) **and** all visible biases zero. For example, take one visible bit, \(W=0\), and \(b=\log 3\). Every row is exactly \((1/4,3/4)\), but \(\epsilon=2\sigma(-\log 3)=1/2\). As a separate numerical check on the trace identity, the \(Q\) in `RBMStandard.lean` has \(\operatorname{tr}(Q)-1=3/8+11/16-1=1/16\), matching the action on the one-dimensional mass-zero space in `RBMStandardVisible.signed_step`.

### Lean core

Below is standalone Lean code targeting Lean 4.33.1 with mathlib. The last lemma takes (1) as input; `w h * r h v` on its right-hand side is the hidden-side disintegration of the joint mass. The forward proof uses the Gram hypothesis **only at `v v`**.

```lean
import Mathlib.Tactic

open scoped BigOperators

namespace VisibleGram

variable {H : Type*} [Fintype H]

theorem weighted_sq_zero_iff (w x : H → ℝ) (hw : ∀ h, 0 < w h) :
    (∑ h, w h * (x h)^2) = 0 ↔ ∀ h, x h = 0 := by
  classical
  constructor
  · intro hsum i
    have hle : w i * (x i)^2 ≤ ∑ h, w h * (x h)^2 :=
      Finset.single_le_sum (f := fun h => w h * (x h)^2)
        (fun h _ => mul_nonneg (hw h).le (sq_nonneg (x h)))
        (Finset.mem_univ i)
    rw [hsum] at hle
    have hz : w i * (x i)^2 = 0 :=
      le_antisymm hle (mul_nonneg (hw i).le (sq_nonneg _))
    have hs := (mul_eq_zero.mp hz).resolve_left (ne_of_gt (hw i))
    simpa [pow_two, mul_eq_zero] using hs
  · intro hx
    simp [hx]

theorem centered_sq_sum (w x : H → ℝ) (m : ℝ)
    (hw : (∑ h, w h) = 1) (hm : (∑ h, w h * x h) = m) :
    (∑ h, w h * (x h - m)^2) = (∑ h, w h * (x h)^2) - m^2 := by
  calc
    _ = ∑ h, ((w h * (x h)^2 - (w h * x h) * (2*m)) + w h * m^2) :=
      Finset.sum_congr rfl (fun h _ => by ring)
    _ = (∑ h, w h * (x h)^2) - (∑ h, w h * x h) * (2*m)
          + (∑ h, w h) * m^2 := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul]
    _ = _ := by rw [hm, hw] <;> ring

theorem flat_iff_product_of_gram {V : Type*}
    (pi : V → ℝ) (w : H → ℝ) (r : H → V → ℝ) (Q : V → V → ℝ)
    (hpi : ∀ v, 0 < pi v) (hpos : ∀ h, 0 < w h)
    (hw : (∑ h, w h) = 1)
    (hm : ∀ v, (∑ h, w h * r h v) = pi v)
    (gram : ∀ v u, pi v * Q v u = ∑ h, w h * r h v * r h u) :
    (∀ v u, Q v u = pi u) ↔ ∀ v h, w h * r h v = w h * pi v := by
  constructor
  · intro hQ v
    have hg : pi v * Q v v = ∑ h, w h * (r h v)^2 := by
      simpa only [pow_two, mul_assoc] using gram v v
    have hz : (∑ h, w h * (r h v - pi v)^2) = 0 := by
      rw [centered_sq_sum w (fun h => r h v) (pi v) hw (hm v),
        ← hg, hQ v v] <;> ring
    have he := (weighted_sq_zero_iff w (fun h => r h v - pi v) hpos).mp hz
    intro h
    exact congrArg (fun z : ℝ => w h * z) (sub_eq_zero.mp (he h))
  · intro hp v u
    have hr (h : H) : r h u = pi u :=
      mul_left_cancel₀ (ne_of_gt (hpos h)) (hp u h)
    apply mul_left_cancel₀ (ne_of_gt (hpi v))
    calc
      pi v * Q v u = ∑ h, w h * r h v * r h u := gram v u
      _ = ∑ h, (w h * r h v) * pi u :=
        Finset.sum_congr rfl (fun h _ => by rw [hr h])
      _ = (∑ h, w h * r h v) * pi u := (Finset.sum_mul _ _ _).symm
      _ = pi v * pi u := by rw [hm v]

end VisibleGram
```

No compilation log was supplied, and I have not run this code. Its scope is the real finite-sum core, not a claimed compiled Tau Ceti kernel theorem. In particular, the diff's public singleton disintegration identities are `ENNReal` equalities; applying the core at the measure level requires passing finite singleton masses and sums to reals. The two similarly named real singleton disintegration lemmas in `Laws.lean` are marked `private`.