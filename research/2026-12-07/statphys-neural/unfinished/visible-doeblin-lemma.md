The useful sublemma for roadmap §4.1 is to **subtract the common lower bound from every row without normalizing the remainder**. The remainder then has row sum \(1-\varepsilon\), which is exactly the factor in the TV estimate. This proves the contraction without a Dobrushin library theorem and works unchanged at \(\varepsilon=1\).

## 1. Finite minorization and contraction

Let \(X\) be a nonempty finite set, \(Q(x,z)\) a nonnegative matrix on \(X\) with row sums one, and \(L:X\to[0,\infty)\) a common column floor:
\[
L(z)\le Q(x,z)\qquad(x,z\in X).
\]
Put \(\varepsilon=\sum_z L(z)\). Summing the inequality in any row gives \(0\le\varepsilon\le1\). If \(\varepsilon>0\), then \(u(z)=L(z)/\varepsilon\) is a probability law and
\[
Q(x,B)\ge \sum_{z\in B}L(z)=\varepsilon u(B)\qquad(B\subseteq X).
\]
Thus it suffices to prove a singleton floor; there is no separate uniformity requirement on events.

**TV convention.** For probability mass functions \(\mu,\nu\), write \(d_z=\mu(z)-\nu(z)\). Since \(\sum_z d_z=0\), the sum of the positive differences equals the sum of the absolute values of the negative differences. The event \(\{z:d_z>0\}\) attains the largest positive event difference, and its complement attains the opposite difference. Consequently
\[
D(\mu,\nu):=\max_B|\mu(B)-\nu(B)|
=\sum_z(d_z)^+
=\tfrac12\sum_z|d_z|
=1-\sum_z\min(\mu(z),\nu(z)).
\]
The last equality follows by summing \(\mu(z)-\min(\mu(z),\nu(z))=(d_z)^+\). In the roadmap's measure notation, **\(D=\texttt{tvDist}/2\)**, not `tvDist`. The corresponding equal-mass event formula is the roadmap's supplier `MeasureTheory.etvDist_eq_two_mul_iSup_sub`.

**Contraction lemma.** For any probability laws \(\mu,\nu\),
\[
D(\mu Q,\nu Q)\le (1-\varepsilon)D(\mu,\nu).
\]

**Proof.** Set \(S(x,z)=Q(x,z)-L(z)\). Then \(S\ge0\) and every row of \(S\) sums to \(1-\varepsilon\). For each \(z\),
\[
(\mu Q-\nu Q)(z)
=\sum_x d_x S(x,z)+L(z)\underbrace{\sum_x d_x}_{0}.
\]
Therefore, by the triangle inequality and interchange of finite sums,
\[
2D(\mu Q,\nu Q)
\le \sum_z\sum_x |d_x|S(x,z)
=\sum_x |d_x|\sum_z S(x,z)
=(1-\varepsilon)\,2D(\mu,\nu).
\]
Dividing by two proves the claim. If \(\varepsilon<1\), \(S/(1-\varepsilon)\) is the usual residual Markov matrix. If \(\varepsilon=1\), each nonnegative row of \(S\) sums to zero, so \(Q(x,z)=L(z)\) for every \(x,z\). There is no residual probability law to construct by division in this case. ∎

This also proves the row-distance estimate in §4.1, step 3: \(D(Q(x,\cdot),Q(y,\cdot))\le 1-\varepsilon\), either by taking point masses or by the minimum formula. Taking \(L(z)=\min_x Q(x,z)\) gives the cited column-minimum bound. The source describes that bound as an item of **SimulatedAnnealing 1.1 without a Lean declaration**. No name for it is needed here.

## 2. The product floor and the exact RBM constant

Let \(T(v,h)=p(h\mid v)\), and write the return conditional as
\[
B(h,z)=\prod_{j\in\iota}p_{hj}(z_j),\qquad z:\iota\to\mathrm{Bool}.
\]
Each binary row satisfies \(p_{hj}(0)+p_{hj}(1)=1\). Distributing the product of these sums proves \(\sum_z B(h,z)=1\): the choices of one term per factor are exactly the configurations \(z\), each appearing once. Since \(T\) has row sums one, \(Q(v,z)=\sum_h T(v,h)B(h,z)\) also has row sums one.

More generally, suppose \(0\le l_j(t)\le p_{hj}(t)\) for both bits \(t\) and every \(h\). Then
\[
L(z)=\prod_j l_j(z_j)\le B(h,z),\qquad
Q(v,z)\ge\sum_h T(v,h)L(z)=L(z).
\]
The mass of this common floor is **exactly**
\[
\varepsilon_L=\sum_z L(z)=\prod_j\bigl(l_j(0)+l_j(1)\bigr).
\]
For positive factor sums, \(L/\varepsilon_L\) is itself a product-Bernoulli law: its coordinate masses are \(l_j(t)/(l_j(0)+l_j(1))\).

For the roadmap, let \(f_{hj}=b_j+\sum_i W_{ij}\operatorname{bit}(h_i)\). Since the bits are \(0,1\),
\[
|f_{hj}|\le |b_j|+\sum_i |W_{ij}|\operatorname{bit}(h_i)
\le |b_j|+\sum_i |W_{ij}|=:A_j.
\]
Both \(f_{hj}\) and \(-f_{hj}\) are at least \(-A_j\). Thus monotonicity of the sigmoid gives a lower bound on **both** bit probabilities:
\[
p_{hj}(1)=\sigma(f_{hj})\ge a_j,\qquad
p_{hj}(0)=\sigma(-f_{hj})\ge a_j,\qquad a_j:=\sigma(-A_j).
\]
These probabilities sum to one by \(\sigma(-f)=1-\sigma(f)\). Taking \(l_j(0)=l_j(1)=a_j\) makes \(L(z)=\eta:=\prod_j a_j\) constant. With \(m=|\iota|\), the minorizing probability is \(U(z)=2^{-m}\), and
\[
\boxed{\quad \varepsilon=2^m\eta=\prod_{j\in\iota}\bigl(2\sigma(-A_j)\bigr),
\qquad Q(v,z)\ge\varepsilon U(z).\quad}
\]
The \(2\) **inside each factor** comes from summing over the two bit values, not from the TV convention. Since \(A_j\ge0\), \(0<a_j\le\sigma(0)=1/2\), so \(0<\varepsilon\le1\).

**Boundary cases.**

* With no visible units there is one visible configuration, not zero. Both products defining \(\eta,\varepsilon\) are empty products equal to one; \(Q=[1]\).
* With no hidden units there is one hidden configuration, of conditional mass one. Every row of \(Q\) is the same product law with on-probabilities \(\sigma(b_j)\). The true contraction factor is zero; the roadmap's \(1-\prod_j 2\sigma(-|b_j|)\) is valid but need not be zero.
* \(\varepsilon=1\) exactly when all \(A_j=0\): a finite product of numbers in \((0,1]\) equals one exactly when each is one, and the sigmoid is strictly increasing. Thus all visible biases and all weights vanish, with **no condition on the hidden biases**. Every row is then \(U\). This characterization includes the empty visible layer.

## 3. From the matrix lemma to `tvDist_bind_visibleChain_pow_le`

The relevant declarations in the supplied diff, in namespace `TauCeti.RestrictedBoltzmannMachine`, are:

* `Basic.lean`: `visibleKernel_real_singleton` supplies the visible product formula. `visibleKernel_singleton_pos` alone does not supply the quantitative floor.
* `BlockGibbs.lean`: `visibleChain_def` has the order `visibleKernel θ ∘ₖ hiddenKernel θ`; `visibleChain_singleton` gives the hidden mixture in **`ℝ≥0∞`**. For the real matrix above, take `toReal` of this finite sum of products: all singleton masses are finite because the rows are probabilities, hence so are all products and partial sums. The resulting entries are precisely the products of `.real` singleton masses. The same finite-additivity argument on the partition into singletons gives their row sums.
* `BlockGibbs.lean`: the `IsMarkovKernel (visibleChain θ)` instance and `isReversible_visibleChain` give stationarity of \(\pi=\texttt{visibleLaw θ}\) by `Kernel.IsReversible.invariant`. In matrix language, summing detailed balance \(\pi(x)Q(x,z)=\pi(z)Q(z,x)\) over \(x\) gives \((\pi Q)(z)=\pi(z)\).

Put \(\mu_0=\mu\) and \(\mu_{j+1}=\mu_j Q\). Each is a probability law by row normalization. Stationarity and the lemma give \(D(\mu_{j+1},\pi)\le (1-\varepsilon)D(\mu_j,\pi)\). Induction, using \(1-\varepsilon\ge0\), gives
\[
\frac{\texttt{tvDist}(\mu.\mathrm{bind}(Q^k),\pi)}{2}
\le (1-\varepsilon)^k\,\frac{\texttt{tvDist}(\mu,\pi)}{2}.
\]
Here the identification with the iterates is just finite matrix multiplication on singleton masses; on kernels it is the composition convention of `Kernel.comp_apply` and associativity `Measure.bind_bind`. The base case is the identity kernel, with \(r^0=1\) even for \(r=0\). For \(\varepsilon=1\) the distance vanishes for every \(k\ge1\), not necessarily at \(k=0\).

This is the mathematical statement targeted by roadmap **§4.1**. It does not assume `tvDist_bind_visibleChain_pow_le` already exists. The roadmap's alternative supplier **SimulatedAnnealing 1.2**, `tvDist_bind_le_dobrushinCoeff_mul`, is unnecessary for this proof. As a consequence for §4.2, if \(0\le\psi\le1\), then \(\sum_z\psi(z)d_z\le\sum_z(d_z)^+=D\), and exchanging the laws bounds the absolute value. Applying this to a `condStat` coordinate under \(\mu_k,\pi\) introduces **no additional factor of two**.

## 4. Lean-ready finite-matrix proofs

These are **new local proof candidates**, not names attributed to Tau Ceti. They use real matrices as functions and keep the measure-to-matrix conversion outside the algebra. No compilation logs were supplied; the scripts are not claimed to have been checked against the PR's Mathlib revision.

```lean
import Mathlib

open scoped BigOperators

namespace RBMFiniteFloor

section Cube
variable {I : Type*} [Fintype I] [DecidableEq I]

def atom (p : I → Bool → ℝ) (z : I → Bool) : ℝ :=
  ∏ j, p j (z j)

-- Mass of a product of arbitrary binary factors, not just probability factors.
theorem atom_mass (p : I → Bool → ℝ) :
    (∑ z : I → Bool, atom p z) = ∏ j, ∑ t : Bool, p j t := by
  classical
  simp [atom, Finset.prod_univ_sum]

theorem atom_sum_one (p : I → Bool → ℝ)
    (hp : ∀ j, (∑ t : Bool, p j t) = 1) :
    (∑ z : I → Bool, atom p z) = 1 := by
  rw [atom_mass]
  simp [hp]

theorem atom_floor (l p : I → Bool → ℝ)
    (hl : ∀ j t, 0 ≤ l j t) (hp : ∀ j t, l j t ≤ p j t)
    (z : I → Bool) : atom l z ≤ atom p z := by
  classical
  exact Finset.prod_le_prod (fun j _ => hl j (z j)) (fun j _ => hp j (z j))

theorem fair_sum_one :
    (∑ z : I → Bool, atom (fun _ _ => (1/2 : ℝ)) z) = 1 := by
  apply atom_sum_one
  intro j
  norm_num [nsmul_eq_mul]

-- epsilon times the fair product atom is the constant pointwise floor.
theorem scale_fair (a : I → ℝ) (z : I → Bool) :
    (∏ j, 2 * a j) * atom (fun _ _ => (1/2 : ℝ)) z =
      atom (fun j _ => a j) z := by
  classical
  unfold atom
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun j _ => by ring)

end Cube

section Mixture
variable {X H Z : Type*} [Fintype H]

def mix (T : X → H → ℝ) (B : H → Z → ℝ) (x : X) (z : Z) : ℝ :=
  ∑ h, T x h * B h z

theorem mix_sum_one [Fintype Z] (T : X → H → ℝ) (B : H → Z → ℝ)
    (ht : ∀ x, (∑ h, T x h) = 1) (hb : ∀ h, (∑ z, B h z) = 1)
    (x : X) : (∑ z, mix T B x z) = 1 := by
  classical
  unfold mix
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hb, mul_one, ht]

theorem mix_floor (T : X → H → ℝ) (B : H → Z → ℝ) (L : Z → ℝ)
    (ht0 : ∀ x h, 0 ≤ T x h) (ht1 : ∀ x, (∑ h, T x h) = 1)
    (hb : ∀ h z, L z ≤ B h z) (x : X) (z : Z) :
    L z ≤ mix T B x z := by
  classical
  calc
    L z = (∑ h, T x h) * L z := by rw [ht1 x, one_mul]
    _ = ∑ h, T x h * L z := by rw [Finset.sum_mul]
    _ ≤ mix T B x z :=
      Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hb h z) (ht0 x h)

-- The roadmap minorization, with sigmoid analysis isolated in `ha` and `hp`.
theorem mix_minorizes_fair {I : Type*} [Fintype I] [DecidableEq I]
    (T : X → H → ℝ) (p : H → I → Bool → ℝ) (a : I → ℝ)
    (ht0 : ∀ x h, 0 ≤ T x h) (ht1 : ∀ x, (∑ h, T x h) = 1)
    (ha : ∀ j, 0 ≤ a j) (hp : ∀ h j t, a j ≤ p h j t)
    (x : X) (z : I → Bool) :
    (∏ j, 2 * a j) * atom (fun _ _ => (1/2 : ℝ)) z ≤
      mix T (fun h => atom (p h)) x z := by
  rw [scale_fair]
  exact mix_floor T (fun h => atom (p h)) (fun w => atom (fun j _ => a j) w)
    ht0 ht1 (fun h w => atom_floor _ _ (fun j _ => ha j) (hp h) w) x z

end Mixture

section Remainder
variable {X Z : Type*} [Fintype Z]

theorem normalized_floor (L : Z → ℝ) (h : (∑ z, L z) ≠ 0) :
    (∑ z, L z / (∑ w, L w)) = 1 := by
  rw [← Finset.sum_div, div_self h]

theorem remainder_mass (Q : X → Z → ℝ) (L : Z → ℝ)
    (hq : ∀ x, (∑ z, Q x z) = 1) (x : X) :
    (∑ z, (Q x z - L z)) = 1 - ∑ z, L z := by
  rw [Finset.sum_sub_distrib, hq x]

theorem normalized_remainder (Q : X → Z → ℝ) (L : Z → ℝ)
    (hq : ∀ x, (∑ z, Q x z) = 1) (h : (∑ z, L z) < 1) (x : X) :
    (∑ z, (Q x z - L z) / (1 - ∑ w, L w)) = 1 := by
  rw [← Finset.sum_div, remainder_mass Q L hq x,
    div_self (sub_ne_zero.mpr (ne_of_gt h))]

-- Cancellation for the TV proof; no hypothesis epsilon < 1.
theorem cancel_floor [Fintype X] (d : X → ℝ) (hd : (∑ x, d x) = 0)
    (Q : X → Z → ℝ) (L : Z → ℝ) (z : Z) :
    (∑ x, d x * (Q x z - L z)) = ∑ x, d x * Q x z := by
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hd, zero_mul, sub_zero]

end Remainder

theorem sigmoid_bit_floor {f A : ℝ} (hf : |f| ≤ A) (t : Bool) :
    Real.sigmoid (-A) ≤ Real.sigmoid (if t then f else -f) := by
  apply Real.sigmoid_strictMono.monotone
  obtain ⟨hlo, hhi⟩ := abs_le.mp hf
  cases t <;> simp <;> linarith

end RBMFiniteFloor
```

In `mix_minorizes_fair`, normalization of \(p\) is **not** a missing premise: it is unnecessary for the inequality. For the Markov conclusion use `atom_sum_one` on each conditional followed by `mix_sum_one`; entrywise nonnegativity follows from nonnegative factors. Likewise `remainder_mass` is an identity without order assumptions; nonnegativity of the remainder follows separately from `sub_nonneg.mpr` applied to the floor. This separation leaves the finite triangle inequality as the only estimate after `cancel_floor` in the TV proof. The code does not purport to formalize the `ℝ≥0∞` singleton conversion or the measure-level kernel-power induction.

## 5. Exact checks and a sharper product floor

For the standard example \(W=\log 3,\ b=c=0\), the hidden and visible conditional matrices (states ordered \(0,1\)) are both
\[
T=B=\begin{pmatrix}1/2&1/2\\1/4&3/4\end{pmatrix}.
\]
Multiplication gives
\[
Q=\begin{pmatrix}3/8&5/8\\5/16&11/16\end{pmatrix},
\qquad \pi=(1/3,2/3).
\]
The off-diagonal fluxes are both \(5/24\). The roadmap floor is \(L=(1/4,1/4)\), so \(\varepsilon=1/2\). Subtracting \(L\) and dividing by \(1/2\) yields residual rows \((1/4,3/4)\) and \((1/8,7/8)\), both normalized. The actual column minima of \(Q\) are \(5/16,5/8\), of sum \(15/16\). Indeed a signed row \((s,-s)\) is sent to \((s/16,-s/16)\), so the **exact** contraction factor is \(1/16\), not \(1/2\). From \(\delta_0\),
\[
D(\delta_0 Q,\pi)=|3/8-1/3|=1/24,\qquad
(1-\varepsilon)D(\delta_0,\pi)=\tfrac12\cdot\tfrac23=\tfrac13.
\]
In unhalved `tvDist` units these two numbers are \(1/12\) and \(2/3\), respectively.

The general product lemma also gives a refinement without computing \(Q\). Set
\[
f_j^- = b_j+\sum_i\min(0,W_{ij}),\qquad
f_j^+ = b_j+\sum_i\max(0,W_{ij}).
\]
Every field lies in \([f_j^-,f_j^+]\) by bounding each \(W_{ij}\operatorname{bit}(h_i)\) separately. Hence \(l_j(1)=\sigma(f_j^-)\) and \(l_j(0)=\sigma(-f_j^+)\) are valid bit floors, each at least \(a_j\). In the example these give \(L=(1/4,1/2)\), of mass \(3/4\), and thus factor \(1/4\) even before taking the mixture. This distinguishes three quantities: the roadmap's **uniform** minorization mass \(1/2\), a stronger **product** minorization mass \(3/4\), and the **mixed-row** common mass \(15/16\). Only the first is `minorizationConst` as specified in §4.1.