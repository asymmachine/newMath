At the supplied `Dimension.lean` head (diff blob prefix `fcd081de6938`), the product bound raises the **whole** one-dimensional constant to the \(d\)-th power. For a finite \(\ell^1\) target one can separate that constant into two factors and determine **exactly which factor is raised to the \(d\)-th power**. The supplied review JSON has no comments or reviews.

### Theorem: exact dimension-stable prefactor for \(\ell^1_N\)

Write \(E_d=\mathbb R^d\) with Euclidean volume, and let \(F_d(X)\) be the least admissible `TauCeti.FourierBound` constant for \(X\) on \(E_d\) at fixed exponents \(p,q\). Suppose \(1\le p\le q<\infty\) and there is a finite scalar Fourier bound on \(E_1\). Put \(S=F_1(\mathbb C)\). For \(N,d\ge1\), with the **sum norm** on \(X=\ell^1_N(\mathbb C)\),
\[
\boxed{\displaystyle F_d(\ell^1_N)=N^{1-1/p}\,S^d.}
\]
The formula also holds at \((p,q)=(1,\infty)\), with \(S=1\).

In particular, for \(b>0\), there is a finite \(C\) with \(F_d(\ell^1_N)\le Cb^d\) on an unbounded set of dimensions **if and only if** \(b\ge S\). At the threshold \(b=S\), the least such \(C\) is \(N^{1-1/p}\), also the least \(C\) that works in *every* positive dimension. Thus a stable prefactor cannot in general be removed, but it need not compound with dimension either.

### Proof

For finite \(p\), any admissible scalar extension on \(E_1\) is unique: compactly supported \(L^p\) functions are integrable and dense in \(L^p\), and the extension is prescribed on them. Its operator norm is therefore admissible and equals
\[
 S=\sup_{0\ne g\in L^p(E_1),\ g\ \mathrm{compactly\ supported}}
       \frac{\|\widehat g\|_q}{\|g\|_p}.
\]
Here and below compact support for an \(L^p\) class means it has such a representative. No existence of an extremizer is needed.

**Upper bound.** Apply **`TauCeti.FourierBound.pow_finrank`** with \(X=\mathbb C\), \(V=E_1\), \(W=E_d\), and \(A=S\). Its hypotheses are precisely available: the source has rank one, \(p\le q\), \(q\ne\infty\), and \(d>0\). This supplies an actual scalar operator \(T_d\) of norm at most \(S^d\) on \(E_d\). Use it coordinatewise. For \(f=(f_1,\ldots,f_N)\),
\[
\begin{aligned}
 \left\|\sum_j |T_df_j|\right\|_q
 &\le \sum_j\|T_df_j\|_q\\
 &\le S^d \sum_j\|f_j\|_p\\
 &\le S^d N^{1-1/p}
           \left(\sum_j\|f_j\|_p^p\right)^{1/p}\\
 &\le S^d N^{1-1/p}\left\|\sum_j|f_j|\right\|_p .
\end{aligned}
\]
These are, respectively, the triangle inequality, the source theorem application, finite Hölder (equality in this step for \(p=1\)), and \(\sum a_j^p\le(\sum a_j)^p\) for \(a_j\ge0\). The coordinatewise operator agrees with the vector Fourier integral on integrable inputs, since each coordinate projection commutes with that integral. Hence this is a `FourierBound`, not just a formal mixed-norm inequality. Applying `pow_finrank` to the **vector** bound instead would give the larger prefactor \(N^{d(1-1/p)}\).

**Matching lower bound.** Take any nonzero compactly supported scalar \(g\) from the supremum defining \(S\). Form
\[
 h(x)=\prod_{k=1}^d g(x_k).
\]
Product integration gives \(\|h\|_p=\|g\|_p^d\); Fubini in the Fourier integral gives \(\widehat h(\xi)=\prod_k\widehat g(\xi_k)\), so \(\|\widehat h\|_q=\|\widehat g\|_q^d\). This is the scalar product calculation underlying **`TauCeti.FourierBound.eLpNorm_fourier_mul_le_of_withLp_prod`**; the source uses `Real.fourier_prod_smul` and the product norm identity. It is the *scalar function* that is tensored, not the target space.

Choose \(R>0\) with \(g\) supported in \([-R,R]\), and \(L>2R\). Use the \(N\) coordinates of the target for the translates
\[
 f_j(x)=h(x-jLe_1),\qquad 0\le j<N.
\]
Their supports are disjoint by projection onto the first coordinate. Thus
\[
 \|f\|_{L^p(\ell^1_N)}^p=\sum_j\|f_j\|_p^p=N\|g\|_p^{dp}.
\]
In frequency space, however, translation multiplies \(\widehat h\) by a character of modulus one. At **every frequency** the \(\ell^1_N\) norm is \(N|\widehat h|\). Consequently any admissible \(A\) satisfies
\[
 N\|\widehat g\|_q^d\le A\,N^{1/p}\|g\|_p^d .
\]
Divide and take a sequence of compact tests with ratios tending to \(S\). This gives \(N^{1-1/p}S^d\le A\), as required. The two packings—disjoint in space, equal in modulus in frequency—explain why the upper estimate is sharp.

At \((1,\infty)\) use **`TauCeti.fourierBound_one_top`** and **`TauCeti.FourierBound.one_le`** directly, not `pow_finrank`, which excludes \(q=\infty\). Finally \(S>0\) by the Gaussian test below. The rate assertion follows from \(C\ge N^{1-1/p}(S/b)^d\): if \(b<S\) the right side is unbounded even along a cofinal subsequence, and if \(b\ge S\) the displayed theorem works with \(C=N^{1-1/p}\).

### Normalization, exclusions, and tests

* **Gaussian parameter and direction of the loss.** In `TauCeti.FourierBound.of_withLp_prod` the source sets `SchwartzMap.gaussian (b := π)`, not `b := 1`. With its Fourier character, let \(g_t(x)=e^{-\pi t|x|^2}\), \(t>0\); the Gaussian parameter is now \(\pi t\). Dilation of the source's self-dual \(g_1\) gives \(\widehat g_t(\xi)=t^{-d/2}g_{1/t}(\xi)\). Integrating \(|g_t|^p\) gives \((pt)^{-d/2}\) for finite \(p\); the sup norm is \(1\). Hence, with \(s^{1/s}=1\) at \(s=\infty\),
  \[
  \frac{\|\widehat g_t\|_q}{\|g_t\|_p}
    =\beta^d t^{(d/2)(1/p+1/q-1)},\qquad
  \beta=\left(\frac{p^{1/p}}{q^{1/q}}\right)^{1/2}.
  \]
  Thus in positive dimension finite scalar boundedness forces \(1/p+1/q=1\) by sending \(t\) to \(0\) or \(\infty\). At \(t=1\) the forward test is \(\beta^d\); **`TauCeti.FourierBound.of_finrank_le`** multiplies a bound in the *descending* direction by \(\beta^{-(d-m)}\) when going from \(d\) to \(m\le d\). The theorem above needs only \(S\ge\beta\), not an identification of \(S\) with \(\beta\). The latter does not follow just by testing a Gaussian.
* **A strict test of the dimension improvement.** For \(p=q=2,\ N=2\), scalar Plancherel gives \(S=1\). The exact vector bound is \(\sqrt2\) for every \(d\ge1\), not \(2^{d/2}\). An actual attaining input is the pair of indicators of \([0,1]^d\) and \(2e_1+[0,1]^d\): the input norm is \(\sqrt2\) and the output norm is \(2\) by the common Fourier modulus and scalar Plancherel.
* **An interior exponent check.** For \(p=4/3,\ q=4,\ N=16\), the prefactor is \(2\) and \(\beta^8=(4/3)^3/4=16/27\). In dimension eight the tests force \(A\ge32/27\). To use the disjoint-support construction with the Gaussian, first truncate it to \([-R,R]\). The scalar bound ensures convergence of the transforms in \(L^4\) as the truncations converge in \(L^{4/3}\). One cannot claim disjointness for translates of the untruncated Gaussian.
* **Dimension zero and zero target.** \(E_0\) is a single point of Euclidean volume one. Its Fourier map is the identity, so \(F_0(X)=1\) for nonzero \(X\); there is no direction in which to separate translates. The positive-dimensional formula would incorrectly give \(N^{1-1/p}\) there. For a subsingleton target, including \(N=0\), the best bound is \(0\) in *every* dimension by **`TauCeti.fourierBound_of_subsingleton`**.
* **\(p=\infty\).** Neither the finite-\(p\) density argument nor the PR's `of_finrank_le` is an argument at \(p=\infty\). In positive dimension, Gaussian scaling leaves only \(q=1\) as a candidate. Even that fails: the integrable bounded test \(\mathbf 1_{[0,1]}\) has Fourier modulus \(|\sin(\pi\xi)/(\pi\xi)|\), whose integral diverges (sum over \([k+1/4,k+3/4]\)). Tensoring the indicator gives the same obstruction in every positive dimension. Putting it in one target coordinate suffices for \(N\ge1\).

### Standalone Lean scalar/tensor core

The following is a Mathlib-only file targeting Lean 4.33.1. It isolates the two pointwise packing identities and the passage from the **unnormalized** tensor-test inequalities to the sharp lower constant. `I` and `O` are the input and output norms of the one-dimensional tests. In particular `tensorLower` assumes convergence of their ratios, **not** attainment of the norm. The dimension restriction enters in constructing the separated translates, not in this scalar algebra.

```lean
import Mathlib

open Filter
open scoped BigOperators Topology

namespace PackedFourier

-- At most one coordinate is nonzero at this spatial point.
theorem oneSlot {N : ℕ} (a : Fin N → ℝ) {p : ℝ} (hp : 0 < p)
    (h : ∀ i j, i ≠ j → a i = 0 ∨ a j = 0) :
    (∑ i, a i) ^ p = ∑ i, (a i) ^ p := by
  classical
  by_cases hall : ∀ i, a i = 0
  · simp [hall, Real.zero_rpow hp.ne']
  · push_neg at hall
    obtain ⟨i, hi⟩ := hall
    have hz (j : Fin N) (hji : j ≠ i) : a j = 0 :=
      (h j i hji).resolve_right hi
    have h1 : (∑ j, a j) = a i := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        exact hz j hji
      · simp
    have h2 : (∑ j, (a j) ^ p) = (a i) ^ p := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        rw [hz j hji, Real.zero_rpow hp.ne']
      · simp
    rw [h1, h2]

-- All coordinates have the same modulus at this frequency point.
theorem commonModulus {N : ℕ} (z : Fin N → ℂ) (u : ℝ)
    (h : ∀ i, ‖z i‖ = u) :
    (∑ i, ‖z i‖) = (N : ℝ) * u := by
  simp [h, nsmul_eq_mul]

theorem tensorLower {N d : ℕ} (hN : 0 < N) {p A S : ℝ}
    {I O : ℕ → ℝ} (hI : ∀ j, 0 < I j)
    (hr : Tendsto (fun j => O j / I j) atTop (𝓝 S))
    (htest : ∀ j, (N : ℝ) * (O j) ^ d ≤
      A * ((N : ℝ) ^ p⁻¹ * (I j) ^ d)) :
    ((N : ℝ) / (N : ℝ) ^ p⁻¹) * S ^ d ≤ A := by
  let M : ℝ := (N : ℝ) ^ p⁻¹
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hm : 0 < M := Real.rpow_pos_of_pos hn _
  have hj (j : ℕ) : (N : ℝ) * (O j / I j) ^ d ≤ A * M := by
    rw [div_pow, ← mul_div_assoc]
    apply (div_le_iff₀ (pow_pos (hI j) d)).2
    simpa only [M, mul_assoc] using htest j
  have ht : Tendsto (fun j => (N : ℝ) * (O j / I j) ^ d)
      atTop (𝓝 ((N : ℝ) * S ^ d)) :=
    tendsto_const_nhds.mul (hr.pow d)
  have hs : (N : ℝ) * S ^ d ≤ A * M :=
    le_of_tendsto ht (Eventually.of_forall hj)
  calc
    ((N : ℝ) / (N : ℝ) ^ p⁻¹) * S ^ d
        = ((N : ℝ) * S ^ d) / M := by dsimp [M]; ring
    _ ≤ A := (div_le_iff₀ hm).2 hs

end PackedFourier
```

Separately, the **PR-dependent** scalar upper input to the coordinatewise proof is the following specialization; its bound is on `ℂ`, deliberately not on the packed target.

```lean
import TauCeti.Analysis.Fourier.FourierType.Dimension

open scoped ENNReal NNReal

theorem packedScalarUpper {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {A : ℝ≥0} {d : ℕ} (hd : 0 < d) (hpq : p ≤ q) (hq : q ≠ ∞)
    (h : TauCeti.FourierBound ℂ (EuclideanSpace ℝ (Fin 1)) p q A) :
    TauCeti.FourierBound ℂ (EuclideanSpace ℝ (Fin d)) p q (A ^ d) := by
  simpa using
    (h.pow_finrank (W := EuclideanSpace ℝ (Fin d))
      (by simp) hpq hq (by simpa using hd))
```

The compact-test density, translation construction, and coordinatewise operator estimate are proved mathematically above, not claimed as formalized by the scalar core. No Lean compilation log was supplied, and I have not verified elaboration.