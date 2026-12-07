### 1.5 Cross-entropy: minimizers

Prove (`isMinOn_crossEntropy_iff`) that for a probability vector `y` (`y ≥ 0`, `Σ_i y_i = 1`):

- a score vector `z` minimizes `crossEntropy y` over all of `ι → ℝ` if and only if
  `softmax z = y`;
- `crossEntropy y` has a minimizer if and only if every `y_i` is positive; in particular it has
  none for a one-hot label on at least two classes.

(Goodfellow–Bengio–Courville, §3.13, pp. 72–73: the cross-entropy is the entropy plus the
Kullback–Leibler divergence, equation (3.51), and the divergence of discrete distributions is
nonnegative and zero exactly for equal distributions; §6.2.1.1, p. 175: the cross-entropy cost of
models that cannot represent a probability of zero or one usually has no minimum. Nair,
Section 1: softmax values never lie on the boundary of the simplex. Proved here.)

*Route.* With `s = softmax z`, `crossEntropy y z = Σ_i negMulLog(y_i) + Σ_i y_i log(y_i / s_i)`:
for `y_i > 0`, `log(y_i / s_i) = log y_i − log s_i`, and terms with `y_i = 0` vanish on both
sides. With `klFun r = r log r + 1 − r` (Mathlib `InformationTheory.klFun`),
`Σ_i y_i log(y_i / s_i) = Σ_i s_i klFun(y_i / s_i)` because `Σ_i s_i (1 − y_i / s_i) = 1 − 1 = 0`;
each term is nonnegative and is zero exactly when `y_i = s_i` (`InformationTheory.klFun_nonneg`,
`InformationTheory.klFun_eq_zero_iff`). So `crossEntropy y z ≥ Σ_i negMulLog(y_i)`, with equality
exactly when `softmax z = y`. The value `Σ_i negMulLog(y_i)` is the infimum: let `k` be the number
of `i` with `y_i = 0` and take `z_i = log y_i` where `y_i > 0` and `z_i = −T` elsewhere; then
`Σ_j exp(z_j) = 1 + k e^{−T}` and `crossEntropy y z − Σ_i negMulLog(y_i) = log(1 + k e^{−T}) → 0`.
Hence `z` is a minimizer exactly when `softmax z = y`. Since every `softmax(z)_i > 0`, this is
impossible when some `y_i = 0`; when every `y_i > 0`, `z = (log y_i)_i` gives `softmax z = y`.
*Needs:* Mathlib only.

The identity of the route and the value of the infimum are not targets. The finite identity
(cross-entropy equals entropy plus divergence) and the lower bound by the entropy are
StatisticalLearningTheory 1.3 (its logarithmic-loss identity), applied with
`q = softmax z`; 1.5 adds the equality case and the non-attainment. In measure-theoretic form, on
a finite type with the uniform reference measure, they are the cases of Tau Ceti's
change-of-reference identity for exponentially tilted measures
(`TauCeti.klDiv_tilted_neg_add_ofReal_neg_log`) and of its
Donsker–Varadhan formula (`TauCeti.klDiv_eq_iSup_integral_sub_log_integral_exp`): `softmax z`
is the uniform probability measure tilted by `z − max_j z_j`, a nonpositive vector with the same
softmax (Scope).

**Checks.**

- One-hot `y = e_0` on three classes and `z = (T, 0, 0)`: the cross-entropy is
  `log(1 + 2e^{−T}) > 0`, tending to `0` as `T → ∞`; there is no minimizer.
- `y = (1/5, 3/10, 1/2)` and `z = (log y_i + 7)_i`: `softmax z = y`, so `z` is a minimizer, and
  the minimum is the entropy `−Σ y_i log y_i`.
- One class: `y = (1)`, `softmax z = (1)` and the cross-entropy is `0` for every `z`, so every `z`
  is a minimizer.
- No class: there is no probability vector, and the statement is empty.

