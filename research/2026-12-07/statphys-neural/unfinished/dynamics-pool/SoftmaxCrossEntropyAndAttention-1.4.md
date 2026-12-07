### 1.4 Cross-entropy: gradient and convexity

Define the cross-entropy `crossEntropy y z = −Σ_i y_i log(softmax z i)` of scores `z` against a
label vector `y : ι → ℝ`. Prove (`hasFDerivAt_crossEntropy_convexOn`) that for every `y` and `z`
the cross-entropy is differentiable in `z` with gradient `(Σ_j y_j) softmax(z) − y`, and that
when `Σ_j y_j ≥ 0` it is a convex function of `z` on all of `ι → ℝ`; a label may have negative
coordinates. (Goodfellow–Bengio–Courville,
§6.2.2.3, equation (6.30): `log softmax(z)_i = z_i − log Σ_j exp(z_j)`; Gao–Pavel,
Proposition 1 and Lemma 4: the softmax is the gradient of `lse(z) = log Σ_j exp(z_j)`, which is
convex. Proved here for general `y`.)

*Route.* By (6.30), `crossEntropy y z = (Σ_j y_j) lse(z) − Σ_i y_i z_i` (for empty `ι` both sides
are `0`). The derivative of `lse` is `softmax` (Mathlib `HasFDerivAt.log` of the positive sum,
with the derivative of the sum from 1.1's route), which gives the gradient. `lse` is convex: for
`0 < t < 1`, Hölder's inequality with exponents `1/t` and `1/(1 − t)` (Mathlib
`Real.inner_le_Lp_mul_Lq`) applied to `e^{t a_i}` and `e^{(1 − t) b_i}` gives
`Σ_i e^{t a_i + (1 − t) b_i} ≤ (Σ_i e^{a_i})^t (Σ_i e^{b_i})^{1 − t}`; take logarithms. A
nonnegative multiple of a convex function minus a linear function is convex.
*Needs:* Mathlib only.

For every `y` the gradients at `z` and `w` differ by `(Σ_j y_j)(softmax z − softmax w)`, so by
1.3 the gradient is `|Σ_j y_j|/2`-Lipschitz for the sup and the Euclidean norm; for a
probability vector `y` the constant is `1/2`.

**Checks.**

- *`Σ_j y_j ≥ 0` is needed for convexity.* For `y = (−1, 0)` the cross-entropy is
  `z₀ − log(e^{z₀} + e^{z₁})`; at `(0, 0)`, `(2, 0)`, `(4, 0)` its values are `−log 2`,
  `2 − log(e² + 1) ≈ −0.127` and `4 − log(e⁴ + 1) ≈ −0.018`, and `−0.127 > (−0.693 − 0.018)/2`.
- A label with a negative coordinate and nonnegative sum, `y = (2, −1)`: the cross-entropy is
  `lse(z) − 2z₀ + z₁`, convex.
- One-hot `y = e_k`: the gradient is `softmax(z) − e_k`, the formula of the book (Scope).
- `y = (1, 1)` (not a probability vector): the gradient at `z = 0` is `2(1/2, 1/2) − (1, 1) = 0`.

