### 2.2 Self-attention and the covariance form of its Jacobian

For a bilinear form `A : Matrix (Fin D) (Fin D) ℝ` and a value matrix
`B : Matrix (Fin D) (Fin E) ℝ`, define the weights
`selfAttentionProbs A X i = softmax (j ↦ x_iᵀ A x_j)` of the rows `x_i` of
`X : Fin N → Fin D → ℝ`, self-attention `selfAttention A B X i = Σ_j P_ij x_jᵀ B`, and the
covariance `attentionCovariance A X i = Σ_j P_ij x_j x_jᵀ − x̄_i x̄_iᵀ` with
`x̄_i = Σ_j P_ij x_j`. Prove (`selfAttention_eq_and_fderiv`):

- for weight matrices `W_Q, W_K : Matrix (Fin D) (Fin k) ℝ`,
  `attention (X W_Q) (X W_K) (X B) = selfAttention ((√k)⁻¹ • W_Q W_Kᵀ) B X`;
- `selfAttention A B` is differentiable at every `X`, and its derivative in the direction `H`
  (rows `h_i`) is, in row `i`,

      Σ_j P_ij h_jᵀ B + h_iᵀ A Cov_i B + Σ_j P_ij (x_iᵀ A h_j) (x_j − x̄_i)ᵀ B,

  with `Cov_i = attentionCovariance A X i`.

(Kim–Papamakarios–Mnih, Appendix C, equations (12) and (13), where the softmax argument is
`x_jᵀ A x_i`, so their `A` is the transpose of the `A` here, and the values are `X`. Proved here
for value matrices `B`.)

*Route.* The first clause: `(x_iᵀ W_Q)(x_jᵀ W_K)ᵀ / √k = x_iᵀ ((√k)⁻¹ W_Q W_Kᵀ) x_j`,
including `k = 0`, where both sides are `0`. The second: the derivative of the score
`x_iᵀ A x_j` in the direction `H` is `h_iᵀ A x_j + x_iᵀ A h_j`; by 1.1 the derivative of row `i`
of the output is `Σ_j P_ij h_jᵀ B + Σ_j P_ij (δs_ij)(x_j − x̄_i)ᵀ B` (using `Σ_j P_ij = 1`), and
`Σ_j P_ij x_j (x_j − x̄_i)ᵀ = Cov_i` turns the `h_i` part into `h_iᵀ A Cov_i B`.
*Needs:* 1.1.

**Checks.**

- `N = 1`: `P = 1`, `Cov = 0`, the third term vanishes, and the derivative is `H B`.
- `Cov_i` is the covariance matrix of the rows of `X` under the probability vector `P_i·`; for
  `D = 1` it is the variance `Σ_j P_ij x_j² − x̄_i²`.

