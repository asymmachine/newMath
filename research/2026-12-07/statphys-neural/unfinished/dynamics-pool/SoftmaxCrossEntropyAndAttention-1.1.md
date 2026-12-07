### 1.1 The softmax Jacobian

Define `softmax z i = exp(z i) / Σ_j exp(z j)` and `softmaxJacobian p = diag p − ppᵀ`
(`Matrix.diagonal p − Matrix.vecMulVec p p`). Prove (`hasFDerivAt_softmax`) that for every finite
type `ι` and every `z : ι → ℝ`,

    HasFDerivAt softmax (toContinuousLinearMap (toLin' (softmaxJacobian (softmax z)))) z,

that is, `∂ softmax(z)_i / ∂ z_j = p_i (δ_ij − p_j)` with `p = softmax z`. (Gao–Pavel,
Proposition 2, with `λ = 1`; Kim–Papamakarios–Mnih, Appendix A.)

*Route.* Coordinatewise: `z ↦ exp(z i)` and `z ↦ Σ_j exp(z j)` have derivatives
`exp(z i) e_iᵀ` and `Σ_j exp(z j) e_jᵀ` (Mathlib `HasFDerivAt.exp`, `HasFDerivAt.fun_sum`,
`hasFDerivAt_apply`); the denominator is positive when `ι` is nonempty, so the quotient rule
(`HasFDerivAt.mul` with `hasFDerivAt_inv`) gives the row `p_i e_iᵀ − p_i pᵀ`; assemble with
`hasFDerivAt_pi'`. For empty `ι` both sides are the zero map. Tau Ceti's
`TauCeti.Probability.hasFDerivAt_logisticNormalChart_coords` is this computation for the map
`z ↦ (e^{z_j} / (1 + Σ_k e^{z_k}))_j` on the coordinates other than a reference category, and
its proof runs the same way.
*Needs:* Mathlib only.

**Checks.**

- `z = 0` on `Fin 4`: `p = (1/4, 1/4, 1/4, 1/4)`; the diagonal entries are `3/16` and the
  off-diagonal entries `−1/16`.
- One coordinate: `softmax z = 1` for every `z`, and `diag p − ppᵀ = 1 − 1 = 0`.

