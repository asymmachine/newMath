### 2.1 The derivative of attention

Define the scores `attentionScores Q K i j = (Σ_k Q_ik K_jk) / √d` of queries
`Q : Fin N → Fin d → ℝ` against keys `K : Fin M → Fin d → ℝ`, the weights
`attentionProbs Q K i = softmax (attentionScores Q K i)`, and attention
`attention Q K V i c = Σ_j P_ij V_jc` with values `V : Fin M → Fin e → ℝ`. Define the forward
derivative `attentionDeriv Q K V dQ dK dV = P dV + (P ⊙ (dS − rowsum(P ⊙ dS) 1ᵀ)) V` with
`dS = attentionScores dQ K + attentionScores Q dK`, and the backward maps

- `attentionBackScores = P ⊙ (dO Vᵀ − rowsum(P ⊙ dO Vᵀ) 1ᵀ)`,
- `attentionBackQ = attentionBackScores · K / √d`, `attentionBackK = attentionBackScoresᵀ Q / √d`,
- `attentionBackV = Pᵀ dO`.

Prove (`hasFDerivAt_attention`) that `(Q, K, V) ↦ attention Q K V` is differentiable at every
point, that its derivative in the direction `(dQ, dK, dV)` is `attentionDeriv Q K V dQ dK dV`,
and that for every output cotangent `dO : Fin N → Fin e → ℝ`

    Σ_{i,c} attentionDeriv(dQ, dK, dV)_ic dO_ic
      = Σ dQ ⊙ attentionBackQ + Σ dK ⊙ attentionBackK + Σ dV ⊙ attentionBackV,

so the backward maps are the transpose of the derivative. (Vaswani et al., §3.2.1, equation (1),
for the map; the derivative is 1.1 and the chain rule. Proved here.)

*Route.* The scores are bilinear in `(Q, K)` (Mathlib `IsBoundedBilinearMap.hasFDerivAt`), each
row of weights is the softmax of a row of scores (1.1 and the chain rule `HasFDerivAt.comp`), and
`(P, V) ↦ PV` is bilinear; the product rule gives `P dV + dP V` with
`dP_ij = P_ij (dS_ij − Σ_l P_il dS_il)`. The transpose identity is a rearrangement of finite
sums (`Finset.sum_comm`, `Finset.mul_sum`): `Σ_{i,c} (P dV)_ic dO_ic = Σ_{j,c} dV_jc (Pᵀ dO)_jc`,
and `Σ_{i,c} (dP V)_ic dO_ic = Σ_{i,j} dS_ij (attentionBackScores)_ij`, which splits into the
`dQ` and `dK` parts. Compositions of layers then follow from the chain rule; generic
reverse-mode differentiation is not treated here (Scope).
*Needs:* 1.1.

**Checks.**

- `M = 1`: the weights are `1`, attention is `V` repeated in every row, `attentionDeriv` is `dV`
  repeated, and `attentionBackQ = attentionBackK = 0`.
- `d = 0`: the scores are `0`, the weights are uniform, and attention is the mean of the value
  rows; `attentionBackQ` and `attentionBackK` are empty.

