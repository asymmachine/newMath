### 2.5 L2 self-attention is Lipschitz

For a tied query-key matrix `W : Matrix (Fin D) (Fin m) ℝ` define the L2 weights
`l2AttentionProbs W X i = softmax (j ↦ −‖(x_i − x_j)ᵀ W‖² / √m)`, the head
`l2AttentionHead W X = P X A` with `A = W Wᵀ / √m`, and for `H` heads with matrices `W_Q^h`,
`W_V^h : Matrix (Fin D) (Fin m) ℝ` and an output matrix `W_O : Matrix (Fin H × Fin m) (Fin E) ℝ`
the map `l2MultiHeadAttention X = [f¹(X) W_V¹, …, f^H(X) W_V^H] W_O`, with `f^h` the head of
`W_Q^h`. Prove (`lipschitzWith_l2MultiHeadAttention`) that whenever `N − 1 ≤ c e^{c + 1}`,
`l2MultiHeadAttention` is Lipschitz for the sup norm with constant (for `N ≥ 1` the hypothesis
says `c ≥ φ⁻¹(N − 1)`, with `φ` as in 2.4)

    (4c + 1/√m) ‖W_Oᵀ‖∞ · max_h ‖W_Q^h‖∞ ‖W_Q^hᵀ‖∞ · max_h ‖W_V^hᵀ‖∞.

With `c = φ⁻¹(N − 1)` this is Kim–Papamakarios–Mnih's bound on `Lip_∞`, which grows like
`log N − log log N`. (Kim–Papamakarios–Mnih, Theorem 3.2 and Appendix F.2.1, stated there for
`m = D/H` and `E = D`; the proof uses neither equality.)

*Route.* (Appendix F.2.) By 1.1 and the chain rule, with `Y = X W / m^{1/4}` (rows `y_j`, so
that the weights are `softmax_j(−‖y_j − y_i‖²)`), the derivative of the head is block-wise
`J_ii = 2 A Xᵀ P^{(i)} X A + P_ii A` and
`J_ij = 2 P_ij A (x_j − x̄_i)(x_i − x_j)ᵀ A + P_ij A` for `j ≠ i` (equations (25) and (26)),
where `Xᵀ P^{(i)} X` is the covariance of 2.2 for the weights of row `i`. The sup-norm operator
norm of a block row is at most `Σ_j ‖J_ij‖∞`. With `√A = W / m^{1/4}`,
`A Xᵀ P^{(i)} X A = √A Cov(Y) √Aᵀ`, and `‖Cov(Y)‖∞ ≤ √m Tr Cov(Y) ≤ √m c` by
`|Cov_lk| ≤ σ_l σ_k`, Cauchy–Schwarz over the `m` coordinates, `Tr Cov(Y) ≤ Σ_j P_ij ‖y_j − y_i‖²`
(a variance is at most the second moment about any point) and 2.4 (Lemma F.3);
`Σ_j P_ij ‖(y_j − ȳ)(y_i − y_j)ᵀ‖∞ ≤ √m c` by `‖uvᵀ‖∞ = ‖u‖∞ ‖v‖₁`, Cauchy–Schwarz and 2.4
twice (Lemma F.4); and `Σ_j P_ij ‖A‖∞ = ‖A‖∞ ≤ ‖W‖∞ ‖Wᵀ‖∞ / √m`. Together the head has
derivative of sup-norm operator norm at most `(4c + 1/√m) ‖W‖∞ ‖Wᵀ‖∞` (inequality (33)).
Concatenation takes the maximum over heads, and right multiplication by `W_V^h` and `W_O` costs
`‖W_V^hᵀ‖∞` and `‖W_Oᵀ‖∞`. The mean value inequality (Mathlib
`lipschitzWith_of_nnnorm_fderiv_le`) turns the derivative bound into the Lipschitz bound. For
`N = 0` the domain is a single point; for `m = 0` or `H = 0` the map is `0`.
*Needs:* 1.1, 2.2, 2.4.

**Checks.**

- `N = 1`: the weights are `1`, so the map is linear in the single row `x_1`, and the bound
  with `c = 0` is
  `(1/√m) ‖W_Oᵀ‖∞ max_h ‖W_Q^h‖∞ ‖W_Q^hᵀ‖∞ max_h ‖W_V^hᵀ‖∞`; for `D = E = H = m = 1` and
  `W_Q = W_V = W_O = (1)` the map is `x ↦ x` and the bound is `1`, attained.
- *Tying matters.* Kim–Papamakarios–Mnih, Lemma F.1, show that with separate query and key
  matrices, `W_K ≠ W_Q` and `W_K` of full column rank, the map `X ↦ PX` with the L2 weights
  `P_ij ∝ exp(−‖x_iᵀW_Q − x_jᵀW_K‖² / √m)` has unbounded Jacobian, so it is not Lipschitz; this
  roadmap defines only the tied map.

