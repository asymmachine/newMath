### 1.2 Kernel, range and rank

Prove (`ker_range_rank_softmaxJacobian`) that for every `z`, with `J = diag p − ppᵀ` and
`p = softmax z`: the kernel of `J` is the span of the constant vector `1`; a vector `v` is in the
range of `J` exactly when `Σ_i v_i = 0`; and the rank of `J` is `card ι − 1` (natural
subtraction, so `0` for `card ι ≤ 1`). (The relation `J1 = 0`: Gao–Pavel, Proposition 2; the
quadratic form `vᵀJv = Σ_i p_i v_i² − (Σ_i p_i v_i)²` is a variance, zero exactly for constant
`v`: Kim–Papamakarios–Mnih, equation (7) and Appendix C, equation (13). Proved here.)

*Route.* `(Jv)_i = p_i (v_i − Σ_j p_j v_j)`. Since every `p_i > 0`, `Jv = 0` exactly when all
`v_i` equal `Σ_j p_j v_j`, that is when `v` is constant (for `card ι ≥ 1`; for empty `ι` both
sides are the zero space). Every `Jv` has coordinate sum `Σ_i p_i v_i − (Σ_i p_i)(Σ_j p_j v_j) =
0`. The rank is the dimension of the range (definition of `Matrix.rank`), which by rank–nullity
(Mathlib `LinearMap.finrank_range_add_finrank_ker`) is `card ι − 1` when `ι` is nonempty; the
hyperplane `Σ_i v_i = 0` has the same dimension and contains the range, so they are equal. For
empty `ι` everything is zero.
*Needs:* Mathlib only.

Positive semidefiniteness of `diag p − ppᵀ` is not restated: it is the covariance matrix of a
categorical trial, and Tau Ceti proves that the multinomial covariance matrix is
`n(diag p − ppᵀ)` and that covariance matrices are positive semidefinite (Scope).

**Checks.**

- `p = (1/6, 1/3, 1/2)` (the softmax of `(log 1, log 2, log 3)`): `J` has rows
  `(5/36, −1/18, −1/12)`, `(−1/18, 2/9, −1/6)`, `(−1/12, −1/6, 1/4)`, each row summing to `0`,
  and rank `2` (exact arithmetic).
- One coordinate: `J = 0`, the kernel is the whole line, which is the span of `1`, the range is
  `{0} = {v | v₀ = 0}`, and the rank is `0 = 1 − 1`.

