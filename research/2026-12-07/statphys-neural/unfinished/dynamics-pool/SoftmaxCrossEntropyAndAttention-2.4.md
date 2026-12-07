### 2.4 The Gaussian-weight variance bound

Prove (`sum_softmax_mul_sq_le`, `isGreatest_sum_softmax_mul_sq`) that for points
`y_1, …, y_N` in `EuclideanSpace ℝ (Fin m)`, an index `i` and the weights
`P_j = softmax_j(−‖y_j − y_i‖²)`,

    Σ_j P_j ‖y_j − y_i‖² ≤ c   whenever   N − 1 ≤ c e^{c + 1},

and that for `m ≥ 1` and `c e^{c + 1} = N − 1` the value `c` is the largest value of the
left side over all choices of the points. So the best bound is `φ⁻¹(N − 1)` with
`φ(c) = c e^{c + 1}`, which is at most `log N`. (Kim–Papamakarios–Mnih, Lemma F.2.
Proved here, by a different route.)

*Route.* With `z_j = ‖y_j − y_i‖²` and `z_i = 0`, the claim is
`Σ_{j≠i} (z_j − c) e^{−z_j} ≤ c`. For every real `u`, `u ≤ e^{u − 1}` (Mathlib
`Real.add_one_le_exp`), so `(t − c) e^{−t} = e^{−1−c} (t − c) e^{−(t − c − 1)} ≤ e^{−1−c}`; the
sum is at most `(N − 1) e^{−1−c} ≤ c`. Equality: put `y_i = 0` and every other `y_j` at distance
`√(1 + c)` from it; then the left side is `(N − 1)(1 + c) e^{−1−c} / (1 + (N − 1) e^{−1−c})`,
which is `c` when `(N − 1) e^{−1−c} = c`. Since `i` exists, `N ≥ 1`, and the hypothesis forces
`c ≥ 0`.
*Needs:* Mathlib only.

**Checks.**

- `N = 1`: the sum is `0` and `c = 0`.
- `N = 2`: `φ⁻¹(1) ≈ 0.27846`, attained at distance `√(1.27846)`.
- *`m ≥ 1` is needed for attainment.* For `m = 0` all points coincide and the sum is `0`,
  below `φ⁻¹(N − 1) > 0` for `N ≥ 2`.

