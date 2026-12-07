### 3.1 Dobrushin's criterion

- **Dobrushin's coefficient** (`dobrushinCoeff`): `c_{ij} = sup` over pairs `ω, ω'` that agree
  off `j` of the total variation distance of the laws of the spin at `i`,
  `sup_{A ⊆ S} |γ_{{i}}(σ_i ∈ A|ω) − γ_{{i}}(σ_i ∈ A|ω')|`, in `ℝ≥0∞` (Friedli–Velenik, p. 288,
  with half their `ℓ¹` distance).
- **Dobrushin's uniqueness theorem** (`existsUnique_isGibbs_of_dobrushin`): a quasilocal
  specification with `sup_i ∑_j c_{ij} < 1` has exactly one Gibbs probability measure. This
  adapts Friedli–Velenik, Theorem 6.31, p. 288, whose `ℓ¹` coefficient makes their hypothesis
  twice as strong.
- **Oscillation bound** (`dobrushinCoeff_gibbsKernel_le`): for an absolutely summable potential
  and `i ≠ j`, `c_{ij} ≤ ½ ∑_{B ∋ i, j} δ(Φ_B)`, with `δ` the oscillation `Potential.osc`. This
  adapts Friedli–Velenik, Theorem 6.35, p. 292, which proves the `ℓ¹` form `∑_{B ∋ i,j} δ(Φ_B)`.
- **High temperature** (`existsUnique_isGibbsFamily_of_highTemperature`): if
  `∑_{B ∋ i} (|B| − 1) ‖Φ_B‖∞ ≤ b` for every `i`, `β ≥ 0` and `2βb < 1`, the potential `βΦ` has
  exactly one Gibbs measure (Friedli–Velenik, Corollary 6.37, p. 293, as stated there).

*Proof route.* Friedli–Velenik's proof of Theorem 6.31 (pp. 288–290) goes through with the
total variation of the Conventions. In Lemma 6.34 they replace a function `f` of the spin at `j`
by `f − m` with `m` the value at `+`; taking `m` as the midpoint of the range halves the bound
and gives the coefficient here. For the oscillation bound, the single-site kernels at `ω` and
`ω'` differ by the tilt `e^{−D}` with `D` the change of energy, whose oscillation is at most
`2 ∑_{B ∋ i,j} δ(Φ_B)`. A tilt of oscillation `r` moves total variation by at most
`tanh(r/4) ≤ r/4`. The high-temperature corollary follows from `δ(βΦ_B) ≤ 2β‖Φ_B‖∞` and from
counting, for each `B ∋ i`, the `|B| − 1` sites `j ≠ i` in `B`.

*Needs:* 2.1, 2.2.

