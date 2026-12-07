import Mathlib.Tactic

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

#print axioms PackedFourier.tensorLower
