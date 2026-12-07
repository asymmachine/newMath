import Mathlib.Tactic

namespace PR55036Scalar

open Set

theorem budget (d : ℕ) {r t q V M₀ M₁ A N e D K : ℝ}
    (hr : 0 < r) (ht : 0 ≤ t)
    (he : e ≤ (q / r) ^ d * M₀ * (r ^ d * V * A))
    (hD : D ≤ (q / r) ^ (d + 1) * M₁ * (r ^ d * V * A))
    (hk : K ≤ e + t * N + t * D) :
    K ≤ t * N + q ^ d * V * (M₀ + (t / r) * q * M₁) * A := by
  calc
    K ≤ e + t * N + t * D := hk
    _ ≤ (q / r) ^ d * M₀ * (r ^ d * V * A) + t * N +
        t * ((q / r) ^ (d + 1) * M₁ * (r ^ d * V * A)) := by
          linarith [mul_le_mul_of_nonneg_left hD ht]
    _ = _ := by
          simp only [pow_succ, div_pow]
          field_simp [hr.ne'] <;> ring

theorem fullCutoff (d : ℕ) {r t V M₀ M₁ A N K : ℝ}
    (hr : 0 < r) (ht : 0 ≤ t) (hzero : K ≤ N)
    (hm : ∀ q : ℝ, 1 / 2 < q → ∃ e D : ℝ,
      e ≤ (q / r) ^ d * M₀ * (r ^ d * V * A) ∧
      D ≤ (q / r) ^ (d + 1) * M₁ * (r ^ d * V * A) ∧
      K ≤ e + t * N + t * D) :
    K ≤ min N (t * N + (1 / 2 : ℝ) ^ d * V *
      (M₀ + (t / r) * (1 / 2) * M₁) * A) := by
  let S : Set ℝ :=
    {q | K ≤ t * N + q ^ d * V * (M₀ + (t / r) * q * M₁) * A}
  have hc : IsClosed S := by
    dsimp [S]
    apply isClosed_le <;> fun_prop
  have hi : Ioi (1 / 2 : ℝ) ⊆ S := by
    intro q hq
    obtain ⟨e, D, he, hD, hk⟩ := hm q hq
    exact budget d hr ht he hD hk
  have hx : (1 / 2 : ℝ) ∈ closure (Ioi (1 / 2 : ℝ)) := by
    simpa only [closure_Ioi, mem_Ici] using (le_rfl : (1 / 2 : ℝ) ≤ 1 / 2)
  exact le_min hzero ((closure_minimal hi hc) hx)

end PR55036Scalar

#print axioms PR55036Scalar.fullCutoff
