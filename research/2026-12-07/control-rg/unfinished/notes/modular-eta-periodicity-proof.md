The pasted `DedekindEta` module defines `ModularForm.eta`, but does **not** export an eta translation theorem. The translation law can be proved from its actual API: under \(z\mapsto z+1\), `Periodic.qParam 1 z` is unchanged, so every factor of the `tprod` is unchanged. Only `Periodic.qParam 24 z` acquires a multiplier.

This gives two results beyond a pointwise check at level 11:

* For natural \(d,a,b\), the translation multiplier of \(\eta(z)^a\eta(dz)^b\) is exactly \(\epsilon^{a+db}\), where \(\epsilon=\exp(2\pi i/24)\). For \((d,a,b)=(11,2,2)\), the exponent is **24**, so the unbundled function has period one, including in the `F11 ∘ UpperHalfPlane.ofComplex` formulation.
* The level-11 function pulls back from an explicit `disc11` with **`disc11 0 = 0` and `HasDerivAt disc11 1 0`**. This identifies the first-order term \(q\) analytically, without assuming any identity of formal power series.

**Exact import:** `import Mathlib` alone; no contribution file is needed. This is a source-based proof script, not a report of a Lean run or an external API search; neither facility is available here.

```lean
import Mathlib

open Function Complex
open UpperHalfPlane hiding I

namespace Eta11Analytic

local notation "𝕢" => Periodic.qParam

private lemma qp_add (h : ℝ) (z t : ℂ) :
    𝕢 h (z + t) = 𝕢 h z * 𝕢 h t := by
  simp only [Periodic.qParam, ← Complex.exp_add]
  congr 1 <;> ring

private lemma qp_one_one : 𝕢 1 (1 : ℂ) = 1 := by
  simpa [Periodic.qParam] using Complex.exp_two_pi_mul_I

private lemma qp24_pow (z : ℂ) : 𝕢 24 z ^ 24 = 𝕢 1 z := by
  simp only [Periodic.qParam, ← Complex.exp_nsmul, nsmul_eq_mul]
  congr 1 <;> push_cast <;> ring

noncomputable def phase : ℂ := 𝕢 24 1

lemma phase_pow24 : phase ^ 24 = 1 :=
  (qp24_pow 1).trans qp_one_one

/-- Translation of the analytic eta function. No division by eta and
no manipulation of a convergent infinite product are needed. -/
lemma eta_T (z : ℂ) :
    ModularForm.eta (z + 1) = phase * ModularForm.eta z := by
  have ht : 𝕢 1 (z + 1) = 𝕢 1 z := by
    rw [qp_add, qp_one_one, mul_one]
  simp only [ModularForm.eta, ModularForm.eta_q, ht, qp_add 24 z 1, phase]
  ring

lemma eta_T_nat (z : ℂ) (n : ℕ) :
    ModularForm.eta (z + (n : ℂ)) = phase ^ n * ModularForm.eta z := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc, eta_T (z + (n : ℂ)), ih, pow_succ]
      ring

noncomputable def etaPair (d a b : ℕ) (z : ℂ) : ℂ :=
  ModularForm.eta z ^ a * ModularForm.eta ((d : ℂ) * z) ^ b

lemma etaPair_T (d a b : ℕ) (z : ℂ) :
    etaPair d a b (z + 1) = phase ^ (a + d * b) * etaPair d a b z := by
  unfold etaPair
  rw [mul_add, mul_one, eta_T z, eta_T_nat ((d : ℂ) * z) d]
  simp only [mul_pow, pow_add, pow_mul]
  ac_rfl

lemma etaPair_periodic_of_dvd {d a b : ℕ} (h : 24 ∣ a + d * b) :
    Function.Periodic (etaPair d a b) (1 : ℂ) := by
  obtain ⟨k, hk⟩ := h
  intro z
  rw [etaPair_T, hk, pow_mul, phase_pow24, one_pow, one_mul]

noncomputable def raw11 (z : ℂ) : ℂ :=
  ModularForm.eta z ^ 2 * ModularForm.eta (11 * z) ^ 2

theorem raw11_periodic : Function.Periodic raw11 (1 : ℂ) := by
  simpa only [raw11, etaPair, Nat.cast_ofNat] using
    (etaPair_periodic_of_dvd (d := 11) (a := 2) (b := 2) (by decide))

noncomputable def F11 (τ : ℍ) : ℂ := raw11 (τ : ℂ)

/-- Period hypothesis on the precise complex-plane function used by the
upper-half-plane cusp API. -/
theorem F11_periodic_comp :
    Function.Periodic (F11 ∘ UpperHalfPlane.ofComplex) (1 : ℂ) := by
  intro z
  by_cases hz : 0 < z.im
  · have ht : 0 < (z + 1).im := by simpa using hz
    simpa only [Function.comp_apply, F11,
      UpperHalfPlane.ofComplex_apply_of_im_pos ht,
      UpperHalfPlane.ofComplex_apply_of_im_pos hz] using raw11_periodic z
  · have hz' : z.im ≤ 0 := le_of_not_gt hz
    have ht : (z + 1).im ≤ 0 := by simpa using hz'
    simp only [Function.comp_apply,
      UpperHalfPlane.ofComplex_apply_of_im_nonpos ht,
      UpperHalfPlane.ofComplex_apply_of_im_nonpos hz']

-- First-order behavior in the width-one q-coordinate.

noncomputable def eulerDisc (q : ℂ) : ℂ :=
  ∏' n : ℕ, (1 - q ^ (n + 1))

noncomputable def body11 (q : ℂ) : ℂ :=
  eulerDisc q ^ 2 * eulerDisc (q ^ 11) ^ 2

noncomputable def disc11 (q : ℂ) : ℂ := q * body11 q

private lemma qp_scale11 (h : ℝ) (z : ℂ) :
    𝕢 h (11 * z) = 𝕢 h z ^ 11 := by
  simp only [Periodic.qParam, ← Complex.exp_nsmul, nsmul_eq_mul]
  congr 1 <;> push_cast <;> ring

theorem raw11_pullback (z : ℂ) : raw11 z = disc11 (𝕢 1 z) := by
  calc
    raw11 z = 𝕢 24 z ^ 24 * body11 (𝕢 1 z) := by
      change (𝕢 24 z * eulerDisc (𝕢 1 z)) ^ 2 *
          (𝕢 24 (11 * z) * eulerDisc (𝕢 1 (11 * z))) ^ 2 =
        𝕢 24 z ^ 24 * (eulerDisc (𝕢 1 z) ^ 2 *
          eulerDisc (𝕢 1 z ^ 11) ^ 2)
      rw [qp_scale11 24 z, qp_scale11 1 z]
      ring
    _ = disc11 (𝕢 1 z) := by simp only [qp24_pow, disc11]

private lemma body11_zero : body11 0 = 1 := by
  simp [body11, eulerDisc]

/-- The disc representative has a simple zero with derivative exactly one.
The differentiability input is the actual locally uniformly convergent
Euler product theorem in DedekindEta. -/
theorem disc11_first_jet :
    disc11 0 = 0 ∧ HasDerivAt disc11 1 (0 : ℂ) := by
  have hm : (0 : ℂ) ∈ Metric.ball 0 1 := by simp
  have he : DifferentiableAt ℂ eulerDisc 0 :=
    ModularForm.differentiableOn_tprod_one_sub_pow.differentiableAt
      (Metric.isOpen_ball.mem_nhds hm)
  have he' : DifferentiableAt ℂ eulerDisc ((0 : ℂ) ^ 11) := by
    simpa using he
  have hp : DifferentiableAt ℂ (fun q : ℂ ↦ q ^ 11) 0 := by fun_prop
  have hc : DifferentiableAt ℂ (fun q : ℂ ↦ eulerDisc (q ^ 11)) 0 :=
    he'.comp 0 hp
  have hb : DifferentiableAt ℂ body11 0 :=
    (he.pow 2).mul (hc.pow 2)
  constructor
  · simp [disc11]
  · simpa [disc11, body11_zero] using
      ((hasDerivAt_id (0 : ℂ)).mul hb.hasDerivAt)

end Eta11Analytic
```

The distinction is that `raw11_pullback` is an equality of **complex values**, and `disc11_first_jet` concerns the derivative of an **infinite analytic product**. Neither evaluates an arbitrary `PowerSeries ℤ` at a complex number. Even with the simple zero proved, identifying *all* Taylor coefficients with the stabilized coefficients of the finite truncations remains a separate theorem. Period one likewise proves the translation law, not the full \(\Gamma_0(11)\) slash law or vanishing at the other cusp.