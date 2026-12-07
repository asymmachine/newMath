**Export the coefficient theorem in the H2 module where `f11_qExpansion_coeff` is private.** The public statement needs neither a bundled cusp form nor a new definition of the eta product. The proof is @illya-naumov’s existing coefficient computation.

Insert this immediately **after the complete** `f11_qExpansion_coeff` declaration in `section Level11CuspForm`:

```lean
/-- The period-one q-expansion of `η(τ)^2 η(11τ)^2` has the original
`A006571` coefficients. Unbundled statement of @illya-naumov's
`f11_qExpansion_coeff`. -/
theorem OMA.S_oeis_a366417.eta11_qExpansion_coeff (m : ℕ) :
    PowerSeries.coeff m
        (UpperHalfPlane.qExpansion 1 (fun τ : UpperHalfPlane =>
          ModularForm.eta (τ : ℂ) ^ 2 *
            ModularForm.eta (11 * (τ : ℂ)) ^ 2)) =
      (OMA.S_oeis_a366417.A006571 m : ℂ) := by
  exact f11_qExpansion_coeff m
```

**Dependency cut:** zero new imports; one proof lemma, `f11_qExpansion_coeff`. The reason `exact` suffices is definitional: the function field of `f11` is `f11Fun`, its two factors are `etaSq τ` and `etaSq (scale11 τ)`, and `(scale11 τ : ℂ)` is `11 * (τ : ℂ)` by `rfl`. No slash-action, cusp, or multiplicativity theorem has to be invoked again. This is an in-module export with a self-contained **statement**, not a claim that the analytic proof is independent of H2’s private declarations. Putting the same code in a fresh file importing only `OMAReductions.R_oeis_a366417_R1` would not supply the proof lemma.

**Stabilization belongs downstream.** It does not shorten the export. If a consumer wants the coefficient of `etaForm`, the following is a regression test in a module importing both results. The `rfl` line specifically tests that the local copy of the sequence agrees with the **repository** definition, rather than just with another local spelling.

```lean
example (m : ℕ) :
    PowerSeries.coeff m
        (UpperHalfPlane.qExpansion 1 (fun τ : UpperHalfPlane =>
          ModularForm.eta (τ : ℂ) ^ 2 *
            ModularForm.eta (11 * (τ : ℂ)) ^ 2)) =
      (PowerSeries.coeff m LeanMathContribution.etaForm : ℂ) := by
  calc
    _ = (OMA.S_oeis_a366417.A006571 m : ℂ) :=
      OMA.S_oeis_a366417.eta11_qExpansion_coeff m
    _ = (LeanMathContribution.originalA006571 m : ℂ) := rfl
    _ = _ := congrArg (fun z : ℤ => (z : ℂ))
      (LeanMathContribution.etaForm_coeff_eq_original m).symm
```

**Audit status:** the supplied H2 excerpt is definitely incomplete as Lean source. It stops after proving `hnorm_sum_tail` *inside* the proof of `hdiff_O`. A bound on the sum of the tail-factor norms is not yet the asserted Big-O bound on `f11 - φ`, and the nonzero coefficient goal is still open. The stabilization file proves neither of those analytic steps. This diagnoses the **excerpt**, not the merged file.

I had no Lean runner or external API access here, so I did not verify the pinned build or identify any named Mathlib lemma as nonexistent. The decisive check is to elaborate the **complete** H2 file with the export inserted, using `lake env lean` in its pinned checkout, and inspect `#print axioms OMA.S_oeis_a366417.eta11_qExpansion_coeff`. That checks the actual private proof and its dependencies; checking names against a different Mathlib revision would not.