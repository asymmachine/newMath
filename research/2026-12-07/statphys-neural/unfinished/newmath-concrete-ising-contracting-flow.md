**Compilation status: unverified.** No Lean logs were supplied. Below are two complete candidate modules targeting Lean 4.33.1; they must still be kernel-checked in the parent’s mathlib environment.

The contribution is the **concrete Ising instance**, not a new abstract universality theorem. In the supplied transfer-matrix source, `IsingRG.decimate` specialized to `a = b = t` gives
\[
B(t)B(t)=2B(t^2).
\]
Thus, after separating the scalar normalization, the coupling map is \(t\mapsto t^2\).

For \(0\le r<1/2\),
\[
|t^2|\le r^2\le r,\qquad
|x^2-y^2|=|x-y||x+y|\le 2r|x-y|.
\]
These estimates also cover \(r=0\), without dividing by \(r\). The closed subtype is complete and contains zero. The wrapper below uses the supplied fixed-point uniqueness, geometric estimate, and observable-universality API unchanged.

## 1. `IsingDecimationConcrete.lean`

Independent of the user’s RG module. Nonnegativity of the radius is encoded by `r : ℝ≥0`.

```lean
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

namespace TauCeti.IsingDecimation

noncomputable section

open Function

/-- The real closed ball centered at zero, written using absolute value. -/
abbrev State (r : ℝ≥0) := {t : ℝ // |t| ≤ (r : ℝ)}

/-- The metric is inherited from `ℝ` through the subtype. -/
example (r : ℝ≥0) : MetricSpace (State r) := inferInstance

def origin (r : ℝ≥0) : State r :=
  ⟨0, by simpa using r.coe_nonneg⟩

@[simp]
theorem origin_val (r : ℝ≥0) : (origin r : ℝ) = 0 := rfl

instance instNonemptyState (r : ℝ≥0) : Nonempty (State r) :=
  ⟨origin r⟩

instance instCompleteSpaceState (r : ℝ≥0) : CompleteSpace (State r) :=
  (isClosed_le continuous_abs continuous_const :
    IsClosed {t : ℝ | |t| ≤ (r : ℝ)}).completeSpace_coe

/-- Preservation actually needs only `r ≤ 1`. -/
theorem square_mem (r : ℝ≥0) (hr : (r : ℝ) ≤ 1)
    {t : ℝ} (ht : |t| ≤ (r : ℝ)) :
    |t ^ 2| ≤ (r : ℝ) := by
  calc
    |t ^ 2| = |t| * |t| := by rw [pow_two, abs_mul]
    _ ≤ (r : ℝ) * (r : ℝ) :=
      mul_le_mul ht ht (abs_nonneg t) r.coe_nonneg
    _ ≤ (r : ℝ) := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hr r.coe_nonneg

/-- Normalized zero-field Ising decimation on the closed coupling ball. -/
def decimation (r : ℝ≥0) (hr : (r : ℝ) < 1 / 2)
    (t : State r) : State r :=
  ⟨(t : ℝ) ^ 2, square_mem r (by linarith) t.property⟩

@[simp]
theorem decimation_val (r : ℝ≥0) (hr : (r : ℝ) < 1 / 2)
    (t : State r) :
    (decimation r hr t : ℝ) = (t : ℝ) ^ 2 := rfl

@[simp]
theorem decimation_origin (r : ℝ≥0) (hr : (r : ℝ) < 1 / 2) :
    decimation r hr (origin r) = origin r := by
  apply Subtype.ext
  simp [decimation, origin]

theorem lipschitz_decimation (r : ℝ≥0) (hr : (r : ℝ) < 1 / 2) :
    LipschitzWith (2 * r) (decimation r hr) := by
  refine LipschitzWith.of_dist_le_mul ?_
  intro x y
  change
    dist ((x : ℝ) ^ 2) ((y : ℝ) ^ 2) ≤
      ((2 * r : ℝ≥0) : ℝ) * dist (x : ℝ) (y : ℝ)
  simp only [Real.dist_eq]
  have hsum :
      |(x : ℝ) + (y : ℝ)| ≤ (r : ℝ) + (r : ℝ) :=
    (abs_add (x : ℝ) (y : ℝ)).trans
      (add_le_add x.property y.property)
  calc
    |(x : ℝ) ^ 2 - (y : ℝ) ^ 2|
        = |(x : ℝ) - (y : ℝ)| * |(x : ℝ) + (y : ℝ)| := by
          rw [← abs_mul]
          congr 1
          ring
    _ ≤ |(x : ℝ) - (y : ℝ)| * ((r : ℝ) + (r : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = ((2 * r : ℝ≥0) : ℝ) * |(x : ℝ) - (y : ℝ)| := by
      push_cast
      ring

theorem contracting_decimation (r : ℝ≥0) (hr : (r : ℝ) < 1 / 2) :
    ContractingWith (2 * r) (decimation r hr) := by
  constructor
  · have h : (2 : ℝ) * (r : ℝ) < 1 := by linarith
    exact_mod_cast h
  · exact lipschitz_decimation r hr

/-- Exact finite-time coupling orbit, including iteration zero. -/
theorem iterate_val (r : ℝ≥0) (hr : (r : ℝ) < 1 / 2)
    (t : State r) (n : ℕ) :
    ((decimation r hr)^[n] t : ℝ) = (t : ℝ) ^ (2 ^ n) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      change
        (((decimation r hr)^[n] t : ℝ) ^ 2) =
          (t : ℝ) ^ (2 ^ (n + 1))
      rw [ih, ← pow_mul, Nat.pow_succ]

/-- At radius zero the state space is a singleton. -/
theorem state_zero (t : State 0) : t = origin 0 := by
  apply Subtype.ext
  change (t : ℝ) = 0
  apply abs_eq_zero.mp
  exact le_antisymm (by simpa using t.property) (abs_nonneg _)

/-- The zero-radius case has contraction constant exactly zero. -/
theorem contracting_decimation_zero :
    ContractingWith 0 (decimation 0 (by norm_num)) := by
  simpa only [mul_zero] using
    (contracting_decimation 0 (by norm_num))

end

end TauCeti.IsingDecimation
```

## 2. `IsingDecimationUser.lean`

Place this module and the preceding module at the search root containing the supplied `dynamics-pool` directory. The escaped import below refers to the **actual supplied user module**, without copying or editing it.

```lean
import IsingDecimationConcrete
import «dynamics-pool».«user-RGUniversality»

namespace Mathmatica.RGUniversality.Ising

noncomputable section

open Filter Function
open scoped Topology
open TauCeti.IsingDecimation

/-- The concrete Ising instance of the user's existing RG structure. -/
def flow (r : ℝ≥0) (hr : (r : ℝ) < 1 / 2) :
    ContractingRGFlow (State r) where
  R := decimation r hr
  K := 2 * r
  hK := contracting_decimation r hr

@[simp]
theorem flow_K_val (r : ℝ≥0) (hr : (r : ℝ) < 1 / 2) :
    ((flow r hr).K : ℝ) = 2 * (r : ℝ) := by
  simp [flow]

/-- Identification uses the user's fixed-point uniqueness theorem. -/
theorem universalFixedPoint_eq_origin
    (r : ℝ≥0) (hr : (r : ℝ) < 1 / 2) :
    (flow r hr).universalFixedPoint = origin r := by
  symm
  exact (flow r hr).eq_universalFixedPoint_of_isFixedPt
    (decimation_origin r hr)

theorem universalFixedPoint_val
    (r : ℝ≥0) (hr : (r : ℝ) < 1 / 2) :
    ((flow r hr).universalFixedPoint : ℝ) = 0 := by
  simp only [universalFixedPoint_eq_origin, origin_val]

/-- The user's iteration is exactly repeated squaring of the coupling. -/
theorem orbit_val (r : ℝ≥0) (hr : (r : ℝ) < 1 / 2)
    (t : State r) (n : ℕ) :
    ((flow r hr).R^[n] t : ℝ) = (t : ℝ) ^ (2 ^ n) :=
  iterate_val r hr t n

/-- Direct specialization of the user's geometric estimate. -/
theorem orbit_dist_le (r : ℝ≥0) (hr : (r : ℝ) < 1 / 2)
    (x y : State r) (n : ℕ) :
    dist ((flow r hr).R^[n] x) ((flow r hr).R^[n] y) ≤
      (2 * (r : ℝ)) ^ n * dist x y := by
  simpa only [flow_K_val r hr] using
    (flow r hr).dist_iterate_le x y n

/-- Only continuity at zero in the state space is required. -/
theorem observable_universality
    (r : ℝ≥0) (hr : (r : ℝ) < 1 / 2)
    (Obs : State r → ℝ)
    (hObs : ContinuousAt Obs (origin r)) (t : State r) :
    Tendsto (fun n => Obs ((flow r hr).R^[n] t))
      atTop (𝓝 (Obs (origin r))) := by
  have hObs' :
      ContinuousAt Obs (flow r hr).universalFixedPoint := by
    simpa only [universalFixedPoint_eq_origin r hr] using hObs
  simpa only [universalFixedPoint_eq_origin r hr] using
    (rg_observable_universality (flow r hr) Obs hObs' t)

/-- Real-valued observables applied to the explicit coupling orbit. -/
theorem coupling_observable_universality
    (r : ℝ≥0) (hr : (r : ℝ) < 1 / 2)
    (F : ℝ → ℝ) (hF : ContinuousAt F 0) (t : State r) :
    Tendsto (fun n => F ((t : ℝ) ^ (2 ^ n)))
      atTop (𝓝 (F 0)) := by
  have hObs :
      ContinuousAt (fun s : State r => F (s : ℝ)) (origin r) :=
    hF.comp continuous_subtype_val.continuousAt
  simpa only [orbit_val, origin_val] using
    (observable_universality r hr
      (fun s : State r => F (s : ℝ)) hObs t)

/-- Coordinate convergence is itself an observable corollary. -/
theorem coupling_tendsto_zero
    (r : ℝ≥0) (hr : (r : ℝ) < 1 / 2) (t : State r) :
    Tendsto (fun n => (t : ℝ) ^ (2 ^ n)) atTop (𝓝 0) := by
  simpa using
    (coupling_observable_universality r hr
      (fun x : ℝ => x) continuousAt_id t)

/-- Explicit-real-radius interface: exactly `0 ≤ r` and `r < 1/2`. -/
def flowOfReal (r : ℝ) (h0 : 0 ≤ r) (hr : r < 1 / 2) :
    ContractingRGFlow (State (⟨r, h0⟩ : ℝ≥0)) :=
  flow ⟨r, h0⟩ hr

theorem flowOfReal_universalFixedPoint_val
    (r : ℝ) (h0 : 0 ≤ r) (hr : r < 1 / 2) :
    ((flowOfReal r h0 hr).universalFixedPoint : ℝ) = 0 :=
  universalFixedPoint_val ⟨r, h0⟩ hr

end

end Mathmatica.RGUniversality.Ising
```

Here `State (⟨r, h0⟩ : ℝ≥0)` unfolds to precisely `{t : ℝ // |t| ≤ r}`.

### Exact reuse and limitations

The wrapper invokes these supplied results:
- `Mathmatica.RGUniversality.ContractingRGFlow.eq_universalFixedPoint_of_isFixedPt`;
- `Mathmatica.RGUniversality.ContractingRGFlow.dist_iterate_le`;
- `Mathmatica.RGUniversality.rg_observable_universality`.

The exact orbit is proved separately by elementary induction; no abstract Banach argument is repeated. The formalization concerns the **normalized coupling dynamics**. It does not formalize the transfer-matrix normalization bridge, an infinite-volume phase transition, or any Feigenbaum constant. **Both modules remain compilation-unverified until the parent runs Lean.**