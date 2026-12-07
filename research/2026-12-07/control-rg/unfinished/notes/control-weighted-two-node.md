The implication needs a sign condition on the **gains**, not just on the states. For instance, take \((a,b,c,d)=(1,-1,0,0)\), \(w=1\), \(q=1/2\), and \((u,v)=(u_{\rm next},v_{\rm next})=(1,0)\). Both row tests pass, but the weighted maximum stays at \(1\). The file includes this counterexample and proves the corrected result for entrywise nonnegative comparison gains.

The proof uses \(M=\max(u,v/w)\): the current state satisfies \(u\le M\) and \(v\le Mw\). Nonnegative gains let us substitute these upper bounds into each row. With additive errors bounded above by \(\varepsilon\) and \(w\varepsilon\), respectively, this gives \(M_{\rm next}\le qM+\varepsilon\). For \(q<1\), the resulting finite-time bound is
\[
M_n\le R+q^n(M_0-R),\qquad R=\frac{\varepsilon}{1-q}.
\]

```lean
import Mathlib

open Filter
open scoped Topology

namespace WeightedTwoNode

/-- Applied to nonnegative component errors, this is their weighted maximum. -/
noncomputable def energy (w u v : ℝ) : ℝ := max u (v / w)

/-- A two-row comparison certificate, with coordinate weights `(1, w)`. -/
structure Cert (a b c d w q : ℝ) : Prop where
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  c0 : 0 ≤ c
  d0 : 0 ≤ d
  hw : 0 < w
  row1 : a + b * w ≤ q
  row2 : c / w + d ≤ q

variable {a b c d w q : ℝ}

theorem Cert.rate_nonneg (h : Cert a b c d w q) : 0 ≤ q :=
  (add_nonneg h.a0 (mul_nonneg h.b0 h.hw.le)).trans h.row1

/-- One step with additive upper slacks `ε` and `ε * w`.
Only `0 ≤ u` is needed to ensure the current maximum is nonnegative.
The upper estimate itself does not require lower bounds on the next state. -/
theorem step_add (h : Cert a b c d w q) {u v U V ε : ℝ}
    (hu : 0 ≤ u)
    (hU : U ≤ a * u + b * v + ε)
    (hV : V ≤ c * u + d * v + ε * w) :
    energy w U V ≤ q * energy w u v + ε := by
  let M := energy w u v
  have huM : u ≤ M := le_max_left u (v / w)
  have hvM' : v / w ≤ M := le_max_right u (v / w)
  have hvM : v ≤ M * w := (div_le_iff₀ h.hw).1 hvM'
  have hM : 0 ≤ M := hu.trans huM

  have ht : c / w ≤ q - d := by linarith only [h.row2]
  have hc : c ≤ (q - d) * w := (div_le_iff₀ h.hw).1 ht
  have hcw : c + d * w ≤ q * w := calc
    c + d * w ≤ (q - d) * w + d * w := add_le_add hc le_rfl
    _ = q * w := by ring

  change max U (V / w) ≤ q * M + ε
  apply max_le
  · calc
      U ≤ a * u + b * v + ε := hU
      _ ≤ a * M + b * (M * w) + ε :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left huM h.a0)
          (mul_le_mul_of_nonneg_left hvM h.b0)) le_rfl
      _ = (a + b * w) * M + ε := by ring
      _ ≤ q * M + ε :=
        add_le_add (mul_le_mul_of_nonneg_right h.row1 hM) le_rfl
  · apply (div_le_iff₀ h.hw).2
    calc
      V ≤ c * u + d * v + ε * w := hV
      _ ≤ c * M + d * (M * w) + ε * w :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left huM h.c0)
          (mul_le_mul_of_nonneg_left hvM h.d0)) le_rfl
      _ = (c + d * w) * M + ε * w := by ring
      _ ≤ (q * w) * M + ε * w :=
        add_le_add (mul_le_mul_of_nonneg_right hcw hM) le_rfl
      _ = (q * M + ε) * w := by ring

/-- The unforced one-step inequality, in the explicit `max` formulation. -/
theorem step (h : Cert a b c d w q) {u v U V : ℝ}
    (hu : 0 ≤ u)
    (hU : U ≤ a * u + b * v) (hV : V ≤ c * u + d * v) :
    max U (V / w) ≤ q * max u (v / w) := by
  simpa only [energy, add_zero] using
    (step_add (u := u) (v := v) (U := U) (V := V) (ε := 0) h hu
      (by simpa only [add_zero] using hU)
      (by simpa only [zero_mul, add_zero] using hV))

/-- Comparison around any radius `R` with `q * R + ε ≤ R`.
There is no division by `1 - q` in this induction. -/
theorem tube (h : Cert a b c d w q) {u v : ℕ → ℝ} {ε R : ℝ}
    (hu : ∀ n, 0 ≤ u n)
    (hU : ∀ n, u (n + 1) ≤ a * u n + b * v n + ε)
    (hV : ∀ n, v (n + 1) ≤ c * u n + d * v n + ε * w)
    (hR : q * R + ε ≤ R) (n : ℕ) :
    energy w (u n) (v n) ≤ R + q ^ n * (energy w (u 0) (v 0) - R) := by
  induction n with
  | zero =>
    simp only [pow_zero, one_mul] <;> linarith
  | succ n ih =>
    calc
      energy w (u (n + 1)) (v (n + 1))
          ≤ q * energy w (u n) (v n) + ε := step_add h (hu n) (hU n) (hV n)
      _ ≤ q * (R + q ^ n * (energy w (u 0) (v 0) - R)) + ε :=
        add_le_add (mul_le_mul_of_nonneg_left ih h.rate_nonneg) le_rfl
      _ = (q * R + ε) + q ^ (n + 1) * (energy w (u 0) (v 0) - R) := by
        rw [pow_succ q n]
        ring
      _ ≤ R + q ^ (n + 1) * (energy w (u 0) (v 0) - R) :=
        add_le_add hR le_rfl

theorem geometric_bound (h : Cert a b c d w q) {u v : ℕ → ℝ}
    (hu : ∀ n, 0 ≤ u n)
    (hU : ∀ n, u (n + 1) ≤ a * u n + b * v n)
    (hV : ∀ n, v (n + 1) ≤ c * u n + d * v n) (n : ℕ) :
    energy w (u n) (v n) ≤ q ^ n * energy w (u 0) (v 0) := by
  simpa only [zero_add, sub_zero] using
    (tube (u := u) (v := v) (ε := 0) (R := 0) h hu
      (by simpa only [add_zero] using hU)
      (by simpa only [zero_mul, add_zero] using hV)
      (by simp) n)

/-- For nonnegative component errors and a strict rate, both errors vanish. -/
theorem converges (h : Cert a b c d w q) (hq : q < 1) {u v : ℕ → ℝ}
    (hu : ∀ n, 0 ≤ u n) (hv : ∀ n, 0 ≤ v n)
    (hU : ∀ n, u (n + 1) ≤ a * u n + b * v n)
    (hV : ∀ n, v (n + 1) ≤ c * u n + d * v n) :
    Tendsto u atTop (𝓝 0) ∧ Tendsto v atTop (𝓝 0) := by
  let E : ℕ → ℝ := fun n => energy w (u n) (v n)
  have huE (n : ℕ) : u n ≤ E n := le_max_left (u n) (v n / w)
  have hvE (n : ℕ) : v n ≤ E n * w :=
    (div_le_iff₀ h.hw).1
      (show v n / w ≤ E n from le_max_right (u n) (v n / w))
  have hp : Tendsto (fun n : ℕ => q ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h.rate_nonneg hq
  have hupper : Tendsto (fun n : ℕ => q ^ n * E 0) atTop (𝓝 0) := by
    simpa only [zero_mul] using hp.mul_const (E 0)
  have hE : Tendsto E atTop (𝓝 0) :=
    squeeze_zero (fun n => (hu n).trans (huE n))
      (fun n => geometric_bound h hu hU hV n) hupper
  refine ⟨squeeze_zero hu huE hE, squeeze_zero hv hvE ?_⟩
  simpa only [zero_mul] using hE.mul_const w

theorem disturbance_bound (h : Cert a b c d w q) (hq : q < 1)
    {u v : ℕ → ℝ} {ε : ℝ} (hu : ∀ n, 0 ≤ u n)
    (hU : ∀ n, u (n + 1) ≤ a * u n + b * v n + ε)
    (hV : ∀ n, v (n + 1) ≤ c * u n + d * v n + ε * w) (n : ℕ) :
    energy w (u n) (v n) ≤ ε / (1 - q) +
      q ^ n * (energy w (u 0) (v 0) - ε / (1 - q)) := by
  refine tube (R := ε / (1 - q)) h hu hU hV ?_ n
  have he : ε / (1 - q) * (1 - q) = ε :=
    div_mul_cancel₀ _ (sub_pos.mpr hq).ne'
  nlinarith only [he]

/-- Absolute error in a single affine row followed by a nonexpansive
activation. The bias is shared between the two evaluations. -/
private theorem row_error {f : ℝ → ℝ} (hf : LipschitzWith 1 f)
    {A B bias x y X Y z ε : ℝ}
    (hz : |z - f (A * x + B * y + bias)| ≤ ε) :
    |z - f (A * X + B * Y + bias)| ≤
      |A| * |x - X| + |B| * |y - Y| + ε := by
  let p := A * x + B * y + bias
  let s := A * X + B * Y + bias
  have hlin : p - s = A * (x - X) + B * (y - Y) := by
    dsimp only [p, s]
    ring
  have hdiff : |f p - f s| ≤ |A| * |x - X| + |B| * |y - Y| := calc
    |f p - f s| ≤ |p - s| := by
      simpa [Real.dist_eq] using hf.dist_le_mul p s
    _ = |A * (x - X) + B * (y - Y)| := congrArg abs hlin
    _ ≤ |A * (x - X)| + |B * (y - Y)| := abs_add_le _ _
    _ = |A| * |x - X| + |B| * |y - Y| := by simp only [abs_mul]
  have hsplit : z - f s = (z - f p) + (f p - f s) := by ring
  calc
    |z - f s| = |(z - f p) + (f p - f s)| := congrArg abs hsplit
    _ ≤ |z - f p| + |f p - f s| := abs_add_le _ _
    _ ≤ ε + (|A| * |x - X| + |B| * |y - Y|) := add_le_add hz hdiff
    _ = |A| * |x - X| + |B| * |y - Y| + ε := add_comm _ _

/-- An approximate trajectory `(x,y)` tracks an exact trajectory `(X,Y)`
of a two-node recurrent layer. Weights may be signed. The two trajectories
use the same, possibly time-dependent, biases `i` and `j`. -/
theorem layer_tracking {A B C D ε : ℝ}
    (h : Cert (abs A) (abs B) (abs C) (abs D) w q) (hq : q < 1)
    {f g : ℝ → ℝ} (hf : LipschitzWith 1 f) (hg : LipschitzWith 1 g)
    {x y X Y i j : ℕ → ℝ}
    (hX : ∀ k, X (k + 1) = f (A * X k + B * Y k + i k))
    (hY : ∀ k, Y (k + 1) = g (C * X k + D * Y k + j k))
    (hx : ∀ k, |x (k + 1) - f (A * x k + B * y k + i k)| ≤ ε)
    (hy : ∀ k, |y (k + 1) - g (C * x k + D * y k + j k)| ≤ ε * w)
    (n : ℕ) :
    energy w (abs (x n - X n)) (abs (y n - Y n)) ≤ ε / (1 - q) +
      q ^ n * (energy w (abs (x 0 - X 0)) (abs (y 0 - Y 0)) - ε / (1 - q)) := by
  refine disturbance_bound (u := fun k => |x k - X k|)
    (v := fun k => |y k - Y k|) (ε := ε) h hq (fun _ => abs_nonneg _) ?_ ?_ n
  · intro k
    change |x (k + 1) - X (k + 1)| ≤ _
    rw [hX k]
    exact row_error hf (hx k)
  · intro k
    change |y (k + 1) - Y (k + 1)| ≤ _
    rw [hY k]
    exact row_error hg (hy k)

/-- The first unweighted row sum is 2, but the weighted rate is 1/2. -/
theorem cross_certificate : Cert 0 2 (1 / 8) 0 (1 / 4) (1 / 2) := by
  constructor <;> norm_num

theorem signed_row_counterexample :
    ∃ a b c d w q u v U V : ℝ,
      (0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ U ∧ 0 ≤ V) ∧
      (0 < w ∧ 0 ≤ q ∧ q < 1) ∧
      a + b * w ≤ q ∧ c / w + d ≤ q ∧
      U ≤ a * u + b * v ∧ V ≤ c * u + d * v ∧
      q * energy w u v < energy w U V := by
  refine ⟨1, -1, 0, 0, 1, 1 / 2, 1, 0, 1, 0, ?_⟩
  norm_num [energy, max_def]

end WeightedTwoNode
```

For `cross_certificate`, the linear update is \((x,y)\mapsto(2y,x/8)\). Starting at \((0,1)\), the ordinary maximum doubles, while the weighted maximum drops from \(4\) to \(2\). With residual budgets \((\varepsilon,\varepsilon/4)\), the certified limiting upper bound on the weighted tracking error is \(2\varepsilon\), not zero.

There are exactly two real coordinates, so no `Finite`, `Fintype`, or `Nonempty` assumptions are needed. The rate is nonnegative by the certificate; strictness \(q<1\) is needed for decay, not for the one-step estimate. In `layer_tracking`, nonnegativity of the residual budget already follows from `hx 0`. The result is a sufficient comparison certificate, not the general spectral characterization of Schur stability.

**Verification status:** I used the supplied source signatures but had no Lean runner or external API tool in this session. I have not independently compiled the file or run parallel API calls. The check in the pinned checkout is `lake env lean TwoNode.lean`.