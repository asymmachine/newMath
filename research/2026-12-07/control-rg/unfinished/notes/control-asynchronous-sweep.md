The key is to retain the **coordinate-wise** estimate after the first write. If \(D=d_\infty(x,y)\), the newly written coordinate differs by at most \(qD\), even though the two intermediate states may still be \(D\) apart. The second write therefore differs by at most \(qD\) as well, and it leaves the first coordinate untouched. This proves a pairwise contraction for the sweep, so Mathlib’s Lipschitz iterate theorem gives the \(q^n\) bound.

Here is `SerialSweep.lean`. It uses the standard max metric on `ℝ × ℝ`, not the Euclidean metric.

```lean
import Mathlib

noncomputable section

open NNReal

namespace SerialSweep

abbrev Plane := ℝ × ℝ

def U0 (F : Plane → Plane) (x : Plane) : Plane :=
  ((F x).1, x.2)

def U1 (F : Plane → Plane) (x : Plane) : Plane :=
  (x.1, (F x).2)

/-- The second write reads the state produced by the first write. -/
def sweep (F : Plane → Plane) : Plane → Plane :=
  U1 F ∘ U0 F

variable {F : Plane → Plane} {q : ℝ≥0} {p : Plane}

private theorem output_bounds (hF : ContractingWith q F) (x y : Plane) :
    dist (F x).1 (F y).1 ≤ (q : ℝ) * dist x y ∧
    dist (F x).2 (F y).2 ≤ (q : ℝ) * dist x y := by
  have h := hF.dist_le_mul x y
  rw [Prod.dist_eq] at h
  exact max_le_iff.mp h

/-- Neither individual write increases the distance between two trajectories. -/
theorem update_pair (hF : ContractingWith q F) (x y : Plane) :
    dist (U0 F x) (U0 F y) ≤ dist x y ∧
    dist (U1 F x) (U1 F y) ≤ dist x y := by
  obtain ⟨h0, h1⟩ := output_bounds hF x y
  have hq : (q : ℝ) ≤ 1 := (NNReal.coe_lt_one.2 hF.1).le
  have hd : (q : ℝ) * dist x y ≤ dist x y := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hq (dist_nonneg : 0 ≤ dist x y)
  have hx : dist x.1 y.1 ≤ dist x y := le_max_left _ _
  have hy : dist x.2 y.2 ≤ dist x y := le_max_right _ _
  constructor
  · exact max_le (h0.trans hd) hy
  · exact max_le hx (h1.trans hd)

/-- Both coordinates of the completed sweep satisfy the tighter bound. -/
theorem sweep_contracting (hF : ContractingWith q F) :
    ContractingWith q (sweep F) := by
  refine ⟨hF.1, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  have h0 := (output_bounds hF x y).1
  have h1 := (output_bounds hF (U0 F x) (U0 F y)).2
  have hm := (update_pair hF x y).1
  exact max_le h0 (h1.trans (mul_le_mul_of_nonneg_left hm q.property))

theorem updates_fix (hp : F p = p) : U0 F p = p ∧ U1 F p = p := by
  simp [U0, U1, hp]

theorem sweep_fix (hp : F p = p) : sweep F p = p :=
  (congrArg (U1 F) (updates_fix hp).1).trans (updates_fix hp).2

theorem step_errors (hF : ContractingWith q F) (hp : F p = p) (x : Plane) :
    (dist (U0 F x) p ≤ dist x p ∧ dist (U1 F x) p ≤ dist x p) ∧
    dist (sweep F x) p ≤ (q : ℝ) * dist x p := by
  obtain ⟨h0, h1⟩ := updates_fix hp
  constructor
  · simpa only [h0, h1] using update_pair hF x p
  · simpa only [sweep_fix hp] using (sweep_contracting hF).dist_le_mul x p

theorem repeated_sweep (hF : ContractingWith q F) (hp : F p = p)
    (x : Plane) (n : ℕ) :
    dist ((sweep F)^[n] x) p ≤ (q : ℝ) ^ n * dist x p := by
  have hn : LipschitzWith (q ^ n) ((sweep F)^[n]) :=
    (sweep_contracting hF).toLipschitzWith.iterate n
  simpa only [Function.iterate_fixed (sweep_fix hp) n, NNReal.coe_pow] using
    hn.dist_le_mul x p

/-! ## Perturbations -/

/-- `m` and `y` are the actual intermediate and final states.
The second residual is measured against a write from the *actual* `m`. -/
theorem residual_of_two_writes (hF : ContractingWith q F) (x m y : Plane) :
    dist y (sweep F x) ≤ dist y (U1 F m) + dist m (U0 F x) := by
  exact (dist_triangle y (U1 F m) (sweep F x)).trans
    (add_le_add le_rfl (update_pair hF m (U0 F x)).2)

/-- Finite-time error bound for arbitrary, possibly time-varying sweep errors. -/
theorem disturbed_sweeps (hF : ContractingWith q F) (hp : F p = p)
    (z : ℕ → Plane) (δ : ℝ≥0)
    (hz : ∀ k, dist (z (k + 1)) (sweep F (z k)) ≤ (δ : ℝ)) (n : ℕ) :
    dist (z n) p ≤ (q : ℝ) ^ n * dist (z 0) p +
      (1 - (q : ℝ) ^ n) * ((δ : ℝ) / (1 - (q : ℝ))) := by
  let b : ℝ := (δ : ℝ) / (1 - (q : ℝ))
  have hb : b * (1 - (q : ℝ)) = (δ : ℝ) :=
    div_mul_cancel₀ _ (ne_of_gt hF.one_sub_K_pos)
  change dist (z n) p ≤
    (q : ℝ) ^ n * dist (z 0) p + (1 - (q : ℝ) ^ n) * b
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      dist (z (n + 1)) p ≤
          dist (z (n + 1)) (sweep F (z n)) + dist (sweep F (z n)) p :=
        dist_triangle _ _ _
      _ ≤ (δ : ℝ) + (q : ℝ) * dist (z n) p :=
        add_le_add (hz n) (step_errors hF hp (z n)).2
      _ ≤ (δ : ℝ) + (q : ℝ) *
          ((q : ℝ) ^ n * dist (z 0) p + (1 - (q : ℝ) ^ n) * b) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left ih q.property)
      _ = _ := by rw [← hb, pow_succ]; ring

/-- Permanent controller replacement: the transient uses the gain of `G`;
the displacement allowance uses the gain of the nominal `F`. -/
theorem replaced_controller {G : Plane → Plane} {r δ : ℝ≥0}
    (hF : ContractingWith q F) (hG : ContractingWith r G)
    (hFG : ∀ x, dist (F x) (G x) ≤ (δ : ℝ)) (x : Plane) (n : ℕ) :
    dist ((sweep G)^[n] x) (ContractingWith.fixedPoint F hF) ≤
      (r : ℝ) ^ n * dist x (ContractingWith.fixedPoint G hG) +
      (δ : ℝ) / (1 - (q : ℝ)) := by
  calc
    _ ≤ dist ((sweep G)^[n] x) (ContractingWith.fixedPoint G hG) +
        dist (ContractingWith.fixedPoint G hG) (ContractingWith.fixedPoint F hF) :=
      dist_triangle _ _ _
    _ ≤ _ := by
      apply add_le_add
      · exact repeated_sweep hG hG.fixedPoint_isFixedPt x n
      · rw [dist_comm]
        exact hF.dist_fixedPoint_fixedPoint_of_dist_le' G
          hF.fixedPoint_isFixedPt hG.fixedPoint_isFixedPt hFG

/-! ## Two-node feedback with a matrix row-sum certificate -/

abbrev Weights := Matrix (Fin 2) (Fin 2) ℝ

def row (a b c : ℝ) (x : Plane) : ℝ :=
  a * x.1 + b * x.2 + c

private theorem row_gain (a b c : ℝ) (x y : Plane) :
    dist (row a b c x) (row a b c y) ≤ (|a| + |b|) * dist x y := by
  rw [Real.dist_eq]
  calc
    |row a b c x - row a b c y| =
        |a * (x.1 - y.1) + b * (x.2 - y.2)| := by
          apply congrArg abs
          unfold row
          ring
    _ ≤ |a * (x.1 - y.1)| + |b * (x.2 - y.2)| := abs_add_le _ _
    _ = |a| * dist x.1 y.1 + |b| * dist x.2 y.2 := by
          simp only [abs_mul, Real.dist_eq]
    _ ≤ |a| * dist x y + |b| * dist x y := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg a))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg b))
    _ = _ := by rw [add_mul]

def net (W : Weights) (b : Fin 2 → ℝ) (s : Fin 2 → ℝ → ℝ) (x : Plane) : Plane :=
  (s 0 (row (W 0 0) (W 0 1) (b 0) x),
   s 1 (row (W 1 0) (W 1 1) (b 1) x))

theorem net_contracting (W : Weights) (b : Fin 2 → ℝ) (s : Fin 2 → ℝ → ℝ)
    (hq : q < 1) (hs : ∀ i, LipschitzWith 1 (s i))
    (hW : ∀ i, |W i 0| + |W i 1| ≤ (q : ℝ)) :
    ContractingWith q (net W b s) := by
  refine ⟨hq, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  let t (i : Fin 2) := row (W i 0) (W i 1) (b i)
  have h (i : Fin 2) :
      dist (s i (t i x)) (s i (t i y)) ≤ (q : ℝ) * dist x y := by
    calc
      _ ≤ dist (t i x) (t i y) := by
        simpa using (hs i).dist_le_mul (t i x) (t i y)
      _ ≤ (|W i 0| + |W i 1|) * dist x y :=
        row_gain (W i 0) (W i 1) (b i) x y
      _ ≤ _ := mul_le_mul_of_nonneg_right (hW i) dist_nonneg
  exact max_le (h 0) (h 1)

theorem net_certificate (W : Weights) (b : Fin 2 → ℝ) (s : Fin 2 → ℝ → ℝ)
    (hq : q < 1) (hs : ∀ i, LipschitzWith 1 (s i))
    (hW : ∀ i, |W i 0| + |W i 1| ≤ (q : ℝ)) :
    ∃ p : Plane, net W b s p = p ∧ ∀ (x : Plane) (n : ℕ),
      dist ((sweep (net W b s))^[n] x) p ≤ (q : ℝ) ^ n * dist x p := by
  have hf := net_contracting W b s hq hs hW
  exact ⟨ContractingWith.fixedPoint _ hf, hf.fixedPoint_isFixedPt,
    fun x n => repeated_sweep hf hf.fixedPoint_isFixedPt x n⟩

/-- Even for the constant zero controller, starving coordinate 1 prevents decay. -/
theorem starvation (n : ℕ) :
    dist ((U0 (fun _ => (0, 0)))^[n] (0, 1)) ((0, 0) : Plane) = 1 := by
  have h : U0 (fun _ => (0, 0)) (0, 1) = (0, 1) := rfl
  rw [Function.iterate_fixed h n] <;> norm_num [Prod.dist_eq, Real.dist_eq, max_def]

end SerialSweep

end
```

`net_certificate` needs neither a supplied equilibrium nor a sign restriction on the weights or biases. The index set is the fixed, nonempty `Fin 2`; the state space is nonempty and complete. The gain is nonnegative by its type, and strict \(q<1\) makes the disturbance denominator positive. Identity activations give the affine matrix specialization.

For noisy writes with residuals bounded by \(\varepsilon_0,\varepsilon_1\), `residual_of_two_writes` permits \(\delta=\varepsilon_0+\varepsilon_1\) in `disturbed_sweeps`. This models a second write from the **actual intermediate state**; it does not certify arbitrary stale reads. `starvation` shows why one cannot simply drop the full-sweep coverage requirement.

I used the supplied Mathlib source interfaces. I have no external API or Lean runner in this chat, so I have not independently executed `lake env lean SerialSweep.lean` against the requested pin.