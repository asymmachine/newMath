Let \(L=D+1\) and \(W(n)=\max_{0\le j<L}e(n+j)\). The initial window is \(e(0),\ldots,e(D)\); the first sample constrained by the recurrence is \(e(L)\). The bounds are
\[
W(s+kL)\le \rho^k W(s),\qquad
e(n)\le \rho^{\lfloor n/L\rfloor}W(0).
\]
The exponent counts **completed blocks**, not individual updates.

The key proof step also handles perturbations. Suppose a window is bounded by \(B\), and each new sample satisfies \(e(n+L)\le \rho W(n)+\delta\). If \(\rho B+\delta\le B\), sliding the window preserves the bound \(B\): retained samples were already bounded, and the entering sample is at most \(\rho B+\delta\). After \(L\) slides, **every** sample is an entering sample, so the entire new window is bounded by \(\rho B+\delta\). In the homogeneous case, take \(B=W(s)\). In the perturbed case, apply this argument to bounds above \(R=\delta/(1-\rho)\).

Here is the standalone file `DelayedWindow.lean`. It uses the supplied `Finset.sup'` API for real maxima without introducing a fictitious bottom element. I do not have a Lean runner or external API tool in this interface, so I cannot report a compiler run or parallel API calls. The check command in the pinned checkout is `lake env lean DelayedWindow.lean`.

```lean
import Mathlib

open scoped BigOperators

namespace DelayedWindow

private theorem offsets_nonempty (D : ℕ) :
    (Finset.range (D + 1)).Nonempty :=
  ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ D)⟩

/-- Maximum on the inclusive time interval `[n, n+D]`. -/
noncomputable def window (e : ℕ → ℝ) (D n : ℕ) : ℝ :=
  (Finset.range (D + 1)).sup' (offsets_nonempty D) (fun j => e (n + j))

theorem entry_le (e : ℕ → ℝ) (D n j : ℕ) (hj : j < D + 1) :
    e (n + j) ≤ window e D n :=
  Finset.le_sup' (fun k => e (n + k)) (Finset.mem_range.mpr hj)

theorem window_le {e : ℕ → ℝ} {D n : ℕ} {b : ℝ}
    (h : ∀ j, j < D + 1 → e (n + j) ≤ b) :
    window e D n ≤ b :=
  (Finset.sup'_le_iff (offsets_nonempty D) (fun j => e (n + j))).2
    (fun j hj => h j (Finset.mem_range.mp hj))

theorem window_nonneg {e : ℕ → ℝ} (he : ∀ n, 0 ≤ e n) (D n : ℕ) :
    0 ≤ window e D n :=
  (he (n + 0)).trans (entry_le e D n 0 (Nat.zero_lt_succ D))

/-- After a full block, all entries have been generated under the barrier `B`. -/
private theorem flush {e : ℕ → ℝ} {D s : ℕ} {ρ δ B : ℝ}
    (hρ : 0 ≤ ρ)
    (step : ∀ n, e (n + (D + 1)) ≤ ρ * window e D n + δ)
    (hs : window e D s ≤ B) (hB : ρ * B + δ ≤ B) :
    window e D (s + (D + 1)) ≤ ρ * B + δ := by
  have stay (t : ℕ) : window e D (s + t) ≤ B := by
    induction t with
    | zero => simpa only [Nat.add_zero] using hs
    | succ t ih =>
      apply window_le
      intro j hj
      by_cases h : j < D
      · -- Retained entry: its old offset was j+1.
        calc
          e (s + (t + 1) + j) = e ((s + t) + (j + 1)) := by
            congr 1 <;> omega
          _ ≤ window e D (s + t) := entry_le e D (s + t) (j + 1) (by omega)
          _ ≤ B := ih
      · -- The last entry of the shifted window is the new sample.
        have hjD : j = D := by omega
        subst j
        calc
          e (s + (t + 1) + D) = e ((s + t) + (D + 1)) := by
            congr 1 <;> omega
          _ ≤ ρ * window e D (s + t) + δ := step (s + t)
          _ ≤ ρ * B + δ := add_le_add (mul_le_mul_of_nonneg_left ih hρ) le_rfl
          _ ≤ B := hB
  apply window_le
  intro j _
  calc
    e (s + (D + 1) + j) = e ((s + j) + (D + 1)) := by
      congr 1 <;> omega
    _ ≤ ρ * window e D (s + j) + δ := step (s + j)
    _ ≤ ρ * B + δ := add_le_add (mul_le_mul_of_nonneg_left (stay j) hρ) le_rfl

/-- `c` is a supersolution of the scalar affine update;
`a` is a nonnegative allowance above `c` in the starting window. -/
theorem barrier_blocks {e : ℕ → ℝ} {D s : ℕ} {ρ δ c a : ℝ}
    (hρ : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (step : ∀ n, e (n + (D + 1)) ≤ ρ * window e D n + δ)
    (hc : ρ * c + δ ≤ c) (ha : 0 ≤ a) (hs : window e D s ≤ c + a)
    (k : ℕ) :
    window e D (s + k * (D + 1)) ≤ c + ρ ^ k * a := by
  induction k with
  | zero =>
    simpa only [Nat.zero_mul, Nat.add_zero, pow_zero, one_mul] using hs
  | succ k ih =>
    have hx : 0 ≤ ρ ^ k * a := mul_nonneg (pow_nonneg hρ _) ha
    have ht : ρ * (ρ ^ k * a) ≤ ρ ^ k * a := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 hx
    have splitB : ρ * (c + ρ ^ k * a) + δ =
        (ρ * c + δ) + ρ * (ρ ^ k * a) := by ring
    have stable : ρ * (c + ρ ^ k * a) + δ ≤ c + ρ ^ k * a :=
      splitB.le.trans (add_le_add hc ht)
    calc
      window e D (s + (k + 1) * (D + 1)) =
          window e D ((s + k * (D + 1)) + (D + 1)) := by
            congr 1 <;> ring
      _ ≤ ρ * (c + ρ ^ k * a) + δ := flush hρ step ih stable
      _ = (ρ * c + δ) + ρ * (ρ ^ k * a) := splitB
      _ ≤ c + ρ * (ρ ^ k * a) := add_le_add hc le_rfl
      _ = c + ρ ^ (k + 1) * a := by rw [pow_succ] <;> ring

/-- Geometric decay of the whole block, starting at any time `s`. -/
theorem geometric_blocks {e : ℕ → ℝ} {D : ℕ} {ρ : ℝ}
    (he : ∀ n, 0 ≤ e n) (hρ : 0 ≤ ρ) (h1 : ρ < 1)
    (step : ∀ n, e (n + (D + 1)) ≤ ρ * window e D n)
    (s k : ℕ) :
    window e D (s + k * (D + 1)) ≤ ρ ^ k * window e D s := by
  have h := barrier_blocks (e := e) (D := D) (s := s) (δ := 0)
    (c := 0) (a := window e D s) hρ h1.le
    (by simpa only [add_zero] using step) (by simp)
    (window_nonneg he D s) (by simp) k
  simpa only [zero_add] using h

/-- Block quotient gives the block start; remainder gives the valid offset. -/
theorem entry_block (e : ℕ → ℝ) (D n : ℕ) :
    e n ≤ window e D (n / (D + 1) * (D + 1)) := by
  have q : n / (D + 1) * (D + 1) + n % (D + 1) = n := by
    simpa only [Nat.add_comm, Nat.mul_comm] using (Nat.mod_add_div n (D + 1))
  have h := entry_le e D (n / (D + 1) * (D + 1)) (n % (D + 1))
    (Nat.mod_lt n (Nat.zero_lt_succ D))
  simpa only [q] using h

theorem geometric_at {e : ℕ → ℝ} {D : ℕ} {ρ : ℝ}
    (he : ∀ n, 0 ≤ e n) (hρ : 0 ≤ ρ) (h1 : ρ < 1)
    (step : ∀ n, e (n + (D + 1)) ≤ ρ * window e D n)
    (n : ℕ) :
    e n ≤ ρ ^ (n / (D + 1)) * window e D 0 := by
  apply (entry_block e D n).trans
  simpa only [Nat.zero_add] using
    (geometric_blocks he hρ h1 step 0 (n / (D + 1)))

/-- Geometric decay of the allowance above the disturbance radius.
The scalar comparison itself does not require `δ ≥ 0`. -/
theorem perturbed_blocks {e : ℕ → ℝ} {D : ℕ} {ρ δ : ℝ}
    (hρ : 0 ≤ ρ) (h1 : ρ < 1)
    (step : ∀ n, e (n + (D + 1)) ≤ ρ * window e D n + δ)
    (s k : ℕ) :
    window e D (s + k * (D + 1)) ≤
      δ / (1 - ρ) + ρ ^ k * max 0 (window e D s - δ / (1 - ρ)) := by
  let c : ℝ := δ / (1 - ρ)
  have hd : 1 - ρ ≠ 0 := ne_of_gt (sub_pos.mpr h1)
  have hm : c * (1 - ρ) = δ := div_mul_cancel₀ δ hd
  have hc : ρ * c + δ ≤ c := by nlinarith only [hm]
  have hi : window e D s ≤ c + max 0 (window e D s - c) := by
    linarith only [le_max_right (0 : ℝ) (window e D s - c)]
  exact barrier_blocks hρ h1.le step hc (le_max_left 0 (window e D s - c)) hi k

theorem perturbed_at {e : ℕ → ℝ} {D : ℕ} {ρ δ : ℝ}
    (hρ : 0 ≤ ρ) (h1 : ρ < 1)
    (step : ∀ n, e (n + (D + 1)) ≤ ρ * window e D n + δ)
    (n : ℕ) :
    e n ≤ δ / (1 - ρ) +
      ρ ^ (n / (D + 1)) * max 0 (window e D 0 - δ / (1 - ρ)) := by
  apply (entry_block e D n).trans
  simpa only [Nat.zero_add] using
    (perturbed_blocks hρ h1 step 0 (n / (D + 1)))

section Network

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Maximum component magnitude at a single time. -/
noncomputable def peak (x : ℕ → ι → ℝ) (n : ℕ) : ℝ :=
  (Finset.univ : Finset ι).sup' Finset.univ_nonempty (fun i => ‖x n i‖)

theorem le_peak (x : ℕ → ι → ℝ) (n : ℕ) (i : ι) :
    ‖x n i‖ ≤ peak x n :=
  Finset.le_sup' (fun j => ‖x n j‖) (Finset.mem_univ i)

private theorem peak_le {x : ℕ → ι → ℝ} {n : ℕ} {b : ℝ}
    (h : ∀ i, ‖x n i‖ ≤ b) : peak x n ≤ b :=
  (Finset.sup'_le_iff (s := (Finset.univ : Finset ι)) Finset.univ_nonempty
    (fun i => ‖x n i‖)).2 (fun i _ => h i)

private theorem peak_nonneg (x : ℕ → ι → ℝ) (n : ℕ) : 0 ≤ peak x n := by
  let i : ι := Classical.choice (inferInstance : Nonempty ι)
  exact (norm_nonneg (x n i)).trans (le_peak x n i)

/-- Time-varying matrix update, with a separate bounded read offset on each
edge, a scalar activation at each receiving node, and additive disturbances.
`pick t i j = 0` reads time `t`; offset `D` reads time `t+D`. -/
theorem delayed_network_bound {D : ℕ} {ρ δ : ℝ}
    (x w : ℕ → ι → ℝ) (A : ℕ → Matrix ι ι ℝ)
    (pick : ℕ → ι → ι → Fin (D + 1)) (σ : ℕ → ι → ℝ → ℝ)
    (hρ : 0 ≤ ρ) (h1 : ρ < 1)
    (hA : ∀ t i, (∑ j, ‖A t i j‖) ≤ ρ)
    (hw : ∀ t i, ‖w t i‖ ≤ δ)
    (hσ : ∀ t i z, ‖σ t i z‖ ≤ ‖z‖)
    (hx : ∀ t i, x (t + (D + 1)) i =
      σ t i (∑ j, A t i j * x (t + (pick t i j).val) j) + w t i)
    (n : ℕ) (i : ι) :
    ‖x n i‖ ≤ δ / (1 - ρ) +
      ρ ^ (n / (D + 1)) * max 0 (window (peak x) D 0 - δ / (1 - ρ)) := by
  have step : ∀ t, peak x (t + (D + 1)) ≤ ρ * window (peak x) D t + δ := by
    intro t
    apply peak_le
    intro p
    let y : ι → ℝ := fun j => x (t + (pick t p j).val) j
    have hy (j : ι) : ‖y j‖ ≤ window (peak x) D t :=
      (le_peak x (t + (pick t p j).val) j).trans
        (entry_le (peak x) D t (pick t p j).val (pick t p j).isLt)
    have hW : 0 ≤ window (peak x) D t := window_nonneg (peak_nonneg x) D t
    have hsum : ‖∑ j, A t p j * y j‖ ≤ ρ * window (peak x) D t := by
      calc
        ‖∑ j, A t p j * y j‖ ≤ ∑ j, ‖A t p j * y j‖ := norm_sum_le _ _
        _ ≤ ∑ j, ‖A t p j‖ * window (peak x) D t := by
          apply Finset.sum_le_sum
          intro j _
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hy j) (norm_nonneg _)
        _ = (∑ j, ‖A t p j‖) * window (peak x) D t := by rw [Finset.sum_mul]
        _ ≤ ρ * window (peak x) D t := mul_le_mul_of_nonneg_right (hA t p) hW
    rw [hx t p]
    calc
      ‖σ t p (∑ j, A t p j * y j) + w t p‖ ≤
          ‖σ t p (∑ j, A t p j * y j)‖ + ‖w t p‖ := norm_add_le _ _
      _ ≤ ρ * window (peak x) D t + δ :=
        add_le_add ((hσ t p _).trans hsum) (hw t p)
  exact (le_peak x n i).trans (perturbed_at hρ h1 step n)

end Network

/-- ReLU meets the activation hypothesis without any sign restriction on its input. -/
theorem relu_gain (z : ℝ) : ‖max 0 z‖ ≤ ‖z‖ := by
  rcases le_total (0 : ℝ) z with h | h
  · simp [max_eq_right h]
  · simpa only [max_eq_left h, norm_zero] using (norm_nonneg z)

end DelayedWindow
```

**Sharpness.** For \(0<\rho<1\), take \(e(n)=\rho^{\lfloor n/L\rfloor}\). This sequence is nonincreasing, so \(W(n)=e(n)\), and \(e(n+L)=\rho e(n)\). It attains the bound at every sample. Thus for \(D>0\) a factor of \(\rho\) per *sample* cannot be guaranteed. At \(\rho=1\), the constant sequence \(e(n)=1\) satisfies the recurrence and never decays.

**Why clip the perturbed excess at zero?** Take \(D=1,\ \rho=1/2,\ \delta=1\), start with \(e(0)=e(1)=0\), and use equality in the recurrence. Then \(e(2)=1\) and \(e(3)=3/2\). The next block maximum exceeds \(\rho W(0)+\delta=1\): its second update can already read its first. The proved radius bound handles this case without assuming the initial window lies above the disturbance radius.

For the network application, the node set is finite and nonempty, the row bound is on **sums of absolute weights**, and the disturbance bound itself implies \(\delta\ge0\). Identity activation gives a delayed linear matrix system; `relu_gain` gives a nonlinear specialization. The certificate is conditional on these update and gain inequalities, not a claim that a particular controller or plant satisfies them.