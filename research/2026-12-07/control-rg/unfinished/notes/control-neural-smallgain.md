Use the sup norm on state and channel vectors and the induced maximum absolute row-sum norm on matrices. Then \(q=a+bLc\) bounds the closed-loop Lipschitz constant. The condition \(q<1\) is needed for the **strict contraction certificate**, not for the norm inequality itself. All three index types may be empty.

The file proves the perturbation estimate first: changing the activation from \(\phi\) to \(\psi\) and the input from \(u\) to \(v\) adds at most \(b\|\phi(Cy)-\psi(Cy)\|+\|u-v\|\) to the nominal bound. Thus the nominal theorem follows by setting \(\psi=\phi\) and \(v=u\), without losing anything to a bound on the bias.

```lean
import Mathlib

open Function
open scoped NNReal Matrix Matrix.Norms.Operator

namespace DistributedLoop

variable {n s h : Type*} [Fintype n] [Fintype s] [Fintype h]

/-- State indices `n`, sensed channels `s`, and activation output channels `h`. -/
noncomputable def step (A : Matrix n n ℝ) (B : Matrix n h ℝ) (C : Matrix s n ℝ)
    (φ : (s → ℝ) → (h → ℝ)) (u x : n → ℝ) : n → ℝ :=
  A *ᵥ x + B *ᵥ (φ (C *ᵥ x)) + u

private theorem matrixLip {i j : Type*} [Fintype i] [Fintype j]
    (M : Matrix i j ℝ) {d : ℝ≥0} (hM : ‖M‖ ≤ (d : ℝ)) :
    LipschitzWith d (fun x : j → ℝ => M *ᵥ x) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hsub : M *ᵥ (x - y) = M *ᵥ x - M *ᵥ y :=
    map_sub (Matrix.mulVecLin M) x y
  simp only [dist_eq_norm]
  rw [← hsub]
  exact (Matrix.linfty_opNorm_mulVec M (x - y)).trans
    (mul_le_mul_of_nonneg_right hM (norm_nonneg _))

section Estimates

variable {A : Matrix n n ℝ} {B : Matrix n h ℝ} {C : Matrix s n ℝ}
variable {φ : (s → ℝ) → (h → ℝ)} {a b c L : ℝ≥0}
variable (hA : ‖A‖ ≤ (a : ℝ)) (hB : ‖B‖ ≤ (b : ℝ)) (hC : ‖C‖ ≤ (c : ℝ))
variable (hφ : LipschitzWith L φ)
include hA hB hC hφ

/-- The replacement controller `ψ` need not be Lipschitz. Its discrepancy is
measured only at the sensed value of the comparison state. -/
theorem step_perturbation (ψ : (s → ℝ) → (h → ℝ)) (u v x y : n → ℝ) :
    ‖step A B C φ u x - step A B C ψ v y‖ ≤
      ((a + b * L * c : ℝ≥0) : ℝ) * ‖x - y‖ +
        ((b : ℝ) * ‖φ (C *ᵥ y) - ψ (C *ᵥ y)‖ + ‖u - v‖) := by
  let N : (n → ℝ) → (n → ℝ) := fun z => B *ᵥ (φ (C *ᵥ z))
  let w : n → ℝ := B *ᵥ (ψ (C *ᵥ y))
  have hN : LipschitzWith (b * L * c) N :=
    ((matrixLip B hB).comp hφ).comp (matrixLip C hC)
  have hlin : ‖A *ᵥ x - A *ᵥ y‖ ≤ (a : ℝ) * ‖x - y‖ := by
    simpa only [dist_eq_norm] using (matrixLip A hA).dist_le_mul x y
  have hnom : ‖N x - N y‖ ≤ ((b * L * c : ℝ≥0) : ℝ) * ‖x - y‖ := by
    simpa only [dist_eq_norm] using hN.dist_le_mul x y
  have herr : ‖N y - w‖ ≤ (b : ℝ) * ‖φ (C *ᵥ y) - ψ (C *ᵥ y)‖ := by
    simpa only [N, w, dist_eq_norm] using
      (matrixLip B hB).dist_le_mul (φ (C *ᵥ y)) (ψ (C *ᵥ y))
  have he : step A B C φ u x - step A B C ψ v y =
      ((A *ᵥ x - A *ᵥ y) + (N x - N y)) + ((N y - w) + (u - v)) := by
    dsimp only [step, N, w]
    abel
  rw [he]
  calc
    _ ≤ ‖(A *ᵥ x - A *ᵥ y) + (N x - N y)‖ + ‖(N y - w) + (u - v)‖ :=
      norm_add_le _ _
    _ ≤ (‖A *ᵥ x - A *ᵥ y‖ + ‖N x - N y‖) + (‖N y - w‖ + ‖u - v‖) :=
      add_le_add (norm_add_le _ _) (norm_add_le _ _)
    _ ≤ ((a : ℝ) * ‖x - y‖ + ((b * L * c : ℝ≥0) : ℝ) * ‖x - y‖) +
          ((b : ℝ) * ‖φ (C *ᵥ y) - ψ (C *ᵥ y)‖ + ‖u - v‖) :=
      add_le_add (add_le_add hlin hnom) (add_le_add herr le_rfl)
    _ = _ := by simp only [NNReal.coe_add, add_mul]

/-- The common bias cancels. No assumption on `φ 0` is needed. -/
theorem step_norm_sub_le (u x y : n → ℝ) :
    ‖step A B C φ u x - step A B C φ u y‖ ≤
      ((a + b * L * c : ℝ≥0) : ℝ) * ‖x - y‖ := by
  simpa only [sub_self, norm_zero, mul_zero, add_zero] using
    (step_perturbation hA hB hC hφ φ u u x y)

theorem step_lipschitz (u : n → ℝ) :
    LipschitzWith (a + b * L * c) (step A B C φ u) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simpa only [dist_eq_norm] using (step_norm_sub_le hA hB hC hφ u x y)

theorem step_contracting (u : n → ℝ) (hq : a + b * L * c < 1) :
    ContractingWith (a + b * L * c) (step A B C φ u) :=
  ⟨hq, step_lipschitz hA hB hC hφ u⟩

theorem iterate_norm_sub_le (u x y : n → ℝ) (t : ℕ) :
    ‖(step A B C φ u)^[t] x - (step A B C φ u)^[t] y‖ ≤
      ((a + b * L * c : ℝ≥0) : ℝ) ^ t * ‖x - y‖ := by
  simpa only [dist_eq_norm, NNReal.coe_pow] using
    ((step_lipschitz hA hB hC hφ u).iterate t).dist_le_mul x y

/-- Sensitivity of equilibria, conditional on the two fixed-point equations.
In particular, this does not assume that `ψ` generates a contraction. -/
theorem equilibrium_shift (ψ : (s → ℝ) → (h → ℝ)) (u v x y : n → ℝ)
    (hq : a + b * L * c < 1)
    (hx : step A B C φ u x = x) (hy : step A B C ψ v y = y) :
    ‖x - y‖ ≤ ((b : ℝ) * ‖φ (C *ᵥ y) - ψ (C *ᵥ y)‖ + ‖u - v‖) /
      (1 - ((a + b * L * c : ℝ≥0) : ℝ)) := by
  have hh := step_perturbation hA hB hC hφ ψ u v x y
  rw [hx, hy] at hh
  have hreal : ((a + b * L * c : ℝ≥0) : ℝ) < 1 := hq
  apply (le_div_iff₀ (sub_pos.mpr hreal)).2
  nlinarith only [hh]

/-- Sufficient remaining gain margin under additive weight errors. -/
theorem perturbed_weights_contracting
    (D : Matrix n n ℝ) (E : Matrix n h ℝ) (G : Matrix s n ℝ)
    {da db dc : ℝ≥0}
    (hD : ‖D‖ ≤ (da : ℝ)) (hE : ‖E‖ ≤ (db : ℝ)) (hG : ‖G‖ ≤ (dc : ℝ))
    (u : n → ℝ) (hq : (a + da) + (b + db) * L * (c + dc) < 1) :
    ContractingWith ((a + da) + (b + db) * L * (c + dc))
      (step (A + D) (B + E) (C + G) φ u) := by
  refine step_contracting (A := A + D) (B := B + E) (C := C + G)
    (a := a + da) (b := b + db) (c := c + dc) ?_ ?_ ?_ hφ u hq
  · simpa only [NNReal.coe_add] using (norm_add_le A D).trans (add_le_add hA hD)
  · simpa only [NNReal.coe_add] using (norm_add_le B E).trans (add_le_add hB hE)
  · simpa only [NNReal.coe_add] using (norm_add_le C G).trans (add_le_add hC hG)

end Estimates

/-- Each channel applies ReLU using only its own sensed coordinate. -/
noncomputable def relu (z : s → ℝ) : s → ℝ := fun i => max 0 (z i)

theorem relu_lipschitz : LipschitzWith 1 (relu (s := s)) := by
  have hr : LipschitzWith 1 (fun t : ℝ => max 0 t) :=
    (LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)).const_max 0
  apply LipschitzWith.mk_one
  intro x y
  refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
  have hi : dist (max 0 (x i)) (max 0 (y i)) ≤ dist (x i) (y i) := by
    simpa only [NNReal.coe_one, one_mul] using hr.dist_le_mul (x i) (y i)
  exact hi.trans (dist_le_pi_dist x y i)

theorem relu_contracting {A : Matrix n n ℝ} {B : Matrix n s ℝ} {C : Matrix s n ℝ}
    {a b c : ℝ≥0}
    (hA : ‖A‖ ≤ (a : ℝ)) (hB : ‖B‖ ≤ (b : ℝ)) (hC : ‖C‖ ≤ (c : ℝ))
    (u : n → ℝ) (hq : a + b * c < 1) :
    ContractingWith (a + b * c) (step A B C relu u) := by
  have hq' : a + b * (1 : ℝ≥0) * c < 1 := by simpa only [mul_one] using hq
  simpa only [mul_one] using
    (step_contracting hA hB hC (relu_lipschitz (s := s)) u hq')

end DistributedLoop
```

**Sharpness.** With one state and one channel, take \(A=[a]\), \(B=[b]\), \(C=[c]\) with nonnegative entries and \(\phi(t)=Lt\). Then \(F(x)-F(y)=(a+bLc)(x-y)\), so no smaller coefficient works uniformly from these four bounds alone. At \(q=1\), the choice \(A=[1]\), \(B=C=[0]\), \(u=0\) gives the identity map: distances remain unchanged under every iterate. Conversely, failure of \(q<1\) does not prove instability; the norm estimates discard cancellation.

I used the supplied Mathlib source and did not run external API workers or a Lean compiler in this interface. The compilation check in the pinned project is `lake env lean DistributedLoop.lean`.