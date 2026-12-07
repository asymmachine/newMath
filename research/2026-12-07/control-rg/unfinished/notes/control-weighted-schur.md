The certificate gives a **closed-disk bound** \(\|\lambda\|\le q\); strict Schur stability uses the additional hypothesis \(q<1\). The key is to maximize \(\|v_i\|/w_i\), not \(\|v_i\|\). Its maximum \(c\) is positive because \(v\ne0\). At a maximizing index \(i\), the row estimate gives
\[
\|\lambda\|\,\|v_i\|
=\|(Av)_i\|
\le c\sum_j\|A_{ij}\|w_j
\le q\,c w_i
=q\|v_i\|.
\]
Here \(\|v_i\|>0\), so cancellation is valid. No separate `Nonempty` or \(q\ge0\) assumption is needed.

The file below also gives a feedback perturbation certificate: if \(F\) is the nominal closed-loop matrix and the gain changes by \(\Delta\) through an input matrix \(B\), the certified radius for \(F+B\Delta\) is \(q+bd\). The state and input index types may differ.

```lean
import Mathlib

open scoped BigOperators Matrix
open WithLp

namespace WeightedSchur

/-- Input coordinate weights `w`, output coordinate weights `u`, row gain `q`. -/
def RowsLE {m n : Type*} [Fintype n] (A : Matrix m n ℂ)
    (w : n → ℝ) (u : m → ℝ) (q : ℝ) : Prop :=
  ∀ i, (∑ j, ‖A i j‖ * w j) ≤ q * u i

private theorem factor_scale {n : Type*} [Fintype n]
    (f w : n → ℝ) (c : ℝ) :
    (∑ j, f j * (c * w j)) = c * (∑ j, f j * w j) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

section Rectangular

variable {m n : Type*} [Fintype n]
variable {A E : Matrix m n ℂ} {w : n → ℝ} {u : m → ℝ} {q e : ℝ}

/-- Action on a box: this estimate applies to every vector, not just eigenvectors. -/
theorem mulVec_box (hA : RowsLE A w u q)
    {x : n → ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hx : ∀ j, ‖x j‖ ≤ c * w j) (i : m) :
    ‖(A *ᵥ x) i‖ ≤ q * (c * u i) := by
  calc
    ‖(A *ᵥ x) i‖ = ‖∑ j, A i j * x j‖ := rfl
    _ ≤ ∑ j, ‖A i j * x j‖ := norm_sum_le _ _
    _ = ∑ j, ‖A i j‖ * ‖x j‖ := by simp only [norm_mul]
    _ ≤ ∑ j, ‖A i j‖ * (c * w j) :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hx j) (norm_nonneg _)
    _ = c * (∑ j, ‖A i j‖ * w j) := factor_scale _ _ _
    _ ≤ c * (q * u i) := mul_le_mul_of_nonneg_left (hA i) hc
    _ = q * (c * u i) := by ring

theorem rows_add (hw : ∀ j, 0 ≤ w j)
    (hA : RowsLE A w u q) (hE : RowsLE E w u e) :
    RowsLE (A + E) w u (q + e) := by
  intro i
  calc
    (∑ j, ‖(A + E) i j‖ * w j)
        ≤ ∑ j, (‖A i j‖ + ‖E i j‖) * w j :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (norm_add_le (A i j) (E i j)) (hw j)
    _ = (∑ j, ‖A i j‖ * w j) + (∑ j, ‖E i j‖ * w j) := by
      simp only [add_mul, Finset.sum_add_distrib]
    _ ≤ q * u i + e * u i := add_le_add (hA i) (hE i)
    _ = (q + e) * u i := by ring

end Rectangular

/-- Composition through an intermediate coordinate space with weights `u`. -/
theorem rows_mul {l m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix l m ℂ} {B : Matrix m n ℂ}
    {w : n → ℝ} {u : m → ℝ} {t : l → ℝ} {a b : ℝ}
    (hw : ∀ j, 0 ≤ w j) (hb : 0 ≤ b)
    (hA : RowsLE A u t a) (hB : RowsLE B w u b) :
    RowsLE (A * B) w t (a * b) := by
  intro i
  calc
    (∑ j, ‖(A * B) i j‖ * w j)
        ≤ ∑ j, (∑ k, ‖A i k‖ * ‖B k j‖) * w j := by
      apply Finset.sum_le_sum
      intro j _
      refine mul_le_mul_of_nonneg_right ?_ (hw j)
      simpa only [Matrix.mul_apply, norm_mul] using
        (norm_sum_le Finset.univ (fun k : m => A i k * B k j))
    _ = ∑ k, ‖A i k‖ * (∑ j, ‖B k j‖ * w j) := by
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    _ ≤ ∑ k, ‖A i k‖ * (b * u k) :=
      Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (hB k) (norm_nonneg _)
    _ = b * (∑ k, ‖A i k‖ * u k) := factor_scale _ _ _
    _ ≤ b * (a * t i) := mul_le_mul_of_nonneg_left (hA i) hb
    _ = (a * b) * t i := by ring

section Square

variable {n : Type*} [Fintype n]
variable {A E : Matrix n n ℂ} {w : n → ℝ} {q e : ℝ}

/-- The concrete eigenpair bound. `hv` supplies an index even though there
is no `Nonempty n` typeclass assumption. -/
theorem norm_le_of_eigenpair (hw : ∀ j, 0 < w j) (hA : RowsLE A w w q)
    {μ : ℂ} {v : n → ℂ} (hv : v ≠ 0) (hev : A *ᵥ v = μ • v) :
    ‖μ‖ ≤ q := by
  classical
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  have hk0 : v k ≠ 0 := hk
  let r : n → ℝ := fun j => ‖v j‖ / w j
  obtain ⟨i, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset n) r
      ⟨k, Finset.mem_univ k⟩
  have hr : 0 < r i :=
    lt_of_lt_of_le
      (show 0 < r k from div_pos (norm_pos_iff.mpr hk0) (hw k))
      (hmax k (Finset.mem_univ k))
  have hbox (j : n) : ‖v j‖ ≤ r i * w j :=
    (div_le_iff₀ (hw j)).mp (hmax j (Finset.mem_univ j))
  have htight : r i * w i = ‖v i‖ :=
    div_mul_cancel₀ _ (hw i).ne'
  have hvi : 0 < ‖v i‖ := by
    rw [← htight]
    exact mul_pos hr (hw i)
  have hprod : ‖μ‖ * ‖v i‖ ≤ q * ‖v i‖ := by
    calc
      ‖μ‖ * ‖v i‖ = ‖(A *ᵥ v) i‖ := by
        rw [hev]
        exact (norm_mul μ (v i)).symm
      _ ≤ q * (r i * w i) := mulVec_box hA hr.le hbox i
      _ = q * ‖v i‖ := by rw [htight]
  exact le_of_not_gt fun h =>
    (not_lt_of_ge hprod) (mul_lt_mul_of_pos_right h hvi)

variable [DecidableEq n]

/-- The bound on Mathlib's complex matrix spectrum. The use of `toLpLin`
here is just spectrum transport; there is no Hermitian hypothesis and
the numerical bound is not a Euclidean operator norm bound. -/
theorem norm_le_of_mem_spectrum (hw : ∀ j, 0 < w j)
    (hA : RowsLE A w w q) {μ : ℂ} (hμ : μ ∈ spectrum ℂ A) :
    ‖μ‖ ≤ q := by
  let T : Module.End ℂ (EuclideanSpace ℂ n) := Matrix.toLpLin 2 2 A
  have hs : μ ∈ spectrum ℂ T := by
    simpa only [T, Matrix.spectrum_toLpLin] using hμ
  have hEV : T.HasEigenvalue μ := by
    first
    | rwa [Module.End.hasEigenvalue_iff_mem_spectrum]
    | exact Module.End.hasEigenvalue_of_mem_spectrum hs
    | exact?
  obtain ⟨z, hz⟩ : ∃ z, T.HasEigenvector μ z := by
    first | exact hEV.exists_hasEigenvector | exact?
  refine norm_le_of_eigenpair (v := ofLp z) hw hA ?_ ?_
  · exact (ofLp_eq_zero 2).ne.2 hz.2
  · have heq : T z = μ • z := by
      first
      | exact hz.apply_eq_smul
      | exact Module.End.mem_eigenspace_iff.mp hz.1
    simpa [T, Matrix.toLpLin_apply] using!
      (congrArg (fun x : EuclideanSpace ℂ n => ofLp x) heq)

theorem disk_of_rows (hw : ∀ j, 0 < w j)
    (hA : RowsLE A w w q) (hq : q < 1) :
    ∀ μ ∈ spectrum ℂ A, ‖μ‖ < 1 :=
  fun _ hμ => lt_of_le_of_lt (norm_le_of_mem_spectrum hw hA hμ) hq

theorem perturbed_disk (hw : ∀ j, 0 < w j)
    (hA : RowsLE A w w q) (hE : RowsLE E w w e) (hmargin : q + e < 1) :
    ∀ μ ∈ spectrum ℂ (A + E), ‖μ‖ < 1 :=
  disk_of_rows hw (rows_add (fun j => (hw j).le) hA hE) hmargin

/-- Check the certificate on real entries before complexification. -/
theorem complex_rows {P : Matrix n n ℝ}
    (hP : ∀ i, (∑ j, |P i j| * w j) ≤ q * w i) :
    RowsLE (P.map (algebraMap ℝ ℂ)) w w q := by
  intro i
  change (∑ j, ‖((P i j : ℝ) : ℂ)‖ * w j) ≤ q * w i
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hP i

/-- Schur stability in the sense of roadmap §5.1, not a test on the
real spectrum of `P`. -/
theorem real_disk {P : Matrix n n ℝ} (hw : ∀ j, 0 < w j)
    (hP : ∀ i, (∑ j, |P i j| * w j) ≤ q * w i) (hq : q < 1) :
    ∀ μ ∈ spectrum ℂ (P.map (algebraMap ℝ ℂ)), ‖μ‖ < 1 :=
  disk_of_rows hw (complex_rows hP) hq

end Square

/-- `F` is the nominal closed loop. A gain error `Δ` from states to inputs
induces a closed-loop error `B * Δ` from states to states. -/
theorem feedback_disk {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {F : Matrix n n ℂ} {B : Matrix n m ℂ} {Δ : Matrix m n ℂ}
    {w : n → ℝ} {u : m → ℝ} {q b d : ℝ}
    (hw : ∀ j, 0 < w j) (hd : 0 ≤ d)
    (hF : RowsLE F w w q) (hB : RowsLE B u w b) (hΔ : RowsLE Δ w u d)
    (hmargin : q + b * d < 1) :
    ∀ μ ∈ spectrum ℂ (F + B * Δ), ‖μ‖ < 1 :=
  perturbed_disk hw hF (rows_mul (fun j => (hw j).le) hd hB hΔ) hmargin

noncomputable def twoNode : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 2; 1 / 8, 0]

noncomputable def scales : Fin 2 → ℝ := ![4, 1]

/-- The unweighted first row sums to 2. With scales `(4,1)` the
nominal gain is at most `1/2`, leaving room for an error gain `1/4`. -/
theorem twoNode_robust {E : Matrix (Fin 2) (Fin 2) ℂ}
    (hE : RowsLE E scales scales (1 / 4)) :
    ∀ μ ∈ spectrum ℂ (twoNode.map (algebraMap ℝ ℂ) + E), ‖μ‖ < 1 := by
  have hw : ∀ i, 0 < scales i := by
    intro i
    fin_cases i <;> norm_num [scales]
  have hA : RowsLE (twoNode.map (algebraMap ℝ ℂ)) scales scales (1 / 2) := by
    apply complex_rows
    intro i
    fin_cases i <;> norm_num [twoNode, scales, Fin.sum_univ_two]
  exact perturbed_disk hw hA hE (by norm_num)

/-- Nonnegative weights do not suffice. With zero weight, even the
one-dimensional identity passes the row test at `q = 0`. -/
example :
    RowsLE (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 0 ∧
    ∃ v : Fin 1 → ℂ, v ≠ 0 ∧
      (1 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ v = (1 : ℂ) • v ∧
      ¬ ‖(1 : ℂ)‖ ≤ (0 : ℝ) := by
  refine ⟨?_, (fun _ => 1), ?_, ?_, ?_⟩
  · intro i
    simp
  · intro h
    exact one_ne_zero (congrFun h (0 : Fin 1))
  · simp
  · norm_num

end WeightedSchur
```

For a learned controller, `hΔ` is a **premise** about its gain error, not something inferred from training. The result certifies the specified finite matrix; it does not establish nonlinear closed-loop stability or hardware validity.

**Verification status:** I had the supplied source excerpts but no external API or Lean execution tool in this session. I have not independently compiler-checked the file at the pin. The check in the pinned project is `lake env lean WeightedSchur.lean`.