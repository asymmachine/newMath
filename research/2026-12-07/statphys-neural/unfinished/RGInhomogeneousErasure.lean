import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section

open Filter
open scoped Topology

namespace InhomogeneousErasure

/-- Coordinate ℓ¹ discrepancy; only equal-length inputs are used below. -/
def l1 : List ℝ → List ℝ → ℝ
  | x :: xs, y :: ys => |x - y| + l1 xs ys
  | _, _ => 0

theorem l1_eq_zipWith_sum (a b : List ℝ) :
    l1 a b = (List.zipWith (fun x y : ℝ => |x - y|) a b).sum := by
  induction a generalizing b with
  | nil => cases b <;> simp [l1]
  | cons x xs ih =>
      cases b with
      | nil => simp [l1]
      | cons y ys => simp [l1, ih]

theorem prod_abs_le {r : ℝ} (hr : 0 ≤ r) :
    ∀ a : List ℝ, (∀ x ∈ a, |x| ≤ r) →
      |a.prod| ≤ r ^ a.length := by
  intro a
  induction a with
  | nil =>
      intro ha
      simp
  | cons x xs ih =>
      intro ha
      have hx : |x| ≤ r := ha x (by simp)
      have hxs : ∀ z ∈ xs, |z| ≤ r :=
        fun z hz => ha z (by simp [hz])
      rw [List.prod_cons, abs_mul, List.length_cons, pow_succ]
      calc
        |x| * |xs.prod| ≤ r * r ^ xs.length :=
          mul_le_mul hx (ih hxs) (abs_nonneg _) hr
        _ = r ^ xs.length * r := mul_comm _ _

/-- The sharp ℓ¹ perturbation bound, including empty lists and r = 0. -/
theorem product_l1 {r : ℝ} (hr : 0 ≤ r) :
    ∀ a b : List ℝ, a.length = b.length →
      (∀ x ∈ a, |x| ≤ r) → (∀ y ∈ b, |y| ≤ r) →
      |a.prod - b.prod| ≤ r ^ (a.length - 1) * l1 a b := by
  intro a
  induction a with
  | nil =>
      intro b hlen ha hb
      have hb0 : b = [] := List.length_eq_zero_iff.mp hlen.symm
      subst b
      simp [l1]
  | cons x xs ih =>
      intro b hlen ha hb
      cases b with
      | nil => simp at hlen
      | cons y ys =>
          have hlen' : xs.length = ys.length := Nat.succ.inj hlen
          have hx : |x| ≤ r := ha x (by simp)
          have hy : |y| ≤ r := hb y (by simp)
          have hxs : ∀ z ∈ xs, |z| ≤ r :=
            fun z hz => ha z (by simp [hz])
          have hys : ∀ z ∈ ys, |z| ≤ r :=
            fun z hz => hb z (by simp [hz])
          cases xs with
          | nil =>
              have hys0 : ys = [] :=
                List.length_eq_zero_iff.mp hlen'.symm
              subst ys
              simp [l1]
          | cons z zs =>
              have hi := ih ys hlen' hxs hys
              have hp := prod_abs_le hr (z :: zs) hxs
              calc
                |(x :: z :: zs).prod - (y :: ys).prod|
                    = |(x - y) * (z :: zs).prod +
                        y * ((z :: zs).prod - ys.prod)| := by
                          simp only [List.prod_cons]
                          congr 1 <;> ring
                _ ≤ |(x - y) * (z :: zs).prod| +
                      |y * ((z :: zs).prod - ys.prod)| :=
                    abs_add_le _ _
                _ = |x - y| * |(z :: zs).prod| +
                      |y| * |(z :: zs).prod - ys.prod| := by
                        rw [abs_mul, abs_mul]
                _ ≤ |x - y| * r ^ (z :: zs).length +
                      r * (r ^ ((z :: zs).length - 1) *
                        l1 (z :: zs) ys) :=
                    add_le_add
                      (mul_le_mul_of_nonneg_left hp (abs_nonneg _))
                      (mul_le_mul hy hi (abs_nonneg _) hr)
                _ = r ^ ((x :: z :: zs).length - 1) *
                      l1 (x :: z :: zs) (y :: ys) := by
                        simp only [List.length_cons,
                          Nat.add_sub_cancel, l1, pow_succ]
                        ring

theorem l1_le {δ : ℝ} {a b : List ℝ}
    (h : List.Forall₂ (fun x y => |x - y| ≤ δ) a b) :
    l1 a b ≤ (a.length : ℝ) * δ := by
  induction h with
  | nil => simp [l1]
  | cons hxy hrest ih =>
      simp only [l1, List.length_cons, Nat.cast_add, Nat.cast_one]
      nlinarith

/-- Forall₂ includes the equal-length requirement. No δ ≥ 0 assumption
is needed: it follows on nonempty inputs, and the empty case is zero. -/
theorem product_uniform {r δ : ℝ} (hr : 0 ≤ r)
    (a b : List ℝ)
    (ha : ∀ x ∈ a, |x| ≤ r)
    (hb : ∀ y ∈ b, |y| ≤ r)
    (hδ : List.Forall₂ (fun x y => |x - y| ≤ δ) a b) :
    |a.prod - b.prod| ≤
      (a.length : ℝ) * δ * r ^ (a.length - 1) := by
  calc
    |a.prod - b.prod| ≤ r ^ (a.length - 1) * l1 a b :=
      product_l1 hr a b hδ.length_eq ha hb
    _ ≤ r ^ (a.length - 1) * ((a.length : ℝ) * δ) :=
      mul_le_mul_of_nonneg_left (l1_le hδ) (pow_nonneg hr _)
    _ = (a.length : ℝ) * δ * r ^ (a.length - 1) := by ring

/-- Elementary geometric majorant for the polynomial prefactor. -/
private theorem tangent_majorant {r q : ℝ}
    (hr : 0 ≤ r) (hrq : r ≤ q) (n : ℕ) :
    (n : ℝ) * r ^ (n - 1) * (q - r) ≤ q ^ n := by
  have hq : 0 ≤ q := hr.trans hrq
  have hp : ∀ m : ℕ, r ^ m ≤ q ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ, pow_succ]
        exact mul_le_mul ih hrq hr (pow_nonneg hq _)
  have hs : ∀ m : ℕ,
      ((m + 1 : ℕ) : ℝ) * r ^ m * (q - r) ≤ q ^ (m + 1) := by
    intro m
    induction m with
    | zero =>
        norm_num
        linarith
    | succ m ih =>
        calc
          ((m + 1 + 1 : ℕ) : ℝ) * r ^ (m + 1) * (q - r)
              = r * (((m + 1 : ℕ) : ℝ) * r ^ m * (q - r)) +
                  r ^ (m + 1) * (q - r) := by
                    push_cast
                    simp only [pow_succ]
                    ring
          _ ≤ r * q ^ (m + 1) + q ^ (m + 1) * (q - r) :=
            add_le_add
              (mul_le_mul_of_nonneg_left ih hr)
              (mul_le_mul_of_nonneg_right (hp (m + 1))
                (sub_nonneg.mpr hrq))
          _ = q ^ (m + 1 + 1) := by
            simp only [pow_succ]
            ring
  cases n with
  | zero => simp
  | succ m =>
      simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using hs m

theorem sensitivity_tendsto {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) (δ : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * δ * r ^ (n - 1))
      atTop (𝓝 0) := by
  let q : ℝ := (r + 1) / 2
  have hrq : r ≤ q := by dsimp [q]; linarith
  have hq0 : 0 ≤ q := hr.trans hrq
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hgap : 0 < q - r := by dsimp [q]; linarith
  have hb (n : ℕ) :
      (n : ℝ) * r ^ (n - 1) ≤ (q - r)⁻¹ * q ^ n := by
    have h := tangent_majorant hr hrq n
    have hd : (n : ℝ) * r ^ (n - 1) ≤ q ^ n / (q - r) :=
      (le_div_iff₀ hgap).2 h
    simpa only [div_eq_mul_inv, mul_comm] using hd
  have hz :
      Tendsto (fun n : ℕ => (n : ℝ) * r ^ (n - 1))
        atTop (𝓝 0) := by
    refine squeeze_zero
      (fun n => mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hr _))
      hb ?_
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul
        ((q - r)⁻¹)
  simpa [mul_assoc, mul_left_comm, mul_comm] using hz.mul_const δ

theorem dyadic_atTop :
    Tendsto (fun k : ℕ => (2 : ℕ) ^ k) atTop atTop := by
  have hg : ∀ k : ℕ, k ≤ (2 : ℕ) ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
        have hp : 0 < (2 : ℕ) ^ k := pow_pos (by norm_num) _
        rw [pow_succ]
        omega
  refine tendsto_atTop.2 ?_
  intro b
  filter_upwards [eventually_ge_atTop b] with k hk
  exact hk.trans (hg k)

theorem dyadic_sensitivity_tendsto {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) (δ : ℝ) :
    Tendsto
      (fun k : ℕ =>
        (((2 : ℕ) ^ k : ℕ) : ℝ) * δ * r ^ ((2 : ℕ) ^ k - 1))
      atTop (𝓝 0) :=
  (sensitivity_tendsto hr hr1 δ).comp dyadic_atTop

/-- Actual erasure for arbitrary growing, possibly different blocks.
Taking w k = 2^k gives the inhomogeneous dyadic RG-block statement. -/
theorem block_erasure {r δ : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1)
    (w : ℕ → ℕ) (hw : Tendsto w atTop atTop)
    (a b : ℕ → List ℝ)
    (hlen : ∀ k, (a k).length = w k)
    (ha : ∀ k, ∀ x ∈ a k, |x| ≤ r)
    (hb : ∀ k, ∀ y ∈ b k, |y| ≤ r)
    (hδ : ∀ k,
      List.Forall₂ (fun x y => |x - y| ≤ δ) (a k) (b k)) :
    Tendsto (fun k => |(a k).prod - (b k).prod|)
      atTop (𝓝 0) := by
  refine squeeze_zero (fun k => abs_nonneg _) ?_
    ((sensitivity_tendsto hr hr1 δ).comp hw)
  intro k
  simpa only [hlen k, Function.comp_apply] using
    product_uniform hr (a k) (b k) (ha k) (hb k) (hδ k)

end InhomogeneousErasure
