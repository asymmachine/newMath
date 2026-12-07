import Mathlib.Tactic
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
open scoped BigOperators

namespace FiniteLogitCE

variable {I : Type*} [Fintype I]

def Z (z : I → ℝ) : ℝ := ∑ i, Real.exp (z i)

def softmax (z : I → ℝ) (i : I) : ℝ := Real.exp (z i) / Z z

def probLoss (q p : I → ℝ) : ℝ := -(∑ i, q i * Real.log (p i))

def entropy (q : I → ℝ) : ℝ := probLoss q q

def crossEntropy (q z : I → ℝ) : ℝ := probLoss q (softmax z)

def KL (q p : I → ℝ) : ℝ := ∑ i, q i * Real.log (q i / p i)

def term (q p : I → ℝ) (i : I) : ℝ :=
  p i * InformationTheory.klFun (q i / p i)

-- Split before using log_div, so the argument never uses a log law at zero.
theorem probLoss_split (q p : I → ℝ) (hp : ∀ i, 0 < p i) :
    probLoss q p = entropy q + KL q p := by
  have h (i : I) :
      q i * Real.log (q i / p i) =
        q i * Real.log (q i) - q i * Real.log (p i) := by
    by_cases hi : q i = 0
    · simp [hi]
    · rw [Real.log_div hi (hp i).ne', mul_sub]
  simp only [probLoss, entropy, KL, h, Finset.sum_sub_distrib] <;> ring

theorem term_expand (q p : I → ℝ) (hp : ∀ i, 0 < p i) (i : I) :
    term q p i = q i * Real.log (q i / p i) + p i - q i := by
  have hc : p i * (q i / p i) = q i := by
    field_simp [(hp i).ne'] <;> ring
  calc
    term q p i =
        (p i * (q i / p i)) * Real.log (q i / p i) + p i -
          p i * (q i / p i) := by
            unfold term InformationTheory.klFun
            ring
    _ = _ := by rw [hc]

theorem KL_sum (q p : I → ℝ) (hp : ∀ i, 0 < p i)
    (hq1 : (∑ i, q i) = 1) (hp1 : (∑ i, p i) = 1) :
    KL q p = ∑ i, term q p i := by
  simp only [KL, term_expand q p hp, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, hq1, hp1] <;> ring

theorem term_nonneg (q p : I → ℝ) (hq : ∀ i, 0 ≤ q i)
    (hp : ∀ i, 0 < p i) (i : I) : 0 ≤ term q p i := by
  unfold term
  apply mul_nonneg (hp i).le
  apply InformationTheory.klFun_nonneg <;> exact div_nonneg (hq i) (hp i).le

theorem term_zero (q p : I → ℝ) (hq : ∀ i, 0 ≤ q i)
    (hp : ∀ i, 0 < p i) (i : I) :
    term q p i = 0 ↔ q i = p i := by
  have hK : InformationTheory.klFun (q i / p i) = 0 ↔ q i / p i = 1 := by
    apply InformationTheory.klFun_eq_zero_iff <;>
      exact div_nonneg (hq i) (hp i).le
  calc
    term q p i = 0 ↔ InformationTheory.klFun (q i / p i) = 0 := by
      simp [term, mul_eq_zero, (hp i).ne']
    _ ↔ q i / p i = 1 := hK
    _ ↔ q i = p i := by rw [div_eq_iff (hp i).ne', one_mul]

theorem KL_nonneg (q p : I → ℝ) (hq : ∀ i, 0 ≤ q i) (hp : ∀ i, 0 < p i)
    (hq1 : (∑ i, q i) = 1) (hp1 : (∑ i, p i) = 1) :
    0 ≤ KL q p := by
  rw [KL_sum q p hp hq1 hp1]
  exact Finset.sum_nonneg (fun i _ => term_nonneg q p hq hp i)

theorem KL_zero (q p : I → ℝ) (hq : ∀ i, 0 ≤ q i) (hp : ∀ i, 0 < p i)
    (hq1 : (∑ i, q i) = 1) (hp1 : (∑ i, p i) = 1) :
    KL q p = 0 ↔ q = p := by
  classical
  rw [KL_sum q p hp hq1 hp1]
  constructor
  · intro hs
    funext i
    have hi : term q p i ≤ ∑ j, term q p j :=
      Finset.single_le_sum (fun j _ => term_nonneg q p hq hp j)
        (Finset.mem_univ i)
    rw [hs] at hi
    exact (term_zero q p hq hp i).1
      (le_antisymm hi (term_nonneg q p hq hp i))
  · intro h
    apply Finset.sum_eq_zero
    intro i _
    exact (term_zero q p hq hp i).2 (congrFun h i)

-- Real-valued indicator and its sum, avoiding Nat-to-real count casts.
def mask (q : I → ℝ) (i : I) : ℝ := if q i = 0 then 1 else 0
def holes (q : I → ℝ) : ℝ := ∑ i, mask q i
def fill (q : I → ℝ) (t : ℝ) (i : I) : ℝ := q i + mask q i * t
def smooth (q : I → ℝ) (t : ℝ) (i : I) : ℝ := Real.log (fill q t i)

theorem holes_nonneg (q : I → ℝ) : 0 ≤ holes q := by
  unfold holes
  apply Finset.sum_nonneg
  intro i _
  by_cases hi : q i = 0 <;> simp [mask, hi]

theorem fill_pos (q : I → ℝ) (t : ℝ) (hq : ∀ i, 0 ≤ q i)
    (ht : 0 < t) (i : I) : 0 < fill q t i := by
  by_cases hi : q i = 0
  · simpa [fill, mask, hi] using ht
  · simpa [fill, mask, hi] using lt_of_le_of_ne (hq i) (Ne.symm hi)

variable [hn : Nonempty I]
include hn

theorem Z_pos (z : I → ℝ) : 0 < Z z := by
  classical
  unfold Z
  exact Finset.sum_pos (fun i _ => Real.exp_pos (z i)) Finset.univ_nonempty

theorem softmax_pos (z : I → ℝ) (i : I) : 0 < softmax z i :=
  div_pos (Real.exp_pos _) (Z_pos z)

theorem sum_softmax (z : I → ℝ) : (∑ i, softmax z i) = 1 := by
  unfold softmax
  rw [← Finset.sum_div]
  exact div_self (Z_pos z).ne'

theorem entropy_le (q z : I → ℝ) (hq : ∀ i, 0 ≤ q i)
    (h1 : (∑ i, q i) = 1) : entropy q ≤ crossEntropy q z := by
  unfold crossEntropy
  rw [probLoss_split q (softmax z) (softmax_pos z)]
  exact le_add_of_nonneg_right
    (KL_nonneg q (softmax z) hq (softmax_pos z) h1 (sum_softmax z))

theorem crossEntropy_eq_entropy_iff (q z : I → ℝ) (hq : ∀ i, 0 ≤ q i)
    (h1 : (∑ i, q i) = 1) :
    crossEntropy q z = entropy q ↔ softmax z = q := by
  unfold crossEntropy
  rw [probLoss_split q (softmax z) (softmax_pos z)]
  have h := KL_zero q (softmax z) hq (softmax_pos z) h1 (sum_softmax z)
  constructor
  · intro he
    exact (h.mp (by linarith only [he])).symm
  · intro he
    rw [h.mpr he.symm, add_zero]

theorem softmax_log_fiber (q z : I → ℝ) (hp : ∀ i, 0 < q i)
    (h1 : (∑ i, q i) = 1) :
    softmax z = q ↔ ∃ c : ℝ, ∀ i, z i = Real.log (q i) + c := by
  constructor
  · intro h
    refine ⟨Real.log (Z z), ?_⟩
    intro i
    have hi : softmax z i = q i := congrFun h i
    rw [← hi, softmax, Real.log_div (Real.exp_pos _).ne' (Z_pos z).ne',
      Real.log_exp] <;> ring
  · rintro ⟨c, hc⟩
    have he (i : I) : Real.exp (z i) = q i * Real.exp c := by
      rw [hc i, Real.exp_add, Real.exp_log (hp i)]
    have hZ : Z z = Real.exp c := by
      simp only [Z, he, ← Finset.sum_mul, h1, one_mul]
    funext i
    change Real.exp (z i) / Z z = q i
    apply (div_eq_iff (Z_pos z).ne').2
    rw [hZ, he i]

theorem ce_logits (q z : I → ℝ) (h1 : (∑ i, q i) = 1) :
    crossEntropy q z = Real.log (Z z) - ∑ i, q i * z i := by
  have h (i : I) : q i * Real.log (softmax z i) =
      q i * z i - q i * Real.log (Z z) := by
    rw [softmax, Real.log_div (Real.exp_pos _).ne' (Z_pos z).ne',
      Real.log_exp, mul_sub]
  simp only [crossEntropy, probLoss, h, Finset.sum_sub_distrib,
    ← Finset.sum_mul, h1, one_mul] <;> ring

theorem smooth_loss (q : I → ℝ) (t : ℝ) (hq : ∀ i, 0 ≤ q i)
    (h1 : (∑ i, q i) = 1) (ht : 0 < t) :
    crossEntropy q (smooth q t) = entropy q + Real.log (1 + holes q * t) := by
  have he (i : I) : Real.exp (smooth q t i) = fill q t i :=
    Real.exp_log (fill_pos q t hq ht i)
  have hz : Z (smooth q t) = 1 + holes q * t := by
    simp only [Z, he, fill, Finset.sum_add_distrib, ← Finset.sum_mul, holes, h1]
  have hw (i : I) : q i * smooth q t i = q i * Real.log (q i) := by
    by_cases hi : q i = 0 <;> simp [smooth, fill, mask, hi]
  rw [ce_logits q (smooth q t) h1, hz]
  simp only [hw, entropy, probLoss] <;> ring

theorem below_of_entropy_lt (q : I → ℝ) (hq : ∀ i, 0 ≤ q i)
    (h1 : (∑ i, q i) = 1) {b : ℝ} (hb : entropy q < b) :
    ∃ z : I → ℝ, crossEntropy q z < b := by
  have hk := holes_nonneg q
  have hd : 0 < holes q + 1 := by linarith
  let t := (b - entropy q) / (holes q + 1)
  have ht : 0 < t := div_pos (sub_pos.mpr hb) hd
  have hm : t * (holes q + 1) = b - entropy q := by
    dsimp only [t]
    field_simp [hd.ne'] <;> ring
  have hs : 0 < 1 + holes q * t := by
    linarith only [mul_nonneg hk ht.le]
  have hl := Real.log_le_sub_one_of_pos hs
  refine ⟨smooth q t, ?_⟩
  rw [smooth_loss q t hq h1 ht]
  nlinarith only [ht, hm, hl]

theorem isGLB_values (q : I → ℝ) (hq : ∀ i, 0 ≤ q i)
    (h1 : (∑ i, q i) = 1) :
    IsGLB (Set.range (crossEntropy q)) (entropy q) := by
  constructor
  · rintro b ⟨z, rfl⟩
    exact entropy_le q z hq h1
  · intro b hb
    by_contra! h
    obtain ⟨z, hz⟩ := below_of_entropy_lt q hq h1 h
    have hl : b ≤ crossEntropy q z := by
      apply hb
      exact ⟨z, rfl⟩
    exact (not_lt_of_ge hl) hz

theorem isMinOn_crossEntropy_iff (q z : I → ℝ) (hq : ∀ i, 0 ≤ q i)
    (h1 : (∑ i, q i) = 1) :
    IsMinOn (crossEntropy q) Set.univ z ↔ softmax z = q := by
  change (∀ w ∈ (Set.univ : Set (I → ℝ)), crossEntropy q z ≤ crossEntropy q w) ↔ _
  constructor
  · intro hm
    have hl : crossEntropy q z ∈ lowerBounds (Set.range (crossEntropy q)) := by
      rintro b ⟨w, rfl⟩
      exact hm w (Set.mem_univ w)
    have hu : crossEntropy q z ≤ entropy q := by
      apply (isGLB_values q hq h1).2
      exact hl
    exact (crossEntropy_eq_entropy_iff q z hq h1).1
      (le_antisymm hu (entropy_le q z hq h1))
  · intro he w _
    calc
      crossEntropy q z = entropy q := (crossEntropy_eq_entropy_iff q z hq h1).2 he
      _ ≤ crossEntropy q w := entropy_le q w hq h1

theorem exists_min_iff (q : I → ℝ) (hq : ∀ i, 0 ≤ q i)
    (h1 : (∑ i, q i) = 1) :
    (∃ z : I → ℝ, IsMinOn (crossEntropy q) Set.univ z) ↔ ∀ i, 0 < q i := by
  constructor
  · rintro ⟨z, hz⟩ i
    have he := (isMinOn_crossEntropy_iff q z hq h1).1 hz
    rw [← he]
    exact softmax_pos z i
  · intro hp
    let z : I → ℝ := fun i => Real.log (q i)
    refine ⟨z, (isMinOn_crossEntropy_iff q z hq h1).2 ?_⟩
    apply (softmax_log_fiber q z hp h1).2
    exact ⟨0, fun i => by simp [z]⟩

theorem isMinOn_iff_log_add (q z : I → ℝ) (hp : ∀ i, 0 < q i)
    (h1 : (∑ i, q i) = 1) :
    IsMinOn (crossEntropy q) Set.univ z ↔
      ∃ c : ℝ, ∀ i, z i = Real.log (q i) + c :=
  (isMinOn_crossEntropy_iff q z (fun i => (hp i).le) h1).trans
    (softmax_log_fiber q z hp h1)

end FiniteLogitCE
end
