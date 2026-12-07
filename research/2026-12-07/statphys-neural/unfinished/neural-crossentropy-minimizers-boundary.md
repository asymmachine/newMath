Let \(I\) be a nonempty finite set, and let \(q:I\to[0,\infty)\) satisfy \(\sum_i q_i=1\). Write
\[
 Z(z)=\sum_i e^{z_i},\qquad p_i(z)=\frac{e^{z_i}}{Z(z)},\qquad
 C_q(z)=-\sum_i q_i\log p_i(z),\qquad H(q)=-\sum_{i:q_i>0}q_i\log q_i .
\]
Then **\(\inf_{z\in\mathbb R^I} C_q(z)=H(q)\)**, and the full minimizer set is
\[
 \operatorname{argmin} C_q =
 \begin{cases}
 \{\,(\log q_i+c)_{i\in I}:c\in\mathbb R\,\}, & \text{if every }q_i>0,\\
 \varnothing, & \text{if some }q_i=0.
 \end{cases}
\]

**Source connection.** This proves the `isMinOn_crossEntropy_iff` target of `SoftmaxCrossEntropyAndAttention-1.5.md`, §1.5, including the infimum that the section uses en route. The logit identity used below is the one in `SoftmaxCrossEntropyAndAttention-1.4.md`, §1.4 (Goodfellow–Bengio–Courville, §6.2.2.3, eq. (6.30)). The loss decomposition is the finite-distribution identity cited in §1.5 (Goodfellow–Bengio–Courville, §3.13, eq. (3.51)). Neither the derivative in §1.4 nor a softmax Jacobian bound is needed.

### Proof

**1. The lower bound and its equality case.** Fix \(z\) and abbreviate \(p=p(z)\). The denominator \(Z(z)\) is positive, so every \(p_i>0\), and \(\sum_i p_i=1\). Define \(r\log r\) at \(r=0\) to be zero, and put
\[
 K(r)=r\log r+1-r\qquad(r\ge 0).
\]
Here \(K(0)=1\), \(K(1)=0\), and on \((0,\infty)\) its derivative is \(\log r\), negative below \(1\) and positive above \(1\). Thus \(K\ge 0\) and \(K(r)=0\) exactly at \(r=1\).

On \(q_i>0\), subtract the logarithms; on \(q_i=0\), the loss and entropy summands both vanish. This gives
\[
 C_q(z)-H(q)
 =\sum_{i:q_i>0}q_i\log(q_i/p_i)
 =\sum_{i\in I}p_i K(q_i/p_i).
\]
For the second equality the additional summands in the expansion are \(p_i-q_i\), whose sum is zero. In particular, the **last sum runs over all classes**: a zero target contributes \(p_iK(0)=p_i>0\) there. This proves
\[
 C_q(z)\ge H(q),\qquad C_q(z)=H(q)\ \Longleftrightarrow\ p(z)=q,
\]
since a finite sum of nonnegative terms vanishes exactly when every term does.

**2. Sharpness even at a boundary target.** Let \(k=\#\{i:q_i=0\}\). For \(\epsilon>0\) use the finite logits
\[
 a_i^\epsilon=\begin{cases}q_i&q_i>0,\\ \epsilon&q_i=0,\end{cases}
 \qquad z_i^\epsilon=\log a_i^\epsilon.
\]
Then \(Z(z^\epsilon)=1+k\epsilon\). By \(\log p_i(z)=z_i-\log Z(z)\) and unit target mass,
\[
 C_q(z^\epsilon)=\log Z(z^\epsilon)-\sum_i q_i z_i^\epsilon
                 =H(q)+\log(1+k\epsilon).
\]
Explicitly, for \(\epsilon_n=1/(n+1)\), \(n\ge 0\), the gap is between \(0\) and \(k/(n+1)\), by \(\log(1+x)\le x\) for \(x\ge0\). Thus the lower bound in step 1 is the infimum. This sharpness step is needed: a strict pointwise lower bound alone would not exclude a minimum *above* the bound.

**3. Attainment and the logit fiber.** By steps 1–2, \(z\) is a minimizer exactly when \(p(z)=q\). If any \(q_i=0\), positivity of \(p_i(z)\) rules this out at every finite \(z\). Otherwise, \(p(z)=q\) implies \(e^{z_i}=q_i Z(z)\), hence \(z_i=\log q_i+\log Z(z)\) with the *same* additive constant for all \(i\). Conversely, for any \(c\), logits \(z_i=\log q_i+c\) have \(Z(z)=e^c\sum_i q_i=e^c\), so \(p(z)=q\).

This includes a one-hot target on at least two classes (infimum zero, never attained) and a single class (all logits minimize). In fact \(C_q(z+c\mathbf 1)=C_q(z)\) for every \(z,c\); taking two distinct points on such a line disproves global strict convexity.

**Sign limitation.** Nonnegativity of the target matters for the entropy-infimum statement. If *only* unit mass is assumed and \(q_j<0\), there must be at least two classes. Take \(z_j=-T\) and all other logits zero. The §1.4 identity gives
\[
 C_q(z)=\log(|I|-1+e^{-T})+Tq_j\longrightarrow-\infty .
\]
Thus even for signed unit-mass labels the existence criterion is still “all coordinates positive,” but a signed label such as \((2,-1,0)\) does **not** have entropy as its infimum.

### Lean 4.33.1 / Mathlib

The following is a standalone development with local definitions, not an assumption that the roadmap targets already exist in a Tau Ceti import. It uses the scalar Mathlib results `InformationTheory.klFun_nonneg` and `InformationTheory.klFun_eq_zero_iff`. `isGLB_values` states the infimum result directly in order form: its proof turns the exact smoothing identity into a logit witness below any proposed bound greater than entropy. The concrete sequence limit then follows by the estimate above without a filter-limit API. I have no compilation log and do not claim a checked build.

```lean
import Mathlib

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
```