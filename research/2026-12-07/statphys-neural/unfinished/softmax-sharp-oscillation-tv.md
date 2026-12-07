Let \(S(x)_i=e^{x_i}/\sum_j e^{x_j}\) on a finite nonempty index set. With the convention \(\operatorname{TV}(q,p)=\tfrac12\sum_i|q_i-p_i|\), the sharp bound is
\[
\boxed{\quad
\operatorname{TV}(S(x),S(y))
\ \le\
\tanh\!\left(\frac{\max_i(x_i-y_i)-\min_i(x_i-y_i)}4\right).
\quad}
\]
It is attained on two indices for **every** prescribed oscillation, not just asymptotically at zero.

**Relation to the source.** In `dynamics-pool/pr54047.diff`, `Finset.log_sum_exp_sub_log_sum_exp_mem_Icc` brackets the change in log-sum-exp. `TauCeti.abs_sum_exp_div_sub_sum_exp_div_le` bounds the change of each event probability by one quarter of the log-weight interval width, using `TauCeti.lipschitzWith_sigmoid`. The proof below does not use that Lipschitz estimate. It keeps the normalization denominators and identifies the exact nonnegative square that determines equality. In particular, the new bound is strictly smaller than the source's linear bound at every positive width, since \(\tanh t<t\) for \(t>0\).

### Reweighting proof

Let \(w_i\ge 0\), \(W=\sum_i w_i>0\), and \(0<l\le r_i\le u\). Define
\[
p_i=\frac{w_i}{W},\qquad q_i=\frac{w_i r_i}{\sum_j w_jr_j},\qquad
a=\sqrt l,\quad b=\sqrt u .
\]
The second denominator is at least \(lW>0\). Take \(A=\{i:q_i\ge p_i\}\). Since \(\sum_i(q_i-p_i)=0\), the positive and negative parts of this signed difference have the same mass. Thus
\[
\operatorname{TV}(q,p)=q(A)-p(A).
\]
This is also the maximum of \(|q(E)-p(E)|\) over events \(E\): neither sign of an event difference can exceed the corresponding part's total mass.

Write \(h,k\) for the original **unnormalized** masses of \(A,A^c\), and \(H,K\) for their reweighted masses. Then \(H\le b^2h\) and \(a^2 k\le K\). In particular \(H a^2 k\le b^2 h K\). Cross-multiplying gives
\[
\frac{H}{H+K}\le\frac{b^2h}{b^2h+a^2k}.
\]
Both denominators are positive even if one side of the partition has zero mass. Subtract \(h/(h+k)\). The slack between the desired bound and the resulting upper bound is exactly
\[
\frac{b-a}{b+a}
-\left(\frac{b^2h}{b^2h+a^2k}-\frac{h}{h+k}\right)
=
\frac{(b-a)(bh-ak)^2}{(b+a)(b^2h+a^2k)(h+k)}\ \ge 0.
\]
Consequently
\[
\boxed{\operatorname{TV}(q,p)\le
       \frac{\sqrt u-\sqrt l}{\sqrt u+\sqrt l}.}
\]

For \(a<b\), equality in the square requires \(bh=ak\), hence \(h,k>0\). Equality in the cross-multiplication then requires \(H=b^2h\) and \(K=a^2k\). These conditions are also sufficient: on the positive-weight support, use factor \(u\) on a group of base probability \(a/(a+b)\), and factor \(l\) on the rest. In particular the following binary data attain the bound:
\[
 (w_1,w_2)=(b,a),\qquad (r_1,r_2)=(a^2,b^2).
\]
The tilted weights are \(ab(a,b)\), so the two normalized probabilities are interchanged. If \(a=b\), the tilt is constant and every admissible base law has TV zero.

**Equal base probabilities are not the optimizer.** Independently, for \(p=(1/2,1/2)\) and endpoint factors \(l,u\), direct normalization gives TV \(=(u-l)/(2(u+l))\). Its deficit from the optimum is
\[
\frac{b-a}{b+a}-\frac{b^2-a^2}{2(b^2+a^2)}
=\frac{(b-a)^3}{2(b+a)(b^2+a^2)} .
\]
For instance, factors \(1,4\) give \(3/10\), not \(1/3\).

### Logits, shifts, and scope

Set \(w_i=e^{y_i}\), \(r_i=e^{x_i-y_i}\). For \(L=\min_i(x_i-y_i)\) and \(U=\max_i(x_i-y_i)\), take \(a=e^{L/2}\), \(b=e^{U/2}\). Dividing both by \(e^{(U+L)/4}\) yields
\[
\frac{b-a}{b+a}=\frac{e^t-e^{-t}}{e^t+e^{-t}}=\tanh t,
\qquad t=(U-L)/4 .
\]
Conversely any strictly positive finite weights and factors come from logits \(y_i=\log w_i,\ x_i=\log(w_i r_i)\). For nonnegative base weights, both laws vanish off the positive support, so the same equivalence holds **on that support**; no finite real logit is claimed to encode a zero weight. The all-zero base is excluded. A strictly positive lower factor matters for the attainment statement: if \(l=0<u\) and the tilted sum is positive, the universal bound \(1\) is a supremum, not an attained TV (the two laws still overlap on every atom of positive tilted mass). For example a tilt supported on a single atom of base mass \(\varepsilon\) gives TV \(1-\varepsilon\).

Adding separate constants to \(x\) and \(y\) cancels in each normalization and adds only a constant to \(x-y\); neither side of the bound changes. Zero oscillation means \(x=y+c\) and gives identical probabilities. This includes a singleton index set. For exact softmax sharpness take \(t\ge0\), \(x=(-t,t)\), \(y=(t,-t)\): the difference has oscillation \(4t\), and the swapped probabilities have TV exactly \(\tanh t\).

For a Transformer attention row this controls changes in the **normalized row given its logits**; it does not assert global input-Lipschitz continuity of unbounded-domain dot-product attention. There is also a direct consequence at the source's Gibbs application: in `TauCeti.Potential.dobrushinCoeff_gibbsKernel_le`, the displayed proof bounds every singleton log-weight change in absolute value by \(D_{ij}=\sum_{B\ni i,j}\Phi.\mathrm{osc}(B)\). Under the same hypotheses, the interval \([-D_{ij},D_{ij}]\) therefore gives \(c_{ij}\le\tanh(D_{ij}/2)\) in real units, in place of \(D_{ij}/2\). This is a consequence of the new estimate, not the statement of the cited source theorem.

### Standalone Lean file

The file targets Lean 4.33.1 with Mathlib; it does not import the PR or postulate a TV or softmax estimate. It includes the finite-sum event reduction, the four-mass inequality, the square-root and tanh versions, and binary attainment. No compilation log was supplied or obtained; this is not a claim of a verified build.

```lean
import Mathlib

noncomputable section

open scoped BigOperators

namespace TauCeti.SharpSoftmax

variable {ι : Type*} [Fintype ι]

def law (w : ι → ℝ) (i : ι) : ℝ :=
  w i / (∑ j, w j)

def tv (q p : ι → ℝ) : ℝ :=
  (∑ i, |q i - p i|) / 2

def softmax (x : ι → ℝ) : ι → ℝ :=
  law (fun i => Real.exp (x i))

theorem sum_law (w : ι → ℝ) (h : (∑ i, w i) ≠ 0) :
    (∑ i, law w i) = 1 := by
  simpa only [law, ← Finset.sum_div] using div_self h

theorem law_scale (w : ι → ℝ) {c : ℝ} (hc : c ≠ 0) :
    law (fun i => w i * c) = law w := by
  funext i
  change (w i * c) / (∑ j, w j * c) = w i / (∑ j, w j)
  rw [← Finset.sum_mul]
  by_cases h : (∑ j, w j) = 0
  · simp [h]
  · field_simp [h, hc] <;> ring

theorem tv_self (p : ι → ℝ) : tv p p = 0 := by
  simp [tv]

theorem tv_nonneg (q p : ι → ℝ) : 0 ≤ tv q p := by
  unfold tv
  exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

-- Only equal total mass is needed in the signed-sum argument.
private theorem tv_event (q p : ι → ℝ)
    (hq : (∑ i, q i) = 1) (hp : (∑ i, p i) = 1) :
    ∃ A : Finset ι, tv q p = (∑ i ∈ A, q i) - ∑ i ∈ A, p i := by
  classical
  let A := Finset.univ.filter (fun i => p i ≤ q i)
  have e₁ : (∑ i ∈ A, |q i - p i|) =
      (∑ i ∈ A, q i) - ∑ i ∈ A, p i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have he : p i ≤ q i := (Finset.mem_filter.mp hi).2
    exact abs_of_nonneg (sub_nonneg.mpr he)
  have e₂ : (∑ i ∈ Aᶜ, |q i - p i|) =
      (∑ i ∈ Aᶜ, p i) - ∑ i ∈ Aᶜ, q i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have he : ¬ p i ≤ q i := by simpa [A] using hi
    rw [abs_of_nonpos (sub_nonpos.mpr (lt_of_not_ge he).le)]
    ring
  have e := Finset.sum_add_sum_compl A (fun i => |q i - p i|)
  have eq' := Finset.sum_add_sum_compl A q
  have ep' := Finset.sum_add_sum_compl A p
  rw [e₁, e₂] at e
  rw [hq] at eq'
  rw [hp] at ep'
  refine ⟨A, ?_⟩
  unfold tv
  linarith only [e, eq', ep']

-- h,k are the two original masses; H,K are the tilted masses.
private theorem fourMass {a b h k H K : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (hs : 0 < h + k) (ht : 0 < H + K)
    (hH : H ≤ b^2 * h) (hK : a^2 * k ≤ K) :
    H / (H + K) - h / (h + k) ≤ (b - a) / (b + a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hab₂ : 0 ≤ b^2 - a^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (add_nonneg hb.le ha.le)]
  have hD : 0 < b^2 * h + a^2 * k := by
    nlinarith only [mul_pos (pow_pos ha 2) hs, mul_nonneg hab₂ hh]
  have hfrac : H / (H + K) ≤ b^2 * h / (b^2 * h + a^2 * k) := by
    apply (div_le_div_iff₀ ht hD).2
    nlinarith only [mul_le_mul hH hK (mul_nonneg (sq_nonneg a) hk)
      (mul_nonneg (sq_nonneg b) hh)]
  refine (sub_le_sub_right hfrac (h / (h + k))).trans ?_
  have hf :
      b^2 * h / (b^2 * h + a^2 * k) - h / (h + k) =
      (b^2 * h * (h + k) - h * (b^2 * h + a^2 * k)) /
        ((b^2 * h + a^2 * k) * (h + k)) := by
    field_simp [hD.ne', hs.ne'] <;> ring
  rw [hf]
  apply (div_le_div_iff₀ (mul_pos hD hs) (add_pos hb ha)).2
  nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg (b*h - a*k))]

theorem reweight_roots (w r : ι → ℝ) {a b : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hW : 0 < ∑ i, w i)
    (ha : 0 < a) (hab : a ≤ b)
    (hr : ∀ i, a^2 ≤ r i ∧ r i ≤ b^2) :
    tv (law (fun i => w i * r i)) (law w) ≤ (b - a) / (b + a) := by
  classical
  let v : ι → ℝ := fun i => w i * r i
  have lower (s : Finset ι) :
      a^2 * (∑ i ∈ s, w i) ≤ ∑ i ∈ s, v i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc
      a^2 * w i ≤ r i * w i := mul_le_mul_of_nonneg_right (hr i).1 (hw i)
      _ = v i := mul_comm _ _
  have upper (s : Finset ι) :
      (∑ i ∈ s, v i) ≤ b^2 * (∑ i ∈ s, w i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc
      v i = r i * w i := mul_comm _ _
      _ ≤ b^2 * w i := mul_le_mul_of_nonneg_right (hr i).2 (hw i)
  have hV : 0 < ∑ i, v i :=
    lt_of_lt_of_le (mul_pos (pow_pos ha 2) hW) (lower Finset.univ)
  obtain ⟨A, e⟩ := tv_event (law v) (law w)
    (sum_law v hV.ne') (sum_law w hW.ne')
  have hm := fourMass
    (h := ∑ i ∈ A, w i) (k := ∑ i ∈ Aᶜ, w i)
    (H := ∑ i ∈ A, v i) (K := ∑ i ∈ Aᶜ, v i)
    ha hab (Finset.sum_nonneg fun i _ => hw i)
    (Finset.sum_nonneg fun i _ => hw i)
    (by simpa only [Finset.sum_add_sum_compl] using hW)
    (by simpa only [Finset.sum_add_sum_compl] using hV)
    (upper A) (lower Aᶜ)
  change tv (law v) (law w) ≤ _
  rw [e]
  simpa only [law, ← Finset.sum_div, Finset.sum_add_sum_compl] using hm

theorem reweight (w r : ι → ℝ) {l u : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hW : 0 < ∑ i, w i)
    (hl : 0 < l) (hlu : l ≤ u)
    (hr : ∀ i, l ≤ r i ∧ r i ≤ u) :
    tv (law (fun i => w i * r i)) (law w) ≤
      (Real.sqrt u - Real.sqrt l) / (Real.sqrt u + Real.sqrt l) := by
  apply reweight_roots w r hw hW (Real.sqrt_pos.2 hl) (Real.sqrt_le_sqrt hlu)
  intro i
  simpa only [Real.sq_sqrt hl.le, Real.sq_sqrt (hl.le.trans hlu)] using hr i

private theorem tanhFormula (t : ℝ) :
    Real.tanh t = (Real.exp t - Real.exp (-t)) /
      (Real.exp t + Real.exp (-t)) := by
  have ht : Real.tanh t = Real.sinh t / Real.cosh t := by exact?
  have hs : Real.sinh t = (Real.exp t - Real.exp (-t)) / 2 := by exact?
  have hc : Real.cosh t = (Real.exp t + Real.exp (-t)) / 2 := by exact?
  rw [ht, hs, hc]
  field_simp [(add_pos (Real.exp_pos t) (Real.exp_pos (-t))).ne'] <;> ring

private theorem ratio_tanh (L U : ℝ) :
    (Real.exp (U/2) - Real.exp (L/2)) /
      (Real.exp (U/2) + Real.exp (L/2)) = Real.tanh ((U-L)/4) := by
  let t := (U-L)/4
  let c := (U+L)/4
  have eU : Real.exp (U/2) = Real.exp t * Real.exp c := by
    rw [← Real.exp_add]
    exact congrArg Real.exp (by dsimp only [t, c]; ring)
  have eL : Real.exp (L/2) = Real.exp (-t) * Real.exp c := by
    rw [← Real.exp_add]
    exact congrArg Real.exp (by dsimp only [t, c]; ring)
  change _ = Real.tanh t
  rw [tanhFormula, eU, eL, ← sub_mul, ← add_mul]
  field_simp [(Real.exp_pos c).ne',
    (add_pos (Real.exp_pos t) (Real.exp_pos (-t))).ne'] <;> ring

theorem softmax_add_const (x : ι → ℝ) (c : ℝ) :
    softmax (fun i => x i + c) = softmax x := by
  simp only [softmax, Real.exp_add]
  exact law_scale _ (Real.exp_pos c).ne'

theorem softmax_of_offset (x y : ι → ℝ) (c : ℝ)
    (h : ∀ i, x i - y i = c) : softmax x = softmax y := by
  have e : x = fun i => y i + c := by
    funext i
    linarith [h i]
  rw [e, softmax_add_const]

section Nonempty

variable [Nonempty ι]

theorem softmax_interval (x y : ι → ℝ) {L U : ℝ}
    (h : ∀ i, L ≤ x i - y i ∧ x i - y i ≤ U) :
    tv (softmax x) (softmax y) ≤ Real.tanh ((U-L)/4) := by
  classical
  have hLU : L ≤ U :=
    (h (Classical.arbitrary ι)).1.trans (h (Classical.arbitrary ι)).2
  have sqhalf (s : ℝ) : (Real.exp (s/2))^2 = Real.exp s := by
    rw [pow_two, ← Real.exp_add, show s/2 + s/2 = s by ring]
  have e : (fun i => Real.exp (y i) * Real.exp (x i - y i)) =
      fun i => Real.exp (x i) := by
    funext i
    rw [← Real.exp_add, show y i + (x i - y i) = x i by ring]
  have hb := reweight_roots (fun i => Real.exp (y i))
    (fun i => Real.exp (x i - y i))
    (a := Real.exp (L/2)) (b := Real.exp (U/2))
    (fun i => (Real.exp_pos (y i)).le)
    (Finset.sum_pos (fun i _ => Real.exp_pos (y i)) Finset.univ_nonempty)
    (Real.exp_pos _) (Real.exp_le_exp.2 (by linarith))
    (fun i => by
      simp only [sqhalf]
      exact ⟨Real.exp_le_exp.2 (h i).1, Real.exp_le_exp.2 (h i).2⟩)
  rw [e, ratio_tanh] at hb
  exact hb

def osc (d : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty d -
    Finset.univ.inf' Finset.univ_nonempty d

theorem softmax_osc (x y : ι → ℝ) :
    tv (softmax x) (softmax y) ≤ Real.tanh (osc (fun i => x i - y i) / 4) := by
  unfold osc
  apply softmax_interval
  intro i
  constructor
  · apply Finset.inf'_le <;> exact Finset.mem_univ i
  · apply Finset.le_sup' <;> exact Finset.mem_univ i

theorem softmax_zero_osc (x y : ι → ℝ)
    (h : osc (fun i => x i - y i) = 0) :
    tv (softmax x) (softmax y) = 0 := by
  apply le_antisymm _ (tv_nonneg _ _)
  simpa [h] using softmax_osc x y

theorem softmax_singleton [Subsingleton ι] (x y : ι → ℝ) :
    tv (softmax x) (softmax y) = 0 := by
  let j := Classical.arbitrary ι
  have h (i : ι) : x i - y i = x j - y j :=
    congrArg (fun k => x k - y k) (Subsingleton.elim i j)
  rw [softmax_of_offset x y (x j - y j) h, tv_self]

end Nonempty

-- Binary attainment, with the original and the tilted distributions
-- both evaluated using the same tv and law as in the inequality.
def pair (s t : ℝ) (i : Fin 2) : ℝ := if i = 0 then s else t

private theorem tv_swap {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    tv (law (pair a b)) (law (pair b a)) = (b-a)/(b+a) := by
  have hs : 0 < b+a := add_pos (lt_of_lt_of_le ha hab) ha
  have he : a/(b+a) ≤ b/(b+a) :=
    (div_le_div_iff₀ hs hs).2 (mul_le_mul_of_nonneg_right hab hs.le)
  calc
    tv (law (pair a b)) (law (pair b a)) =
        (|a/(a+b) - b/(b+a)| + |b/(a+b) - a/(b+a)|)/2 := by
          simp [tv, law, Fin.sum_univ_two, pair]
    _ = _ := by
      rw [add_comm a b, abs_of_nonpos (sub_nonpos.mpr he),
        abs_of_nonneg (sub_nonneg.mpr he)]
      ring

theorem binary_reweight_exact {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    tv (law (fun i => pair b a i * pair (a^2) (b^2) i))
      (law (pair b a)) = (b-a)/(b+a) := by
  have e : (fun i => pair b a i * pair (a^2) (b^2) i) =
      (fun i => pair a b i * (a*b)) := by
    funext i
    by_cases hi : i = 0 <;> simp [pair, hi] <;> ring
  rw [e, law_scale _ (mul_ne_zero ha.ne' (lt_of_lt_of_le ha hab).ne')]
  exact tv_swap ha hab

theorem binary_logits_exact (t : ℝ) (ht : 0 ≤ t) :
    tv (softmax (pair (-t) t)) (softmax (pair t (-t))) = Real.tanh t := by
  have e (s v : ℝ) :
      softmax (pair s v) = law (pair (Real.exp s) (Real.exp v)) := by
    apply congrArg (fun w : Fin 2 → ℝ => law w)
    funext i
    by_cases hi : i = 0 <;> simp [pair, hi]
  rw [e (-t) t, e t (-t)]
  calc
    _ = (Real.exp t - Real.exp (-t)) / (Real.exp t + Real.exp (-t)) :=
      tv_swap (Real.exp_pos _) (Real.exp_le_exp.2 (by linarith : -t ≤ t))
    _ = _ := (tanhFormula t).symm

example :
    tv (law (fun i => pair 1 1 i * pair 1 4 i)) (law (pair 1 1)) = 3/10 ∧
      (3/10 : ℝ) < 1/3 := by
  norm_num [tv, law, Fin.sum_univ_two, pair]

end TauCeti.SharpSoftmax
```