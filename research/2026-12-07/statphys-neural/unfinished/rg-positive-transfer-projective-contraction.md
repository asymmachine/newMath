For the **column** action of \(M=\begin{pmatrix}a&b\\c&d\end{pmatrix}\), the optimal constant is
\[
\boxed{\displaystyle \kappa(M)=
\frac{|\sqrt{ad}-\sqrt{bc}|}{\sqrt{ad}+\sqrt{bc}}.}
\]
If \(ad\ne bc\), the unique input ratio of maximal *infinitesimal* stretch is \(r_*=\sqrt{bd/(ac)}\). Sharpness does not require, or imply, equality for two distinct input ratios.

### Proof and sharpness

For positive columns \(u,v\), the Hilbert distance is
\[
d_H(u,v)=\log\max_i(u_i/v_i)-\log\min_i(u_i/v_i)
=\left|\log(u_1/u_2)-\log(v_1/v_2)\right|.
\]
Thus the whole projective space in this problem has one real coordinate \(x=\log r\). The map in that coordinate and its derivative are
\[
H(x)=\log(ae^x+b)-\log(ce^x+d),\qquad
H'(x)=\frac{(ad-bc)r}{D(r)},\qquad D(r)=(ar+b)(cr+d),\quad r=e^x.
\]
All the log arguments and \(D(r)\) are strictly positive.

Put \(p=\sqrt{ad}\), \(q=\sqrt{bc}\); both are strictly positive. The useful square identity, requiring no division, is
\[
ab\big[D(r)-r(p+q)^2\big]=(arq-bp)^2.
\]
Indeed, expand both sides and substitute \(p^2=ad,\ q^2=bc\). Since \(ab>0\), this proves \(r(p+q)^2\le D(r)\), with equality precisely at \(r=bp/(aq)=r_*\). Factoring the determinant now gives
\[
|H'(\log r)|=\frac{|p-q|}{p+q}\,\frac{r(p+q)^2}{D(r)}.
\]
The mean value theorem gives the global upper bound \(\kappa(M)\). Conversely, any global Lipschitz bound bounds the absolute derivative at \(\log r_*\), by taking the limit of difference quotients there. That derivative has absolute value \(\kappa(M)\). If \(ad\ne bc\), the square identity makes the derivative bound strict everywhere else, so its integral over any nontrivial finite interval gives a strict secant bound. If \(ad=bc\), \(F(r)=a/c=b/d\) for every \(r>0\); the optimal constant is zero and every input attains the derivative bound. In all cases \(\kappa(M)<1\) since \(|p-q|<p+q\).

This is the two-dimensional positive-matrix projective contraction formula, not a new contraction principle. Its diameter form is \(\kappa(M)=\tanh(\Delta/4)\): the endpoint limits of \(F\) are \(b/d\) and \(a/c\), and \(F\) is monotone or constant, so its projective image diameter is \(\Delta=|\log(ad/bc)|\).

### Blocks, RG, and the attention interpretation

Eliminating an intermediate binary spin gives the entry \(\sum_j M_{ij}N_{jk}=(MN)_{ik}\). The product is positive, and acting on the column \((r,1)^\mathsf T\) shows \(F_{MN}=F_M\circ F_N\): the scalar removed when normalizing \(N(r,1)^\mathsf T\) cancels. Consequently
\[
d_H(M_k\cdots M_1u,M_k\cdots M_1v)
\le \kappa(M_k\cdots M_1)d_H(u,v)
\le \left(\prod_{j=1}^k\kappa(M_j)\right)d_H(u,v).
\]
The **sharp block bound** is obtained by putting the four entries of the product into the boxed formula, not necessarily by multiplying constants. In fact, for two nonsingular blocks, equality \(\kappa(MN)=\kappa(M)\kappa(N)\) holds **iff** \(F_N(r_{*,N})=r_{*,M}\). For necessity, evaluate the chain rule at the maximizing input of the positive nonsingular product. Both absolute derivative factors must attain their positive maxima, and each maximizer is unique. For sufficiency, evaluate at \(r_{*,N}\). A rank-one factor instead makes the whole composition constant.

For the bond from the supplied RG notes, \(B_t(x,y)=1+txy\) on signs, \(|t|<1\). Its diagonal entries are \(1+t\), its off-diagonals \(1-t\), so \(\kappa(B_t)=|t|\), and ratio \(1\) is maximizing and fixed. Direct summation gives
\[
\sum_{u=\pm1}(1+sxu)(1+tuy)=2(1+stxy).
\]
Thus the blocked coefficient is **exactly** \(|st|\), with the factor \(2\) irrelevant to rays. In the exponential convention \(T_K(x,y)=e^{Kxy}\), equal-neighbor and opposite-neighbor entries of \(T_K^2\) are respectively \(2\cosh(2K)\) and \(2\). Hence \(T_K^2=2\sqrt{\cosh(2K)}\,T_{K'}\) with \(K'=\tfrac12\log\cosh(2K)\), matching the supplied Konstanz notes, §1.8.4, p. 39. The mixing statement here is *loss of dependence on a boundary message*. A uniform bound \(\kappa(M_j)\le\rho<1\) gives exponential loss; positivity alone for an inhomogeneous sequence does not. For example \(t_j=e^{-2^{-j}}\), \(j\ge1\), gives products projectively equal to \(B_{\exp(-(1-2^{-k}))}\), which tend to a nonconstant block.

For binary attention there is also a direct reading of the derivative: it is the difference of the two first-column softmax probabilities
\[
\frac{ae^x}{ae^x+b}-\frac{ce^x}{ce^x+d}.
\]
Here \(x\) is a shared relative column-logit shift, the entries of \(M\) are fixed positive weights, and the output is the log ratio of the row partition sums. The calculation gives the exact sensitivity for **that** input and output. It does not bound full dot-product attention with moving queries, keys, and values, and does not conflict with the unbounded-domain observation in the supplied Kim–Papamakarios–Mnih abstract.

The distinction from the supplied Lean sources matters: `BinaryGibbs.signed_step` and `BinaryGibbs.signed_iterate` concern signed **row** propagation for `BinaryGibbs.kernel`; `TauCeti.Probability.tvBetweenStarts_twoStateChain` and `TauCeti.Probability.tvToStationary_twoStateChain` in `pr48942.diff` concern total variation. None is used as a projective Lipschitz theorem.

### Lean 4 / Mathlib

Below is a standalone file targeting the requested Lean 4.33.1 environment. `slack_id` is the algebraic core; `abs_slope_le` and `abs_slope_critical` derive the bound and its attainment. `sharp_ratio` states optimality as an iff for **every real candidate bound**, without needing a convention for an infimum. The calculus wrapper uses monotonicity of \(Lx\pm H(x)\) to pass between derivative and secant inequalities. I have no compilation log for this environment and do not claim a checked build.

```lean
import Mathlib

noncomputable section

namespace TauCeti.ProjectiveTwo

private theorem factor_abs {e r D p q : ℝ}
    (he : e = p^2 - q^2) (hr : 0 < r) (hD : 0 < D)
    (hs : 0 < p + q) :
    |e * r / D| = (|p - q| / (p + q)) * (r * (p + q)^2 / D) := by
  have h : e = (p - q) * (p + q) := by rw [he]; ring
  rw [h, abs_div, abs_mul, abs_mul, abs_of_pos hs, abs_of_pos hr,
    abs_of_pos hD]
  field_simp [hs.ne', hD.ne'] <;> ring

structure Block where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  hd : 0 < d

namespace Block

variable (M : Block)

def p := Real.sqrt (M.a * M.d)
def q := Real.sqrt (M.b * M.c)
def tau := |M.p - M.q| / (M.p + M.q)
def critical := M.b * M.p / (M.a * M.q)
def frac (r : ℝ) := (M.a*r + M.b) / (M.c*r + M.d)
def denom (r : ℝ) := (M.a*r + M.b) * (M.c*r + M.d)
def slope (r : ℝ) := (M.a*M.d - M.b*M.c) * r / M.denom r
def chart (x : ℝ) :=
  Real.log (M.a * Real.exp x + M.b) - Real.log (M.c * Real.exp x + M.d)

theorem p_pos : 0 < M.p := Real.sqrt_pos.2 (mul_pos M.ha M.hd)
theorem q_pos : 0 < M.q := Real.sqrt_pos.2 (mul_pos M.hb M.hc)
theorem p_sq : M.p^2 = M.a*M.d := Real.sq_sqrt (mul_pos M.ha M.hd).le
theorem q_sq : M.q^2 = M.b*M.c := Real.sq_sqrt (mul_pos M.hb M.hc).le

theorem top_pos {r : ℝ} (hr : 0 < r) : 0 < M.a*r + M.b :=
  add_pos (mul_pos M.ha hr) M.hb

theorem bot_pos {r : ℝ} (hr : 0 < r) : 0 < M.c*r + M.d :=
  add_pos (mul_pos M.hc hr) M.hd

theorem frac_pos {r : ℝ} (hr : 0 < r) : 0 < M.frac r :=
  div_pos (M.top_pos hr) (M.bot_pos hr)

theorem denom_pos {r : ℝ} (hr : 0 < r) : 0 < M.denom r :=
  mul_pos (M.top_pos hr) (M.bot_pos hr)

theorem critical_pos : 0 < M.critical :=
  div_pos (mul_pos M.hb M.p_pos) (mul_pos M.ha M.q_pos)

theorem tau_nonneg : 0 ≤ M.tau :=
  div_nonneg (abs_nonneg _) (add_pos M.p_pos M.q_pos).le

theorem tau_lt_one : M.tau < 1 := by
  apply (div_lt_iff₀ (add_pos M.p_pos M.q_pos)).2
  rw [one_mul, abs_lt]
  constructor <;> linarith [M.p_pos, M.q_pos]

theorem tau_zero_iff : M.tau = 0 ↔ M.a*M.d = M.b*M.c := by
  constructor
  · intro h
    have hz := div_mul_cancel₀ (|M.p - M.q|) (add_pos M.p_pos M.q_pos).ne'
    change M.tau * (M.p + M.q) = |M.p - M.q| at hz
    rw [h, zero_mul] at hz
    have he : M.p = M.q := sub_eq_zero.mp (abs_eq_zero.mp hz.symm)
    calc
      M.a*M.d = M.p^2 := M.p_sq.symm
      _ = M.q^2 := by rw [he]
      _ = M.b*M.c := M.q_sq
  · intro h
    simp [tau, p, q, h]

theorem frac_of_rank_one (h : M.a*M.d = M.b*M.c) {r : ℝ} (hr : 0 < r) :
    M.frac r = M.a / M.c := by
  unfold frac
  field_simp [(M.bot_pos hr).ne', M.hc.ne'] <;> nlinarith only [h]

theorem slack_id (r : ℝ) :
    M.a*M.b * (M.denom r - r*(M.p + M.q)^2) =
      (M.a*r*M.q - M.b*M.p)^2 := by
  unfold denom
  linear_combination
    -(M.b^2 + M.a*M.b*r) * M.p_sq - (M.a*M.b*r + (M.a*r)^2) * M.q_sq

theorem abs_slope_factor {r : ℝ} (hr : 0 < r) :
    |M.slope r| = M.tau * (r*(M.p + M.q)^2 / M.denom r) := by
  have he : M.a*M.d - M.b*M.c = M.p^2 - M.q^2 := by rw [M.p_sq, M.q_sq]
  exact factor_abs he hr (M.denom_pos hr) (add_pos M.p_pos M.q_pos)

theorem abs_slope_le {r : ℝ} (hr : 0 < r) : |M.slope r| ≤ M.tau := by
  have hg : 0 ≤ M.a*M.b * (M.denom r - r*(M.p + M.q)^2) := by
    rw [M.slack_id]
    exact sq_nonneg _
  have hgap : r*(M.p + M.q)^2 ≤ M.denom r := by
    by_contra! hlt
    exact (not_lt_of_ge hg)
      (mul_neg_of_pos_of_neg (mul_pos M.ha M.hb) (sub_neg.mpr hlt))
  have hw : r*(M.p + M.q)^2 / M.denom r ≤ 1 := by
    apply (div_le_iff₀ (M.denom_pos hr)).2
    simpa only [one_mul] using hgap
  rw [M.abs_slope_factor hr]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hw M.tau_nonneg

theorem abs_slope_critical : |M.slope M.critical| = M.tau := by
  have hz : M.a*M.critical*M.q - M.b*M.p = 0 := by
    unfold critical
    field_simp [M.ha.ne', M.q_pos.ne', (mul_pos M.ha M.q_pos).ne'] <;> ring
  have hprod :
      M.a*M.b * (M.denom M.critical - M.critical*(M.p + M.q)^2) = 0 := by
    rw [M.slack_id, hz] <;> norm_num
  have h0 := (mul_eq_zero.mp hprod).resolve_left (mul_pos M.ha M.hb).ne'
  have he : M.critical*(M.p + M.q)^2 = M.denom M.critical :=
    (sub_eq_zero.mp h0).symm
  rw [M.abs_slope_factor M.critical_pos, he,
    div_self (M.denom_pos M.critical_pos).ne', mul_one]

theorem chart_eq (x : ℝ) : M.chart x = Real.log (M.frac (Real.exp x)) :=
  (Real.log_div (M.top_pos (Real.exp_pos x)).ne'
    (M.bot_pos (Real.exp_pos x)).ne').symm

theorem chart_hasDerivAt (x : ℝ) :
    HasDerivAt M.chart (M.slope (Real.exp x)) x := by
  have hu : HasDerivAt (fun y : ℝ => M.a * Real.exp y + M.b)
      (M.a * Real.exp x) x :=
    ((Real.hasDerivAt_exp x).const_mul M.a).add_const M.b
  have hv : HasDerivAt (fun y : ℝ => M.c * Real.exp y + M.d)
      (M.c * Real.exp x) x :=
    ((Real.hasDerivAt_exp x).const_mul M.c).add_const M.d
  have hu0 := M.top_pos (Real.exp_pos x)
  have hv0 := M.bot_pos (Real.exp_pos x)
  convert (hu.log hu0.ne').sub (hv.log hv0.ne') using 1 <;>
    dsimp [chart, slope, denom] <;>
    field_simp [hu0.ne', hv0.ne'] <;> ring

theorem abs_deriv_le (x : ℝ) : |deriv M.chart x| ≤ M.tau := by
  rw [(M.chart_hasDerivAt x).deriv]
  exact M.abs_slope_le (Real.exp_pos x)

theorem abs_deriv_critical :
    |deriv M.chart (Real.log M.critical)| = M.tau := by
  rw [(M.chart_hasDerivAt _).deriv, Real.exp_log M.critical_pos,
    M.abs_slope_critical]

end Block

-- Generic real-line wrapper. No positivity assumption on the candidate L.
private theorem secants_iff_mono (f : ℝ → ℝ) (L : ℝ) :
    (∀ x y : ℝ, |f y - f x| ≤ L * |y - x|) ↔
      Monotone (fun x => L*x - f x) ∧ Monotone (fun x => L*x + f x) := by
  constructor
  · intro h
    constructor
    · intro x y hxy
      have hb := (abs_le.mp (h x y)).2
      rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hb
      change L*x - f x ≤ L*y - f y
      nlinarith only [hb]
    · intro x y hxy
      have hb := (abs_le.mp (h x y)).1
      rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hb
      change L*x + f x ≤ L*y + f y
      nlinarith only [hb]
  · rintro ⟨hm, hp⟩ x y
    have hb (u v : ℝ) (huv : u ≤ v) : |f v - f u| ≤ L * |v - u| := by
      have h1 : L*u - f u ≤ L*v - f v := hm huv
      have h2 : L*u + f u ≤ L*v + f v := hp huv
      rw [abs_of_nonneg (sub_nonneg.mpr huv), abs_le]
      constructor <;> nlinarith only [h1, h2]
    rcases le_total x y with hxy | hyx
    · exact hb x y hxy
    · rw [abs_sub_comm (f y) (f x), abs_sub_comm y x]
      exact hb y x hyx

private theorem mono_iff_sign {g v : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (v x) x) :
    Monotone g ↔ ∀ x, 0 ≤ v x := by
  constructor
  · intro hm x
    have h : 0 ≤ deriv g x := by exact?
    simpa only [(hg x).deriv] using h
  · intro h
    apply monotone_of_deriv_nonneg (fun x => (hg x).differentiableAt)
    intro x
    rw [(hg x).deriv]
    exact h x

private theorem secants_iff_slopes {f v : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (v x) x) (L : ℝ) :
    (∀ x y : ℝ, |f y - f x| ≤ L * |y - x|) ↔ ∀ x, |v x| ≤ L := by
  have hl (x : ℝ) : HasDerivAt (fun t : ℝ => L*t) L x := by
    simpa using (hasDerivAt_id x).const_mul L
  have hm (x : ℝ) : HasDerivAt (fun t => L*t - f t) (L - v x) x :=
    (hl x).sub (hf x)
  have hp (x : ℝ) : HasDerivAt (fun t => L*t + f t) (L + v x) x :=
    (hl x).add (hf x)
  rw [secants_iff_mono, mono_iff_sign hm, mono_iff_sign hp]
  constructor
  · rintro ⟨h1, h2⟩ x
    exact abs_le.mpr ⟨by linarith [h2 x], by linarith [h1 x]⟩
  · intro h
    constructor
    · intro x
      linarith [(abs_le.mp (h x)).2]
    · intro x
      linarith [(abs_le.mp (h x)).1]

namespace Block

variable (M : Block)

theorem sharp_chart (L : ℝ) :
    (∀ x y : ℝ, |M.chart y - M.chart x| ≤ L * |y - x|) ↔ M.tau ≤ L := by
  rw [secants_iff_slopes (v := fun x => M.slope (Real.exp x))
    M.chart_hasDerivAt L]
  constructor
  · intro h
    have ht := h (Real.log M.critical)
    rw [Real.exp_log M.critical_pos, M.abs_slope_critical] at ht
    exact ht
  · intro h x
    exact (M.abs_slope_le (Real.exp_pos x)).trans h

theorem sharp_ratio (L : ℝ) :
    (∀ r : ℝ, 0 < r → ∀ s : ℝ, 0 < s →
      |Real.log (M.frac s) - Real.log (M.frac r)| ≤
        L * |Real.log s - Real.log r|) ↔ M.tau ≤ L := by
  constructor
  · intro h
    apply (M.sharp_chart L).mp
    intro x y
    simpa only [M.chart_eq, Real.log_exp] using
      h (Real.exp x) (Real.exp_pos x) (Real.exp y) (Real.exp_pos y)
  · intro h r hr s hs
    have ht := (M.sharp_chart L).mpr h (Real.log r) (Real.log s)
    simpa only [M.chart_eq, Real.exp_log hr, Real.exp_log hs] using ht

end Block
end TauCeti.ProjectiveTwo
```