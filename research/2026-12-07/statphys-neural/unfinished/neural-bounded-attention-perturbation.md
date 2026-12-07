Let \(a,b,c\) be upper bounds on the operator norms of the query, key and value projections, respectively. In the max-row Euclidean norm, a bounded-domain Lipschitz constant for scaled dot-product self-attention is
\[
\boxed{\displaystyle L_R=c\left(1+\frac{2abR^2}{\sqrt d}\right).}
\]
The value change contributes \(c\); the query and key changes each contribute \(abcR^2/\sqrt d\). There is **no factor equal to the number of tokens** in this bound. Below I give a finite-class refinement, an exact two-token test in which the Lipschitz ratio exceeds \(c\), and a standalone Lean implementation of the bound in the box.

### Hypotheses and row estimate

All spaces are real Euclidean spaces. Write \(\|X\|_{\rm row}=\max_i\|x_i\|_2\). There are \(N\ge1\) input tokens, the query/key dimension is \(d\ge1\), and
\[
q_i=W_Q x_i,\qquad k_j=W_K x_j,\qquad v_j=W_V x_j,
\qquad
\|W_Q\|_{2\to2}\le a,\quad \|W_K\|_{2\to2}\le b,\quad \|W_V\|_{2\to2}\le c .
\]
The maps are fixed and linear, with no biases. Both inputs satisfy \(\|X\|_{\rm row},\|X'\|_{\rm row}\le R\), \(R\ge0\). Attention here is one head, softmax over all keys, without dropout or an output projection.

First consider one query and \(M\ge1\) keys, without assuming the arrays come from projections. Put \(\lambda=1/\sqrt d\), \(s_j=\lambda\langle q,k_j\rangle\), \(p=\operatorname{softmax}(s)\), \(o=\sum_jp_jv_j\), and use primes for the second input. Then
\[
\begin{split}
\|o-o'\|_2 \le {}& \max_j\|v_j-v'_j\|_2\\
 &+\max_j\|v'_j\|_2\,\lambda
 \left(\|q-q'\|_2\max_j\|k_j\|_2+
             \|q'\|_2\max_j\|k_j-k'_j\|_2\right). \tag{1}
\end{split}
\]
The old keys and the **new** query in (1) are intentional: the exact score difference is
\[
s_j-s'_j=\lambda\big(\langle q-q',k_j\rangle+
                                      \langle q',k_j-k'_j\rangle\big).
\]
Thus no second-order error term needs to be discarded.

Here is the probability estimate used in (1). If \(\ell\le s_j-s'_j\le u\) for every \(j\), then
\[
\sup_{A\subseteq\{1,\ldots,M\}} |p(A)-p'(A)|\le (u-\ell)/4,
\qquad \sum_j|p_j-p'_j|\le (u-\ell)/2. \tag{2}
\]
The first inequality is exactly `TauCeti.abs_sum_exp_div_sub_sum_exp_div_le` in `pr54047.diff`. For a proper, nonempty event, its log-odds is the log-sum-exp on the event minus that on its complement. By `Finset.log_sum_exp_sub_log_sum_exp_mem_Icc` each of those log-sum-exps changes by a number in \([\ell,u]\). Apply `TauCeti.lipschitzWith_sigmoid` with constant \(1/4\); the empty and full events have zero change. For the second inequality, take \(A=\{j:p_j-p'_j\ge0\}\) and use \(\sum_j(p_j-p'_j)=0\). In particular \(\|p-p'\|_1\le\|s-s'\|_\infty\), not \(M\|s-s'\|_\infty/2\) as one would get by summing singleton bounds.

Now split the output difference **before** estimating:
\[
o-o'=\sum_j p_j(v_j-v'_j)+\sum_j(p_j-p'_j)v'_j.
\]
The first sum costs at most \(\max_j\|v_j-v'_j\|_2\); the second costs at most \(\|p-p'\|_1\max_j\|v'_j\|_2\). Applying (2) and Cauchy–Schwarz to the score difference proves (1). For projected inputs, set \(\epsilon=\|X-X'\|_{\rm row}\). Substitute \(c\epsilon,cR,a\epsilon,bR,aR,b\epsilon\), respectively, for the six norm bounds on the right of (1), and take the maximum over queries. This proves the boxed constant. The same substitution works for linear maps of **entire arrays** if their specified operator norms are instead the induced max-row to max-row norms.

### Covariance and the finite-class constant

The forward formula named `hasFDerivAt_attention` in §2.1 of the supplied attention notes gives, in one row and with expectation under its current \(p\),
\[
\dot o=\mathbb E\dot v+
   \operatorname{Cov}_p(\lambda\langle\dot q,k\rangle,v)
  +\operatorname{Cov}_p(\lambda\langle q,\dot k\rangle,v).
\]
Here \(\operatorname{Cov}_p(z,v)=\mathbb E[(z-\mathbb Ez)(v-\mathbb Ev)]\). This follows directly from \(\dot p_j=p_j(\dot s_j-\mathbb E\dot s)\). In §2.2, `selfAttention_eq_and_fderiv` identifies the query term, in the notes' row-vector convention, as \(h_i^\top A\,\mathrm{Cov}_i B\), where \(A=\lambda W_QW_K^\top\) in that convention. In particular \(\|\mathrm{Cov}_i\|_{2\to2}\le R^2\): it is positive semidefinite and its quadratic form on a unit vector \(w\) is \(\operatorname{Var}_p\langle w,x\rangle\le\mathbb E_p\|x\|^2\le R^2\). For the key term, test against a unit output vector and use scalar covariance Cauchy–Schwarz. The two standard deviations are at most \(\lambda aR\,b\|H\|_{\rm row}\) and \(cR\), respectively. Thus the derivative gives the same two separate score costs as (1), without bounding \(\|x_j-\bar x\|\) by \(2R\). The row ball is convex, so these derivative estimates apply along the whole input segment.

There is also an explicit refinement when the number \(M\) of softmax classes and the score bound \(S=abR^2/\sqrt d\) are known. Define
\[
m=\lfloor M/2\rfloor,\quad
t=\min\left\{\tfrac12,\frac{m e^{2S}}{m e^{2S}+M-m}\right\},\quad
\kappa_M(S)=4t(1-t).
\]
One may use \(L_{R,M}=c(1+2\kappa_M(S)S)\), with \(M=N\) for self-attention. To prove this, the **exact Jacobian norm at fixed probabilities** is
\[
\|D\operatorname{softmax}(s)\|_{\infty\to1}
=4\max_A p(A)(1-p(A)).
\]
Indeed \(\dot p\) has zero sum, so \(\|\dot p\|_1=2\max_A\sum_{j\in A}\dot p_j\). The latter event derivative is \(\sum_jp_j(1_A(j)-p(A))\dot s_j\); maximizing over \(|\dot s_j|\le1\) gives \(2p(A)(1-p(A))\) by choosing signs. Replace an event by its complement if necessary to make its cardinality \(k\le m\). On the score cube \([-S,S]^M\), its largest possible mass is \(k e^{2S}/(k e^{2S}+M-k)\), increasing in \(k\). For \(k=m\), the mass varies continuously from \(m/M\) at equal logits to that upper endpoint. This proves the asserted maximum \(4t(1-t)\) on the cube, including \(M=1\). Integrate the Jacobian on the straight segment **in score space** in (1). For even \(M\ge2\), \(\kappa_M=1\); for \(M=1\), \(\kappa_M=0\) and only values matter. Exactness here is for the softmax Jacobian on the cube, not for the composite attention bound.

For a nonempty finite family of heads considered as alternative maps, a uniform constant is \(\max_h c_h(1+2\kappa_{M_h}(S_h)S_h)\) with each head's own \(S_h\). The constants above are for the stated row norm; for example, conversion to a Frobenius-to-Frobenius bound with \(N\) output rows costs at most \(\sqrt N\). At \(d=0\) the ordinary \(1/\sqrt d\) notation is not an attention scaling; **under the notes' totalized division convention** the scores are zero, and the value mean has bound \(c\).

### Exact bounded test and limitation

Take two scalar inputs, \(W_Q=W_K:x\mapsto xe_1\in\mathbb R^d\), \(W_V=1\), so all three norms are one. Set \(R^2/\sqrt d=9\log 2\), \(X=(0,R)\), \(X'=(R/3,R)\). Both have row norm \(R\). Direct exponentiation gives
\[
O(X)=R(1/2,512/513),\qquad O(X')=R(13/15,193/195).
\]
For example the first new row has logits \((\log 2,3\log 2)\), hence weights \((1/5,4/5)\); the second has odds \(64:1\) in favor of the second key. The output row distance is \(11R/30\) (the second row changes by less), so the **exact ratio is \(11/10\)**, below \(1+18\log 2\) but strictly above the value-only constant \(1\).

With the same fixed maps, on \(X(t)=(t,T)\) the first output is
\[
t+(T-t)\operatorname{sigmoid}\big(t(T-t)/\sqrt d\big).
\]
Its derivative at zero is \(1/2+T^2/(4\sqrt d)\). The input speed is one. Thus even with just two tokens there is in general **no uniform Lipschitz constant on unbounded inputs**.

### Standalone Lean file

This targets Lean 4.33.1 with matching Mathlib. It reconstructs the finite Boltzmann estimate locally, so it needs neither the Tau Ceti patch nor attention declarations from the prose notes. The last theorem is pointwise in the output row, with `ε` any simultaneous bound on input row distances; this avoids using the plain function-space sup norm for the *coordinates within* a Euclidean row. The finite-\(M\) refinement and the numerical example above are mathematical proofs, not additional Lean claims. No compilation log was supplied, and I have not verified elaboration.

```lean
import Mathlib

open scoped BigOperators NNReal

noncomputable section

namespace TauCeti.AttentionBounds

variable {J : Type*}

private def mass (f : J → ℝ) (A : Finset J) : ℝ :=
  ∑ j ∈ A, Real.exp (f j)

private theorem mass_pos (f : J → ℝ) {A : Finset J} (hA : A.Nonempty) :
    0 < mass f A :=
  Finset.sum_pos (fun j _ => Real.exp_pos (f j)) hA

def prob [Fintype J] (f : J → ℝ) (j : J) : ℝ :=
  Real.exp (f j) / mass f Finset.univ

theorem prob_nonneg [Fintype J] [Nonempty J] (f : J → ℝ) (j : J) :
    0 ≤ prob f j :=
  div_nonneg (Real.exp_pos _).le (mass_pos f Finset.univ_nonempty).le

theorem prob_sum [Fintype J] [Nonempty J] (f : J → ℝ) :
    (∑ j, prob f j) = 1 := by
  unfold prob
  rw [← Finset.sum_div]
  exact div_self (mass_pos f Finset.univ_nonempty).ne'

private theorem logMass_step {A : Finset J} (hA : A.Nonempty)
    (f g : J → ℝ) (t : ℝ) (h : ∀ j ∈ A, f j ≤ g j + t) :
    Real.log (mass f A) ≤ Real.log (mass g A) + t := by
  have hm : mass f A ≤ mass g A * Real.exp t := by
    unfold mass
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (h j hj)
  calc
    _ ≤ Real.log (mass g A * Real.exp t) :=
      Real.log_le_log (mass_pos f hA) hm
    _ = _ := by
      rw [Real.log_mul (mass_pos g hA).ne' (Real.exp_pos t).ne', Real.log_exp]

private theorem logMass_interval {A : Finset J} (hA : A.Nonempty)
    {f g : J → ℝ} {l u : ℝ} (h : ∀ j, l ≤ f j - g j ∧ f j - g j ≤ u) :
    l ≤ Real.log (mass f A) - Real.log (mass g A) ∧
    Real.log (mass f A) - Real.log (mass g A) ≤ u := by
  have h₁ := logMass_step hA f g u (fun j _ => by linarith [(h j).2])
  have h₂ := logMass_step hA g f (-l) (fun j _ => by linarith [(h j).1])
  constructor <;> linarith

private def squash (x : ℝ) : ℝ := Real.exp x / (1 + Real.exp x)

private theorem squash_der (x : ℝ) :
    HasDerivAt squash (Real.exp x / (1 + Real.exp x)^2) x := by
  have h := (Real.hasDerivAt_exp x).div
    ((hasDerivAt_const x (1 : ℝ)).add (Real.hasDerivAt_exp x))
    (by positivity : (1 : ℝ) + Real.exp x ≠ 0)
  convert h using 1 <;> first | rfl | ring

private theorem squash_lip : LipschitzWith (4⁻¹ : ℝ≥0) squash := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun x => (squash_der x).differentiableAt) fun x => ?_
  have hn : 0 ≤ Real.exp x / (1 + Real.exp x)^2 := by positivity
  simp only [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
    (squash_der x).deriv, abs_of_nonneg hn, NNReal.coe_inv, NNReal.coe_ofNat]
  apply (div_le_iff₀ (by positivity : 0 < (1 + Real.exp x)^2)).2
  nlinarith [sq_nonneg (Real.exp x - 1)]

private theorem event_squash [Fintype J] [DecidableEq J]
    (f : J → ℝ) (A : Finset J) (ha : A.Nonempty) (hb : Aᶜ.Nonempty) :
    (∑ j ∈ A, prob f j) =
      squash (Real.log (mass f A) - Real.log (mass f Aᶜ)) := by
  have hx := mass_pos f ha
  have hy := mass_pos f hb
  have ht : mass f A + mass f Aᶜ = mass f Finset.univ := by
    unfold mass
    rw [Finset.sum_add_sum_compl]
  simp only [prob, ← Finset.sum_div]
  change mass f A / mass f Finset.univ = _
  rw [← ht, squash, Real.exp_sub, Real.exp_log hx, Real.exp_log hy]
  have hd : 1 + mass f A / mass f Aᶜ ≠ 0 := by positivity
  apply (div_eq_div_iff (add_pos hx hy).ne' hd).2
  field_simp [hy.ne'] <;> ring

theorem event_change [Fintype J] [Nonempty J] {f g : J → ℝ} {l u : ℝ}
    (h : ∀ j, l ≤ f j - g j ∧ f j - g j ≤ u) (A : Finset J) :
    |(∑ j ∈ A, prob f j) - (∑ j ∈ A, prob g j)| ≤ (u-l)/4 := by
  classical
  have hlu := (h (Classical.arbitrary J)).1.trans (h (Classical.arbitrary J)).2
  rcases A.eq_empty_or_nonempty with rfl | ha
  · simpa using (by linarith : (0 : ℝ) ≤ (u-l)/4)
  rcases Aᶜ.eq_empty_or_nonempty with hz | hb
  · have hu := (Finset.compl_eq_empty_iff A).1 hz
    simpa only [hu, prob_sum, sub_self, abs_zero] using
      (by linarith : (0 : ℝ) ≤ (u-l)/4)
  have h₁ := logMass_interval ha h
  have h₂ := logMass_interval hb h
  have hd :
      |(Real.log (mass f A) - Real.log (mass f Aᶜ)) -
       (Real.log (mass g A) - Real.log (mass g Aᶜ))| ≤ u-l := by
    apply abs_le.mpr
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  rw [event_squash f A ha hb, event_squash g A ha hb]
  have hs := squash_lip.dist_le_mul
    (Real.log (mass f A) - Real.log (mass f Aᶜ))
    (Real.log (mass g A) - Real.log (mass g Aᶜ))
  simp only [Real.dist_eq, NNReal.coe_inv, NNReal.coe_ofNat] at hs
  refine hs.trans ?_
  calc
    _ ≤ (4 : ℝ)⁻¹ * (u-l) := mul_le_mul_of_nonneg_left hd (by norm_num)
    _ = _ := by ring

theorem prob_l1_interval [Fintype J] [Nonempty J] {f g : J → ℝ} {l u : ℝ}
    (h : ∀ j, l ≤ f j - g j ∧ f j - g j ≤ u) :
    (∑ j, |prob f j - prob g j|) ≤ (u-l)/2 := by
  classical
  let r : J → ℝ := fun j => prob f j - prob g j
  let A : Finset J := Finset.univ.filter (fun j => 0 ≤ r j)
  have hz : (∑ j, r j) = 0 := by
    simp only [r, Finset.sum_sub_distrib, prob_sum, sub_self]
  have ht (j : J) :
      |r j| = 2 * (if 0 ≤ r j then r j else 0) - r j := by
    by_cases hj : 0 ≤ r j
    · rw [if_pos hj, abs_of_nonneg hj]
      ring
    · rw [if_neg hj, abs_of_neg (lt_of_not_ge hj)]
      ring
  have heq : (∑ j, |r j|) = 2 * (∑ j ∈ A, r j) := by
    calc
      _ = ∑ j, (2 * (if 0 ≤ r j then r j else 0) - r j) :=
        Finset.sum_congr rfl fun j _ => ht j
      _ = _ := by
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hz, sub_zero,
          A, Finset.sum_filter]
  have he := event_change h A
  have hA : (∑ j ∈ A, r j) ≤ (u-l)/4 := by
    simpa only [r, Finset.sum_sub_distrib] using (le_abs_self _).trans he
  change (∑ j, |r j|) ≤ (u-l)/2
  rw [heq]
  linarith

section Rows

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem score_change {s : ℝ} (hs : 0 ≤ s) (q q' k k' : E) :
    |s * inner ℝ q k - s * inner ℝ q' k'| ≤
      s * (‖q-q'‖ * ‖k‖ + ‖q'‖ * ‖k-k'‖) := by
  have he : inner ℝ q k - inner ℝ q' k' =
      inner ℝ (q-q') k + inner ℝ q' (k-k') := by
    rw [inner_sub_left, inner_sub_right]
    ring
  rw [← mul_sub, abs_mul, abs_of_nonneg hs, he]
  apply mul_le_mul_of_nonneg_left _ hs
  exact (abs_add_le _ _).trans
    (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))

variable [Fintype J]

def mix (p : J → ℝ) (v : J → F) : F := ∑ j, p j • v j

/-- Only the old weights need to be stochastic for this algebraic estimate. -/
theorem mix_change {p p' : J → ℝ} {v v' : J → F} {dv bv : ℝ}
    (hp : ∀ j, 0 ≤ p j) (hs : (∑ j, p j) = 1)
    (hd : ∀ j, ‖v j - v' j‖ ≤ dv) (hb : ∀ j, ‖v' j‖ ≤ bv) :
    ‖mix p v - mix p' v'‖ ≤ dv + (∑ j, |p j - p' j|) * bv := by
  classical
  have split : mix p v - mix p' v' =
      (∑ j, p j • (v j - v' j)) + ∑ j, (p j - p' j) • v' j := by
    unfold mix
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_sub, sub_smul]
    abel
  have h₁ : ‖∑ j, p j • (v j - v' j)‖ ≤ dv := by
    calc
      _ ≤ ∑ j, ‖p j • (v j - v' j)‖ := norm_sum_le _ _
      _ ≤ ∑ j, p j * dv := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp j)]
        exact mul_le_mul_of_nonneg_left (hd j) (hp j)
      _ = _ := by rw [← Finset.sum_mul, hs, one_mul]
  have h₂ : ‖∑ j, (p j - p' j) • v' j‖ ≤ (∑ j, |p j - p' j|) * bv := by
    calc
      _ ≤ ∑ j, ‖(p j - p' j) • v' j‖ := norm_sum_le _ _
      _ ≤ ∑ j, |p j - p' j| * bv := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hb j) (abs_nonneg _)
      _ = _ := by rw [Finset.sum_mul]
  rw [split]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

def row (s : ℝ) (q : E) (k : J → E) (v : J → F) : F :=
  mix (prob (fun j => s * inner ℝ q (k j))) v

theorem row_change [Nonempty J] {s dq bq dk bk dv bv : ℝ}
    {q q' : E} {k k' : J → E} {v v' : J → F}
    (hs : 0 ≤ s) (hbv : 0 ≤ bv)
    (hΔq : ‖q-q'‖ ≤ dq) (hq : ‖q'‖ ≤ bq)
    (hk : ∀ j, ‖k j‖ ≤ bk) (hΔk : ∀ j, ‖k j - k' j‖ ≤ dk)
    (hΔv : ∀ j, ‖v j - v' j‖ ≤ dv) (hv : ∀ j, ‖v' j‖ ≤ bv) :
    ‖row s q k v - row s q' k' v'‖ ≤ dv + (s * (dq*bk + bq*dk)) * bv := by
  let f : J → ℝ := fun j => s * inner ℝ q (k j)
  let g : J → ℝ := fun j => s * inner ℝ q' (k' j)
  let t := s * (dq*bk + bq*dk)
  have hfg (j : J) : |f j - g j| ≤ t := by
    refine (score_change hs q q' (k j) (k' j)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hs
    exact add_le_add
      (mul_le_mul hΔq (hk j) (norm_nonneg _) ((norm_nonneg _).trans hΔq))
      (mul_le_mul hq (hΔk j) (norm_nonneg _) ((norm_nonneg _).trans hq))
  have he := prob_l1_interval (f := f) (g := g) (l := -t) (u := t)
    (fun j => abs_le.mp (hfg j))
  have h₁ : (∑ j, |prob f j - prob g j|) ≤ t := by linarith
  change ‖mix (prob f) v - mix (prob g) v'‖ ≤ dv + t * bv
  refine (mix_change (p := prob f) (p' := prob g)
    (prob_nonneg f) (prob_sum f) hΔv hv).trans ?_
  exact add_le_add_left (mul_le_mul_of_nonneg_right h₁ hbv) _

end Rows

section Projections

variable {D F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem lin_bound (w : D →L[ℝ] F) {a r : ℝ} {z : D}
    (ha : ‖w‖ ≤ a) (hz : ‖z‖ ≤ r) : ‖w z‖ ≤ a*r :=
  (w.le_opNorm z).trans
    (mul_le_mul ha hz (norm_nonneg _) ((norm_nonneg _).trans ha))

theorem projected_row_change [Fintype J] [Nonempty J] {d : ℕ}
    (wq wk : D →L[ℝ] EuclideanSpace ℝ (Fin d)) (wv : D →L[ℝ] F)
    (x y : J → D) (i : J) {a b c R ε : ℝ}
    (ha : ‖wq‖ ≤ a) (hb : ‖wk‖ ≤ b) (hc : ‖wv‖ ≤ c) (hR : 0 ≤ R)
    (hx : ∀ j, ‖x j‖ ≤ R) (hy : ∀ j, ‖y j‖ ≤ R)
    (hxy : ∀ j, ‖x j - y j‖ ≤ ε) :
    ‖row (Real.sqrt (d : ℝ))⁻¹ (wq (x i)) (fun j => wk (x j)) (fun j => wv (x j)) -
      row (Real.sqrt (d : ℝ))⁻¹ (wq (y i)) (fun j => wk (y j)) (fun j => wv (y j))‖ ≤
        (c * (1 + 2 * a * b * R^2 * (Real.sqrt (d : ℝ))⁻¹)) * ε := by
  let s := (Real.sqrt (d : ℝ))⁻¹
  have hq : ‖wq (x i) - wq (y i)‖ ≤ a*ε := by
    simpa only [map_sub] using (lin_bound wq ha (hxy i))
  have hk (j : J) : ‖wk (x j) - wk (y j)‖ ≤ b*ε := by
    simpa only [map_sub] using (lin_bound wk hb (hxy j))
  have hv (j : J) : ‖wv (x j) - wv (y j)‖ ≤ c*ε := by
    simpa only [map_sub] using (lin_bound wv hc (hxy j))
  have h := row_change (s := s) (q := wq (x i)) (q' := wq (y i))
    (k := fun j => wk (x j)) (k' := fun j => wk (y j))
    (v := fun j => wv (x j)) (v' := fun j => wv (y j))
    (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (mul_nonneg ((norm_nonneg _).trans hc) hR)
    hq (lin_bound wq ha (hy i)) (fun j => lin_bound wk hb (hx j))
    hk hv (fun j => lin_bound wv hc (hy j))
  calc
    _ ≤ c*ε + (s * ((a*ε)*(b*R) + (a*R)*(b*ε))) * (c*R) := h
    _ = _ := by dsimp only [s]; ring

end Projections

end TauCeti.AttentionBounds
```