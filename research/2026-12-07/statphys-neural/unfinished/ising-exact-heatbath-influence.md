Let \(P_x\) be the **law of the updated spin** in the \(\{-1,+1\}\) heat bath with dimensionless field \(x\) and equal a priori masses. With \(d_{\rm TV}(P,Q)=\sup_A|P(A)-Q(A)|\), the sharp result is
\[
\boxed{\quad
\max_{h\in\mathbb R} d_{\rm TV}(P_{h+J},P_{h-J})
= d_{\rm TV}(P_J,P_{-J})=\tanh |J|.
\quad}
\]
For \(J\ne0\), \(h=0\) is the **unique** maximizer. For \(J=0\), every \(h\) is a maximizer. The maximum is over real background fields; it need not be the Dobrushin coefficient of an edge in a *fixed* model.

### Reduction from the PR definitions

In PR54694, `TauCeti.Potential.partitionFunctionWith_singleton` integrates \(\exp(-H_{\{i\}}(\operatorname{update}\omega\,i\,s))\) against \(\rho(ds)\). `TauCeti.Potential.singleSiteDensity_def` divides this weight by the real partition function, and `TauCeti.Potential.singleSiteLaw_def` takes the resulting density **with respect to \(\rho\)**. `TauCeti.Potential.map_gibbsKernelWith_singleton` identifies this law with the spin marginal under the hypotheses of that theorem. In the finite counting convention PR54047 gives the event probability directly in `TauCeti.Potential.gibbsDistribution_singleton_apply_setOf_mem`: it is `ENNReal.ofReal` of the sum of event weights divided by the sum of all spin weights.

Take singleton energy \(C(\omega)-xs\) after inserting \(s\). If both prior atoms have mass \(m\in(0,\infty)\), the real partition function is \(m e^{-C(\omega)}(e^x+e^{-x})\). Multiplying the density by the mass of the \(+1\) atom gives
\[
p(x):=P_x(+1)=\frac{e^x}{e^x+e^{-x}}
=\frac{e^{2x}}{1+e^{2x}}=\sigma(2x),\qquad
2p(x)-1=\tanh x.
\]
Thus counting measure and the uniform probability prior give the same **law**, not the same density. With unequal strictly positive finite prior masses, one must add \(\tfrac12\log(\rho_+/\rho_-)\) to the field; the centering assertion concerns the resulting effective field.

There are only four spin events. The empty and full events give zero difference, and the two singleton events give opposite differences. Hence
\[
d_{\rm TV}(P_x,P_y)=|p(x)-p(y)|=\tfrac12|\tanh x-\tanh y|.
\]
This is not TV between the two kernels viewed as laws on *whole configurations*: if the fixed exterior spin at \(j\) differs, those whole-configuration laws can be distinguished perfectly by observing \(j\).

### Sharp bound: the denominator defect is a square

Reversing the sign of \(J\) just exchanges the two laws. Put \(a=e^{2h}>0\) and \(b=e^{2|J|}\ge1\). The two odds are \(ab\) and \(a/b\). In decreasing probability order their difference is
\[
\begin{aligned}
D(a,b)
&=\frac{ab}{1+ab}-\frac{a}{a+b}\\
&=\frac{b-1}{1+b}\,
  \frac{a(1+b)^2}{(1+ab)(a+b)}.
\end{aligned}
\]
The second factor is positive and at most one, since
\[
(1+ab)(a+b)-a(1+b)^2=b(a-1)^2.
\]
At \(a=1\) it is one. The first factor is \((e^{2|J|}-1)/(e^{2|J|}+1)=\tanh|J|\). If \(J\ne0\) this factor is strictly positive, so equality requires \(a=1\), equivalently \(h=0\). This proves both the bound and its sharpness without a derivative estimate.

**Factor conventions.** With log weight \(J s_i s_j\) per **unordered** bond, flipping \(s_j\) changes the field at \(i\) by \(2J\), from \(h-J\) to \(h+J\). The log odds at \(i\) are twice its field, so the log-odds change is \(4J\). Equivalently the changes in the two spin log weights are \(2Js\), of width \(4|J|\). PR54047's `TauCeti.abs_sum_exp_div_sub_sum_exp_div_le` gives width divided by four, hence the valid linear bound \(|J|\), not the sharp \(\tanh|J|\). There is no further factor two from counting the bond: the potential Hamiltonian sums sets meeting the volume, so \(\{i,j\}\) occurs once. For physical energy \(-K_{ij}s_i s_j\) at inverse temperature \(\beta\), use \(J=\beta K_{ij}\).

In logit units the same result says \(\max_z|\sigma(z+d)-\sigma(z)|=\tanh(|d|/4)\): take \(h=(2z+d)/4\) and \(J=d/4\). For a \(\{0,1\}\) RBM log weight \(Wxy\), the neighbor change \(0\to1\) changes the logit by \(W\), **not** \(4W\). Indeed \(x=(1+s)/2,\ y=(1+t)/2\) gives \(Wxy=(W/4)(1+s+t+st)\). After keeping the induced one-site fields, the sign-spin bond is \(W/4\), giving the sharp uniform bound \(\tanh(|W|/4)\).

There is also a finite-event consequence for PR54047 itself. If the log-weight changes \(f-g\) lie in \([l,u]\), `Finset.log_sum_exp_sub_log_sum_exp_mem_Icc` puts the change of log-sum-exp on each of \(A,A^c\) in that interval when both are nonempty. Their difference is the change of the event logit, so its absolute value is at most \(u-l\). The logit result and monotonicity of \(\tanh\) give **\(\tanh((u-l)/4)\)** in place of the linear \((u-l)/4\); empty and full events have change zero. This refinement is sharp even on two atoms: take \(J=(u-l)/4,\ f(s)=(u+l)/2+Js,\ g(s)=-Js,\ A=\{+1\}\). This is a consequence of the calculation above, not the statement attributed to the PR.

### Direct Dobrushin application

Consider the countable full sign shift with finite one-site fields \(b_i\) and absolutely summable pair interactions at each site. For \(i\ne j\), boundaries agreeing off \(j\) either induce identical laws at \(i\), or compare precisely the fields
\[
h\pm J_{ij},\qquad h=b_i+\sum_{k\ne i,j}J_{ik}\omega_k .
\]
Thus every spin event in the test used by `dobrushinCoeff_le` in PR54047 satisfies the sharp uniform edge bound. Nonedges have influence zero, and `TauCeti.Specification.dobrushinCoeff_self` gives zero on the diagonal. Consequently
\[
 c_{ij}\le \tanh |J_{ij}|\quad(i\ne j),\qquad
 \sup_i\sum_j c_{ij}\le \sup_i\sum_{j\ne i}\tanh |J_{ij}|.
\]
In the PR's coefficient type the edge bound is `ENNReal.ofReal` of the real bound. If the rightmost supremum is **strictly less than one**, the quasilocal Gibbs specification satisfies the row hypothesis of `TauCeti.Specification.existsUnique_isGibbs_of_dobrushin`. This is the direct row-sum application, using `isQuasilocal_gibbsSpecification` as in the final proof in PR54047. It does **not** require deducing the separate sufficient hypothesis `2 * |β| * b < 1` of `TauCeti.Potential.existsUnique_isGibbs_of_highTemperature`.

For a concrete distinction between a uniform edge bound and an actual coefficient, take the zero-field nearest-neighbor chain on \(\mathbb Z\) with constant \(J\ne0\). When testing one neighbor, the other forces \(h\in\{-J,J\}\), never zero. The compared fields are \(0\) and \(2J\), or \(-2J\) and \(0\). Thus each neighbor coefficient is **exactly** \(\tfrac12\tanh(2|J|)\): a singleton event attains it, and these exhaust the possible nonzero TV differences. The actual row sum is \(\tanh(2|J|)<1\) at every finite coupling, even when \(2\tanh|J|\ge1\). Failure of the uniform sufficient test is not evidence of phase coexistence. In finite volume with fixed boundary and finite energies, the Gibbs law is already uniquely given by normalization of a positive finite sum; its partition function is real analytic in the real fields and couplings and strictly positive. The single-site maximization is not a finite-volume phase transition.

### Lean 4.33.1 proof text

The file below separates the positive-real algebra from the exponential specialization. `greatestTV` gives a maximum, including its witness, rather than only an upper bound on a supremum. The sigmoid bridge uses `Real.sigmoid_log` used in PR54047; for the three elementary hyperbolic identities the proof searches by **statement** rather than assuming a Tau Ceti lemma name. The file targets a checkout with the supplied sigmoid module. I have no compilation log and make no compilation claim. The identification of the measure marginal and the application to the specification above are mathematical arguments, not additional Lean theorems claimed by this file.

```lean
import Mathlib
import TauCeti.Analysis.SpecialFunctions.Sigmoid

noncomputable section

namespace TauCeti.IsingHeatBath

-- Algebraic core; b may even be below one here.
def oddsGap (a b : ℝ) : ℝ :=
  a * b / (1 + a * b) - a / (a + b)

theorem oddsGap_factor {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    oddsGap a b =
      ((b - 1) / (1 + b)) *
        (a * (1 + b)^2 / ((1 + a*b) * (a + b))) := by
  have h₁ : 1 + a*b ≠ 0 := by positivity
  have h₂ : a + b ≠ 0 := by positivity
  have h₃ : 1 + b ≠ 0 := by positivity
  unfold oddsGap
  field_simp [h₁, h₂, h₃, mul_ne_zero h₁ h₂] <;> ring

theorem oddsGap_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |oddsGap a b| ≤ |(b - 1) / (1 + b)| := by
  have hd : 0 < (1 + a*b) * (a + b) := by positivity
  have hf : 0 ≤ a * (1 + b)^2 / ((1 + a*b) * (a + b)) := by
    positivity
  have hle : a * (1 + b)^2 / ((1 + a*b) * (a + b)) ≤ 1 := by
    apply (div_le_iff₀ hd).2
    nlinarith only [mul_nonneg hb.le (sq_nonneg (a - 1))]
  rw [oddsGap_factor ha hb, abs_mul, abs_of_nonneg hf]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hle (abs_nonneg ((b - 1) / (1 + b)))

theorem oddsGap_one (b : ℝ) : oddsGap 1 b = (b - 1) / (1 + b) := by
  simp only [oddsGap, one_mul, sub_div]

-- Positive odds obtained by dividing two positive weights.
private theorem odds_div {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (u / v) / (1 + u / v) = u / (u + v) := by
  have h₁ : 1 + u / v ≠ 0 := by positivity
  have h₂ : u + v ≠ 0 := by positivity
  apply (div_eq_div_iff h₁ h₂).2
  field_simp [hv.ne'] <;> ring

def heat (x : ℝ) : ℝ :=
  Real.exp (2*x) / (1 + Real.exp (2*x))

theorem heat_mass (x : ℝ) :
    heat x = Real.exp x / (Real.exp x + Real.exp (-x)) := by
  have e : Real.exp (2*x) = Real.exp x / Real.exp (-x) := by
    rw [← Real.exp_sub, sub_neg_eq_add, two_mul]
  simpa only [heat, e] using
    (odds_div (Real.exp_pos x) (Real.exp_pos (-x)))

theorem sigmoid_eq_heat (x : ℝ) : Real.sigmoid (2*x) = heat x := by
  let t := Real.exp (2*x)
  have ht : 0 < t := Real.exp_pos _
  have e : Real.sigmoid (Real.log t) = t / (1 + t) := by
    rw [Real.sigmoid_log ht] <;>
      field_simp [ht.ne', (by positivity : 1 + t ≠ 0),
        (by positivity : t + 1 ≠ 0)] <;> ring
  simpa only [t, Real.log_exp, heat] using e

theorem tanh_mean (x : ℝ) : Real.tanh x = 2 * heat x - 1 := by
  have ht : Real.tanh x = Real.sinh x / Real.cosh x := by
    first | rfl | exact?
  have hs : Real.sinh x = (Real.exp x - Real.exp (-x)) / 2 := by
    first | rfl | exact?
  have hc : Real.cosh x = (Real.exp x + Real.exp (-x)) / 2 := by
    first | rfl | exact?
  have hd : Real.exp x + Real.exp (-x) ≠ 0 := by positivity
  have hd' : (Real.exp x + Real.exp (-x)) / 2 ≠ 0 := by positivity
  rw [ht, hs, hc, heat_mass]
  field_simp [hd, hd'] <;> ring

theorem tanh_ratio (x : ℝ) :
    Real.tanh x = (Real.exp (2*x) - 1) / (1 + Real.exp (2*x)) := by
  rw [tanh_mean, heat]
  field_simp [(by positivity : 1 + Real.exp (2*x) ≠ 0)] <;> ring

private theorem abs_ratio {x : ℝ} (hx : 0 ≤ x) :
    |(Real.exp (2*x) - 1) / (1 + Real.exp (2*x))| = Real.tanh x := by
  have he : (1 : ℝ) ≤ Real.exp (2*x) := by
    simpa only [Real.exp_zero] using
      (Real.exp_le_exp.2 (show (0 : ℝ) ≤ 2*x by linarith))
  rw [tanh_ratio]
  exact abs_of_nonneg (div_nonneg (sub_nonneg.mpr he) (by positivity))

theorem heat_gap (h J : ℝ) :
    heat (h + J) - heat (h - J) =
      oddsGap (Real.exp (2*h)) (Real.exp (2*J)) := by
  simp only [heat, oddsGap, mul_add, mul_sub, Real.exp_add, Real.exp_sub,
    odds_div (Real.exp_pos (2*h)) (Real.exp_pos (2*J))]

def tv (h J : ℝ) : ℝ := |heat (h + J) - heat (h - J)|

theorem tv_odds (h J : ℝ) :
    tv h J = |oddsGap (Real.exp (2*h)) (Real.exp (2 * |J|))| := by
  calc
    tv h J = tv h |J| := by
      rcases le_total 0 J with hJ | hJ
      · rw [abs_of_nonneg hJ]
      · simpa only [tv, abs_of_nonpos hJ, sub_neg_eq_add, ← sub_eq_add_neg]
          using (abs_sub_comm (heat (h + J)) (heat (h - J)))
    _ = _ := congrArg (fun z : ℝ => |z|) (heat_gap h |J|)

theorem tv_le (h J : ℝ) : tv h J ≤ Real.tanh |J| := by
  rw [tv_odds, ← abs_ratio (abs_nonneg J)]
  exact oddsGap_le (Real.exp_pos _) (Real.exp_pos _)

theorem tv_zero (J : ℝ) : tv 0 J = Real.tanh |J| := by
  rw [tv_odds, mul_zero, Real.exp_zero, oddsGap_one]
  exact abs_ratio (abs_nonneg J)

theorem greatestTV (J : ℝ) :
    IsGreatest (Set.range (fun h : ℝ => tv h J)) (Real.tanh |J|) := by
  constructor
  · exact ⟨0, tv_zero J⟩
  · rintro t ⟨h, rfl⟩
    exact tv_le h J

end TauCeti.IsingHeatBath

end
```