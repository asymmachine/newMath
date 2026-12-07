For a positive weight matrix \(W\) on nonempty finite sets \(V,H\), the visible transition matrix \(Q\) need not be symmetric. The matrix that **is** symmetric is its stationary flux:
\[
\boxed{\quad D_p Q=\frac{1}{Z}W D_c^{-1}W^{\mathsf T}.\quad}
\]
Here \(c\) is the vector of column sums of \(W\), \(Z\) is its total mass, \(p\) is the normalized vector of row sums, and \(D_x\) denotes the diagonal matrix with diagonal \(x\). This identity does not require reversibility of the sweep on \(V\times H\).

### Derivation, including the double sum

Use source states as row indices. Put
\[
r_v=\sum_h W_{vh},\quad c_h=\sum_v W_{vh},\quad
Z=\sum_v r_v=\sum_h c_h .
\]
The last equality is finite sum interchange. The sums defining \(r_v,c_h,Z\) are nonempty sums of positive numbers. Define
\[
J_{vh}=W_{vh}/Z,\quad p_v=r_v/Z,\quad q_h=c_h/Z,\quad
A_{vh}=W_{vh}/r_v,\quad B_{hv}=W_{vh}/c_h .
\]
Summing \(J\) across a row gives \(p_v\); summing down a column gives \(q_h\). Summing either marginal gives \(Z/Z=1\), hence the joint sums to one too. The row sums of \(A,B\) are \(r_v/r_v=1\) and \(c_h/c_h=1\). Cancellation gives **both** disintegrations
\[
p_v A_{vh}=J_{vh}=q_h B_{hv},
\]
so \(A_{vh}=J_{vh}/p_v\) and \(B_{hv}=J_{vh}/q_h\). If the input is already a probability table, \(Z=1\).

The pair sweep has entry \(S_{(v,h),(u,k)}=A_{vk}B_{ku}\). Summing over the *new* hidden index \(k\) gives \(Q_{vu}=(AB)_{vu}\), independently of the *old* hidden index \(h\). This independence is why the visible transition is Markov even without a stationary initialization. Its row sum is \(\sum_k A_{vk}\sum_u B_{ku}=1\).

To obtain the stationary visible flux, sum over **both** hidden endpoints:
\[
F_{vu}=\sum_h\sum_k J_{vh} A_{vk}B_{ku}.
\]
Doing the \(k\)-sum first gives \(p_vQ_{vu}\). Doing the \(h\)-sum first gives
\[
F_{vu}=\sum_k(p_v A_{vk})B_{ku}
      =\sum_k q_k B_{kv} B_{ku}
      =\frac{1}{Z}\sum_k\frac{W_{vk}W_{uk}}{c_k}.
\]
The last summand is symmetric in \(v,u\) for **each** \(k\); the original pair-flux summand need not be symmetric under \((v,h)\leftrightarrow(u,k)\). Thus \(p_v Q_{vu}=p_u Q_{uv}\), and summing over \(v\) gives \(\sum_v p_vQ_{vu}=p_u\).

In the supplied diff, the exact RBM counterparts in namespace `TauCeti.RestrictedBoltzmannMachine` are `visibleChain_singleton` for \(AB\), `jointLaw_singleton_eq_mul_hiddenKernel` and `jointLaw_singleton_eq_mul_visibleKernel` for the two disintegrations, and `isReversible_visibleChain` for the flux argument. The construction below derives the disintegrations from a table instead of importing any of those results.

### Lean module candidate

Target: Lean 4.33.1 with Mathlib. This is a standalone candidate, not a compilation report; no build log for it is supplied. It uses `GibbsBalance.lean`'s argument order `pv v`, `ph h`, `hidden v h`, `visible h v`. In particular, `chain` is ordinary real matrix multiplication, and `flux_transpose` is an equality of real matrices.

```lean
import Mathlib

noncomputable section
open scoped BigOperators

namespace GibbsResearch.FiniteDA

variable {V H : Type*} [Fintype V] [Fintype H]
variable (w : Matrix V H ℝ)

def row (v : V) : ℝ := ∑ h, w v h
def col (h : H) : ℝ := ∑ v, w v h
def mass : ℝ := ∑ v, row w v

def joint : Matrix V H ℝ := fun v h => w v h / mass w
def pv (v : V) : ℝ := row w v / mass w
def ph (h : H) : ℝ := col w h / mass w

def hidden : Matrix V H ℝ := fun v h => w v h / row w v
def visible : Matrix H V ℝ := fun h v => w v h / col w h

def chain : Matrix V V ℝ := hidden w * visible w

def sweep : Matrix (V × H) (V × H) ℝ :=
  fun x y => hidden w x.1 y.2 * visible w y.2 y.1

/-- Marginalize the pair flux over both hidden endpoints. -/
def flux : Matrix V V ℝ := fun v u =>
  ∑ h, ∑ k, joint w v h * sweep w (v, h) (u, k)

theorem chain_apply (v u : V) :
    chain w v u = ∑ k, hidden w v k * visible w k u := by
  simp only [chain, Matrix.mul_apply]

theorem cols_sum : (∑ h, col w h) = mass w := by
  unfold col mass row
  rw [Finset.sum_comm]

theorem joint_row (v : V) : (∑ h, joint w v h) = pv w v := by
  simp only [joint, pv, row, Finset.sum_div]

theorem joint_col (h : H) : (∑ v, joint w v h) = ph w h := by
  simp only [joint, ph, col, Finset.sum_div]

/-- Do the new-hidden sum first. No cancellation is used. -/
theorem flux_eq (v u : V) : flux w v u = pv w v * chain w v u := by
  change (∑ h, ∑ k, joint w v h * (hidden w v k * visible w k u)) = _
  calc
    _ = ∑ h, joint w v h * chain w v u := by
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [chain_apply, Finset.mul_sum]
    _ = _ := by rw [← Finset.sum_mul, joint_row]

/-- Do the old-hidden sum first. Bayes is the only disintegration input. -/
theorem flux_mixture_of_bayes
    (b : ∀ v k, pv w v * hidden w v k = ph w k * visible w k v)
    (v u : V) :
    flux w v u = ∑ k, ph w k * (visible w k v * visible w k u) := by
  change (∑ h, ∑ k, joint w v h * (hidden w v k * visible w k u)) = _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul, joint_row, ← mul_assoc, b v k, mul_assoc]

section Positive

variable [nV : Nonempty V] [nH : Nonempty H]
variable (hw : ∀ v h, 0 < w v h)
include nV nH hw

theorem row_pos (v : V) : 0 < row w v := by
  unfold row
  exact Finset.sum_pos (fun h _ => hw v h) Finset.univ_nonempty

theorem col_pos (h : H) : 0 < col w h := by
  unfold col
  exact Finset.sum_pos (fun v _ => hw v h) Finset.univ_nonempty

theorem mass_pos : 0 < mass w := by
  unfold mass
  exact Finset.sum_pos (fun v _ => row_pos w hw v) Finset.univ_nonempty

theorem joint_pos (v : V) (h : H) : 0 < joint w v h :=
  div_pos (hw v h) (mass_pos w hw)

theorem pv_pos (v : V) : 0 < pv w v :=
  div_pos (row_pos w hw v) (mass_pos w hw)

theorem ph_pos (h : H) : 0 < ph w h :=
  div_pos (col_pos w hw h) (mass_pos w hw)

theorem hidden_pos (v : V) (h : H) : 0 < hidden w v h :=
  div_pos (hw v h) (row_pos w hw v)

theorem visible_pos (h : H) (v : V) : 0 < visible w h v :=
  div_pos (hw v h) (col_pos w hw h)

theorem pv_sum : (∑ v, pv w v) = 1 := by
  change (∑ v, row w v / mass w) = 1
  rw [← Finset.sum_div]
  exact div_self (mass_pos w hw).ne'

theorem ph_sum : (∑ h, ph w h) = 1 := by
  change (∑ h, col w h / mass w) = 1
  rw [← Finset.sum_div, cols_sum, div_self (mass_pos w hw).ne']

theorem joint_sum : (∑ v, ∑ h, joint w v h) = 1 := by
  simp only [joint_row]
  exact pv_sum w hw

theorem hidden_sum (v : V) : (∑ h, hidden w v h) = 1 := by
  change (∑ h, w v h / row w v) = 1
  rw [← Finset.sum_div]
  exact div_self (row_pos w hw v).ne'

theorem visible_sum (h : H) : (∑ v, visible w h v) = 1 := by
  change (∑ v, w v h / col w h) = 1
  rw [← Finset.sum_div]
  exact div_self (col_pos w hw h).ne'

theorem pv_hidden (v : V) (h : H) :
    pv w v * hidden w v h = joint w v h := by
  change (row w v / mass w) * (w v h / row w v) = w v h / mass w
  field_simp [(row_pos w hw v).ne', (mass_pos w hw).ne'] <;> ring

theorem ph_visible (v : V) (h : H) :
    ph w h * visible w h v = joint w v h := by
  change (col w h / mass w) * (w v h / col w h) = w v h / mass w
  field_simp [(col_pos w hw h).ne', (mass_pos w hw).ne'] <;> ring

theorem bayes (v : V) (h : H) :
    pv w v * hidden w v h = ph w h * visible w h v :=
  (pv_hidden w hw v h).trans (ph_visible w hw v h).symm

theorem hidden_of_joint (v : V) (h : H) :
    hidden w v h = joint w v h / pv w v := by
  rw [← pv_hidden w hw v h]
  field_simp [(pv_pos w hw v).ne'] <;> ring

theorem visible_of_joint (h : H) (v : V) :
    visible w h v = joint w v h / ph w h := by
  rw [← ph_visible w hw v h]
  field_simp [(ph_pos w hw h).ne'] <;> ring

theorem chain_sum (v : V) : (∑ u, chain w v u) = 1 := by
  calc
    _ = ∑ u, ∑ k, hidden w v k * visible w k u := by
      simp only [chain_apply]
    _ = ∑ k, ∑ u, hidden w v k * visible w k u := by
      rw [Finset.sum_comm]
    _ = ∑ k, hidden w v k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum, visible_sum w hw k, mul_one]
    _ = 1 := hidden_sum w hw v

theorem sweep_sum (x : V × H) : (∑ y, sweep w x y) = 1 := by
  rw [Fintype.sum_prod_type]
  change (∑ u, ∑ k, hidden w x.1 k * visible w k u) = 1
  simpa only [chain_apply] using (chain_sum w hw x.1)

theorem chain_pos (v u : V) : 0 < chain w v u := by
  rw [chain_apply]
  exact Finset.sum_pos
    (fun k _ => mul_pos (hidden_pos w hw v k) (visible_pos w hw k u))
    Finset.univ_nonempty

theorem flux_weights (v u : V) :
    flux w v u = ∑ k, (w v k * w u k) / (mass w * col w k) := by
  rw [flux_mixture_of_bayes w (bayes w hw) v u]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (col w k / mass w) * ((w v k / col w k) * (w u k / col w k)) =
    (w v k * w u k) / (mass w * col w k)
  field_simp [(col_pos w hw k).ne', (mass_pos w hw).ne'] <;> ring

theorem flux_swap (v u : V) : flux w v u = flux w u v := by
  rw [flux_weights w hw v u, flux_weights w hw u v]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_comm (w v k) (w u k)]

theorem flux_transpose : (flux w).transpose = flux w := by
  funext v u
  exact flux_swap w hw u v

theorem detailed_balance (v u : V) :
    pv w v * chain w v u = pv w u * chain w u v := by
  calc
    _ = flux w v u := (flux_eq w v u).symm
    _ = flux w u v := flux_swap w hw v u
    _ = _ := flux_eq w u v

theorem stationary (u : V) : (∑ v, pv w v * chain w v u) = pv w u := by
  calc
    _ = ∑ v, pv w u * chain w u v :=
      Finset.sum_congr rfl fun v _ => detailed_balance w hw v u
    _ = _ := by rw [← Finset.mul_sum, chain_sum w hw u, mul_one]

theorem set_balance (s t : Finset V) :
    (∑ v ∈ s, ∑ u ∈ t, pv w v * chain w v u) =
      ∑ u ∈ t, ∑ v ∈ s, pv w u * chain w u v := by
  calc
    _ = ∑ v ∈ s, ∑ u ∈ t, pv w u * chain w u v :=
      Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun u _ => detailed_balance w hw v u
    _ = _ := by rw [Finset.sum_comm]

end Positive
end GibbsResearch.FiniteDA
```

### Check against the pair theorem

`GibbsResearch.visible_conditional_eq_of_pair_balance` assumes **pair** balance. Its conclusion that the visible conditional is constant in the hidden state is not a consequence of visible balance. In fact, take
\[
W=\begin{pmatrix}1&1\\1&3\end{pmatrix},\qquad
A=B=\begin{pmatrix}1/2&1/2\\1/4&3/4\end{pmatrix},\qquad
Q=\begin{pmatrix}3/8&5/8\\5/16&11/16\end{pmatrix}.
\]
Here \(r=c=(2,4)\) and \(p=(1/3,2/3)\). These reproduce the row convention and entries of `RBMStandardVisible.conditional_square` and `RBMStandardVisible.detailed_balance` over \(\mathbb R\). Both visible off-diagonal fluxes equal \(5/24\). But from \((0,0)\) to \((0,1)\) the pair flux is \((1/6)(1/2)(1/4)=1/48\), and in reverse it is \((1/6)(1/2)(1/2)=1/24\).

The precise connection to the supplied `GibbsResearch.pair_balance_iff_joint_product` is that its hypotheses can now be discharged, in order, by `pv_pos w hw`, `ph_pos w hw`, `hidden_pos w hw`, `ph_sum w hw`, `hidden_sum w hw`, and `bayes w hw`, using the candidate's namespace. Its product conclusion for the example fails already at \(J_{00}=1/6\ne(1/3)(1/3)\). Thus the general visible result and the pair obstruction apply to the **same** table without conflict.

### Minimum hypotheses

* For the literal probability construction by division on the entire state spaces, nonnegative entries and **positive row and column sums** suffice. Entrywise positivity is stronger: it gives entrywise positivity of both conditionals and of \(Q\). With positive margins but zeros in the table, \(Q_{vu}>0\) exactly when rows \(v,u\) share a positive column entry.
* For a nonnegative table of positive total mass with null rows or columns, one can restrict to positive-marginal states, or assign arbitrary stochastic conditional rows at null conditioning states. The product-form Bayes identities still hold there because both sides are zero. Simply using Lean's division by zero there does **not** give normalized conditional rows.
* For the **flux symmetry calculation** once \(A,B,p,q\) are given, all that is used is the finite hidden sum and \(p_vA_{vk}=q_kB_{kv}\). Stochastic row sums and a normalized nonnegative marginal are what give the identity its Markov and probability interpretation. No RBM energy representation, conditional independence within a layer, product joint law, or pair reversibility is needed.