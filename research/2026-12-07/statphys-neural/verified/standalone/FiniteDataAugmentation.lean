import Mathlib.Tactic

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

#print axioms GibbsResearch.FiniteDA.detailed_balance
