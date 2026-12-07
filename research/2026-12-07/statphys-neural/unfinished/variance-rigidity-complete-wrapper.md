```lean
import VarianceRigidity
import GibbsFiniteTable

/-!
Client module for the two supplied files. The variance step uses
`DataAugmentationResearch.return_conditional_constant_of_stationary_diagonal`.
No compilation log for this client module is asserted.
-/

open scoped BigOperators

namespace GibbsResearch.FiniteTable

noncomputable section

variable {V H : Type*} [Fintype V] [Fintype H]

/-- Draw a hidden state given `v`, then return to a visible state `u`. -/
def visibleStep (p : Matrix V H ℝ) : Matrix V V ℝ :=
  fun v u => ∑ h : H, hiddenGiven p v h * visibleGiven p h u

/-- One step gives the visible marginal from every starting visible state. -/
def VisibleExactMixing (p : Matrix V H ℝ) : Prop :=
  ∀ v u : V, visibleStep p v u = rowMass p u

def ProductMarginals (p : Matrix V H ℝ) : Prop :=
  ∀ (v : V) (h : H), p v h = rowMass p v * colMass p h

theorem marginal_pos_of_positive_normalized (p : Matrix V H ℝ)
    (hp : ∀ v h, 0 < p v h)
    (hnorm : (∑ v : V, ∑ h : H, p v h) = 1) :
    (∀ v, 0 < rowMass p v) ∧ (∀ h, 0 < colMass p h) := by
  classical
  obtain ⟨⟨v₀, h₀⟩⟩ := nonempty_pair_of_normalized p hnorm
  constructor
  · intro v
    unfold rowMass
    exact Finset.sum_pos (fun h _ => hp v h) ⟨h₀, Finset.mem_univ h₀⟩
  · intro h
    unfold colMass
    exact Finset.sum_pos (fun v _ => hp v h) ⟨v₀, Finset.mem_univ v₀⟩

theorem sum_rowMass_of_normalized (p : Matrix V H ℝ)
    (hnorm : (∑ v : V, ∑ h : H, p v h) = 1) :
    (∑ v : V, rowMass p v) = 1 :=
  hnorm

theorem sum_colMass_of_normalized (p : Matrix V H ℝ)
    (hnorm : (∑ v : V, ∑ h : H, p v h) = 1) :
    (∑ h : H, colMass p h) = 1 := by
  classical
  calc
    (∑ h : H, colMass p h) = ∑ v : V, ∑ h : H, p v h := by
      unfold colMass
      rw [Finset.sum_comm]
    _ = 1 := hnorm

theorem rowMass_mul_hiddenGiven (p : Matrix V H ℝ) (v : V) (h : H)
    (hr : 0 < rowMass p v) :
    rowMass p v * hiddenGiven p v h = p v h := by
  calc
    rowMass p v * hiddenGiven p v h =
        (p v h / rowMass p v) * rowMass p v := mul_comm _ _
    _ = p v h := div_mul_cancel₀ _ hr.ne'

theorem colMass_mul_visibleGiven (p : Matrix V H ℝ) (v : V) (h : H)
    (hc : 0 < colMass p h) :
    colMass p h * visibleGiven p h v = p v h := by
  calc
    colMass p h * visibleGiven p h v =
        (p v h / colMass p h) * colMass p h := mul_comm _ _
    _ = p v h := div_mul_cancel₀ _ hc.ne'

theorem table_bayes (p : Matrix V H ℝ) (v : V) (h : H)
    (hr : 0 < rowMass p v) (hc : 0 < colMass p h) :
    rowMass p v * hiddenGiven p v h = colMass p h * visibleGiven p h v :=
  (rowMass_mul_hiddenGiven p v h hr).trans (colMass_mul_visibleGiven p v h hc).symm

theorem sum_hiddenGiven_of_rowMass_pos (p : Matrix V H ℝ) (v : V)
    (hr : 0 < rowMass p v) : (∑ h : H, hiddenGiven p v h) = 1 := by
  classical
  apply mul_left_cancel₀ hr.ne'
  rw [Finset.mul_sum, mul_one]
  change (∑ h : H, rowMass p v * hiddenGiven p v h) = ∑ h : H, p v h
  exact Finset.sum_congr rfl (fun h _ => rowMass_mul_hiddenGiven p v h hr)

theorem sum_visibleGiven_of_colMass_pos (p : Matrix V H ℝ) (h : H)
    (hc : 0 < colMass p h) : (∑ v : V, visibleGiven p h v) = 1 := by
  classical
  apply mul_left_cancel₀ hc.ne'
  rw [Finset.mul_sum, mul_one]
  change (∑ v : V, colMass p h * visibleGiven p h v) = ∑ v : V, p v h
  exact Finset.sum_congr rfl (fun v _ => colMass_mul_visibleGiven p v h hc)

theorem visibleGiven_mean (p : Matrix V H ℝ) (hc : ∀ h, 0 < colMass p h)
    (v : V) : (∑ h : H, colMass p h * visibleGiven p h v) = rowMass p v := by
  classical
  unfold rowMass
  exact Finset.sum_congr rfl (fun h _ => colMass_mul_visibleGiven p v h (hc h))

theorem visibleStep_positive_stochastic (p : Matrix V H ℝ)
    (hp : ∀ v h, 0 < p v h)
    (hnorm : (∑ v : V, ∑ h : H, p v h) = 1) :
    (∀ v u, 0 < visibleStep p v u) ∧
    (∀ v, (∑ u : V, visibleStep p v u) = 1) := by
  classical
  obtain ⟨hr, hc⟩ := marginal_pos_of_positive_normalized p hp hnorm
  obtain ⟨⟨v₀, h₀⟩⟩ := nonempty_pair_of_normalized p hnorm
  have ha (v : V) (h : H) : 0 < hiddenGiven p v h :=
    div_pos (hp v h) (hr v)
  have hb (h : H) (u : V) : 0 < visibleGiven p h u :=
    div_pos (hp u h) (hc h)
  constructor
  · intro v u
    unfold visibleStep
    exact Finset.sum_pos (fun h _ => mul_pos (ha v h) (hb h u))
      ⟨h₀, Finset.mem_univ h₀⟩
  · intro v
    calc
      (∑ u : V, visibleStep p v u) =
          ∑ h : H, ∑ u : V, hiddenGiven p v h * visibleGiven p h u := by
        unfold visibleStep
        rw [Finset.sum_comm]
      _ = ∑ h : H, hiddenGiven p v h := by
        apply Finset.sum_congr rfl
        intro h _
        rw [← Finset.mul_sum, sum_visibleGiven_of_colMass_pos p h (hc h), mul_one]
      _ = 1 := sum_hiddenGiven_of_rowMass_pos p v (hr v)

theorem rowMass_stationary_visibleStep (p : Matrix V H ℝ)
    (hp : ∀ v h, 0 < p v h)
    (hnorm : (∑ v : V, ∑ h : H, p v h) = 1) (u : V) :
    (∑ v : V, rowMass p v * visibleStep p v u) = rowMass p u := by
  classical
  obtain ⟨hr, hc⟩ := marginal_pos_of_positive_normalized p hp hnorm
  calc
    (∑ v : V, rowMass p v * visibleStep p v u) =
        ∑ v : V, ∑ h : H, p v h * visibleGiven p h u := by
      apply Finset.sum_congr rfl
      intro v _
      unfold visibleStep
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      rw [← mul_assoc, rowMass_mul_hiddenGiven p v h (hr v)]
    _ = ∑ h : H, ∑ v : V, p v h * visibleGiven p h u := by
      rw [Finset.sum_comm]
    _ = ∑ h : H, colMass p h * visibleGiven p h u := by
      apply Finset.sum_congr rfl
      intro h _
      unfold colMass
      rw [Finset.sum_mul]
    _ = rowMass p u := visibleGiven_mean p hc u

theorem visibleExactMixing_of_productMarginals (p : Matrix V H ℝ)
    (hp : ∀ v h, 0 < p v h)
    (hnorm : (∑ v : V, ∑ h : H, p v h) = 1)
    (hprod : ProductMarginals p) : VisibleExactMixing p := by
  classical
  obtain ⟨hr, hc⟩ := marginal_pos_of_positive_normalized p hp hnorm
  intro v u
  have hb (h : H) : visibleGiven p h u = rowMass p u := by
    change p u h / colMass p h = rowMass p u
    exact (div_eq_iff (hc h).ne').2 (hprod u h)
  calc
    visibleStep p v u = ∑ h : H, hiddenGiven p v h * rowMass p u := by
      unfold visibleStep
      exact Finset.sum_congr rfl (fun h _ => by rw [hb h])
    _ = (∑ h : H, hiddenGiven p v h) * rowMass p u := by rw [Finset.sum_mul]
    _ = rowMass p u := by
      rw [sum_hiddenGiven_of_rowMass_pos p v (hr v), one_mul]

/-- No off-diagonal transition hypothesis is needed for rigidity. -/
theorem visibleStep_diagonal_iff_productMarginals (p : Matrix V H ℝ)
    (hp : ∀ v h, 0 < p v h)
    (hnorm : (∑ v : V, ∑ h : H, p v h) = 1) :
    (∀ v : V, visibleStep p v v = rowMass p v) ↔ ProductMarginals p := by
  constructor
  · intro hdiag
    obtain ⟨hr, hc⟩ := marginal_pos_of_positive_normalized p hp hnorm
    have hconst : ∀ h v, visibleGiven p h v = rowMass p v :=
      DataAugmentationResearch.return_conditional_constant_of_stationary_diagonal
        (colMass p) (visibleGiven p) (rowMass p) (hiddenGiven p)
        hc (sum_colMass_of_normalized p hnorm) (visibleGiven_mean p hc)
        (fun v h => table_bayes p v h (hr v) (hc h)) hdiag
    intro v h
    calc
      p v h = colMass p h * visibleGiven p h v :=
        (colMass_mul_visibleGiven p v h (hc h)).symm
      _ = colMass p h * rowMass p v := by rw [hconst h v]
      _ = rowMass p v * colMass p h := mul_comm _ _
  · intro hprod v
    exact visibleExactMixing_of_productMarginals p hp hnorm hprod v v

theorem visibleExactMixing_iff_productMarginals (p : Matrix V H ℝ)
    (hp : ∀ v h, 0 < p v h)
    (hnorm : (∑ v : V, ∑ h : H, p v h) = 1) :
    VisibleExactMixing p ↔ ProductMarginals p := by
  constructor
  · intro hmix
    exact (visibleStep_diagonal_iff_productMarginals p hp hnorm).mp
      (fun v => hmix v v)
  · exact visibleExactMixing_of_productMarginals p hp hnorm

/-- The link to pair reversibility is through product marginals, not through
    an identification of pair balance with visible balance. -/
theorem visibleExactMixing_iff_pairSweep_reversible (p : Matrix V H ℝ)
    (hp : ∀ v h, 0 < p v h)
    (hnorm : (∑ v : V, ∑ h : H, p v h) = 1) :
    VisibleExactMixing p ↔ PairReversible p (pairSweep p) :=
  (visibleExactMixing_iff_productMarginals p hp hnorm).trans
    (pairSweep_reversible_iff_product p hp hnorm).symm

end

end GibbsResearch.FiniteTable

#print axioms GibbsResearch.FiniteTable.visibleStep_diagonal_iff_productMarginals
#print axioms GibbsResearch.FiniteTable.visibleExactMixing_iff_productMarginals
```