import Mathlib.Tactic

open scoped BigOperators
namespace DataAugmentationResearch

/-- A positive finite weighted law has zero variance only for constant data. -/
theorem constant_of_mean_second_moment {H : Type*} [Fintype H]
    (w f : H → ℝ) (m : ℝ) (hw : ∀ i, 0 < w i)
    (hnorm : ∑ i, w i = 1) (hmean : ∑ i, w i * f i = m)
    (hsecond : ∑ i, w i * (f i) ^ 2 = m ^ 2) : ∀ i, f i = m := by
  classical
  have hterm (i : H) : w i * (f i - m) ^ 2 =
      w i * (f i) ^ 2 - (2 * m) * (w i * f i) + m ^ 2 * w i := by ring
  have hv : ∑ i, w i * (f i - m) ^ 2 = 0 := by
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hsecond, hmean, hnorm]
    ring
  intro i
  have hle : w i * (f i - m) ^ 2 ≤ ∑ j, w j * (f j - m) ^ 2 :=
    Finset.single_le_sum (f := fun j ↦ w j * (f j - m) ^ 2)
      (fun j _ ↦ mul_nonneg (hw j).le (sq_nonneg (f j - m)))
      (Finset.mem_univ i)
  rw [hv] at hle
  have heq : w i * (f i - m) ^ 2 = 0 :=
    le_antisymm hle (mul_nonneg (hw i).le (sq_nonneg _))
  have hs : (f i - m) ^ 2 = 0 :=
    (mul_eq_zero.mp heq).resolve_left (ne_of_gt (hw i))
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)

/-- For a data-augmentation kernel, exact stationary diagonal entries already force
    the return conditional to be independent of the hidden state. -/
theorem return_conditional_constant_of_stationary_diagonal
    {H V : Type*} [Fintype H]
    (ph : H → ℝ) (B : H → V → ℝ) (pv : V → ℝ) (T : V → H → ℝ)
    (hph : ∀ h, 0 < ph h) (hnorm : ∑ h, ph h = 1)
    (hmean : ∀ v, ∑ h, ph h * B h v = pv v)
    (bayes : ∀ v h, pv v * T v h = ph h * B h v)
    (hdiag : ∀ v, ∑ h, T v h * B h v = pv v) :
    ∀ h v, B h v = pv v := by
  classical
  intro h v
  have hsecond : ∑ k, ph k * (B k v) ^ 2 = (pv v) ^ 2 := by
    calc
      (∑ k, ph k * (B k v) ^ 2) = ∑ k, (pv v * T v k) * B k v := by
        apply Finset.sum_congr rfl
        intro k _
        rw [bayes]
        ring
      _ = pv v * ∑ k, T v k * B k v := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = (pv v) ^ 2 := by rw [hdiag]; ring
  exact constant_of_mean_second_moment ph (fun k ↦ B k v) (pv v)
    hph hnorm (hmean v) hsecond h

#print axioms constant_of_mean_second_moment
#print axioms return_conditional_constant_of_stationary_diagonal
end DataAugmentationResearch



namespace GibbsResearch

variable {K V H : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem visible_conditional_eq_of_pair_balance
    (pv : V → K) (hidden : V → H → K) (visible : H → V → K)
    (hpv : ∀ v, 0 < pv v) (hhidden : ∀ v h, 0 < hidden v h)
    (balance : ∀ v h u k,
      (pv v * hidden v h) * (hidden v k * visible k u) =
        (pv u * hidden u k) * (hidden u h * visible h v))
    (v : V) (h k : H) : visible k v = visible h v := by
  have hpos : 0 < pv v * hidden v h * hidden v k :=
    mul_pos (mul_pos (hpv v) (hhidden v h)) (hhidden v k)
  have hbal : (pv v * hidden v h * hidden v k) * visible k v =
      (pv v * hidden v h * hidden v k) * visible h v := by
    calc
      _ = (pv v * hidden v h) * (hidden v k * visible k v) := by ring
      _ = (pv v * hidden v k) * (hidden v h * visible h v) := balance v h v k
      _ = _ := by ring
  exact mul_left_cancel₀ (ne_of_gt hpos) hbal

end GibbsResearch

namespace GibbsResearch.FiniteTable

open scoped BigOperators

noncomputable section

variable {V H : Type*} [Fintype V] [Fintype H]

def rowMass (p : Matrix V H ℝ) (v : V) : ℝ :=
  ∑ h : H, p v h

def colMass (p : Matrix V H ℝ) (h : H) : ℝ :=
  ∑ v : V, p v h

def hiddenGiven (p : Matrix V H ℝ) (v : V) (k : H) : ℝ :=
  p v k / rowMass p v

def visibleGiven (p : Matrix V H ℝ) (k : H) (u : V) : ℝ :=
  p u k / colMass p k

/-- From `x`, draw `y.2` given `x.1`, then draw `y.1` given `y.2`. -/
def pairSweep (p : Matrix V H ℝ) : Matrix (V × H) (V × H) ℝ :=
  fun x y => hiddenGiven p x.1 y.2 * visibleGiven p y.2 y.1

/-- Entrywise detailed balance with respect to the joint table `p`. -/
def PairReversible (p : Matrix V H ℝ) (T : Matrix (V × H) (V × H) ℝ) : Prop :=
  ∀ x y : V × H, p x.1 x.2 * T x y = p y.1 y.2 * T y x

/-- Normalization alone rules out an empty Cartesian product. -/
theorem nonempty_pair_of_normalized (p : Matrix V H ℝ)
    (hnorm : (∑ v : V, ∑ h : H, p v h) = 1) : Nonempty (V × H) := by
  classical
  by_contra hn
  have hz (v : V) : (∑ h : H, p v h) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro h _
    exact (hn ⟨(v, h)⟩).elim
  have htotal : (∑ v : V, ∑ h : H, p v h) = 0 :=
    Finset.sum_eq_zero fun v _ => hz v
  exact zero_ne_one (htotal.symm.trans hnorm)

theorem pairSweep_reversible_iff_product (p : Matrix V H ℝ)
    (hp : ∀ v h, 0 < p v h)
    (hnorm : (∑ v : V, ∑ h : H, p v h) = 1) :
    PairReversible p (pairSweep p) ↔
      ∀ v h, p v h = rowMass p v * colMass p h := by
  classical
  obtain ⟨⟨v₀, h₀⟩⟩ := nonempty_pair_of_normalized p hnorm
  have hr (v : V) : 0 < rowMass p v := by
    unfold rowMass
    exact Finset.sum_pos (fun h _ => hp v h) ⟨h₀, Finset.mem_univ h₀⟩
  have hc (h : H) : 0 < colMass p h := by
    unfold colMass
    exact Finset.sum_pos (fun v _ => hp v h) ⟨v₀, Finset.mem_univ v₀⟩

  have hcols : (∑ k : H, colMass p k) = 1 := by
    calc
      (∑ k : H, colMass p k) = ∑ v : V, ∑ k : H, p v k := by
        unfold colMass
        rw [Finset.sum_comm]
      _ = 1 := hnorm

  have row_split (v : V) (h : H) :
      rowMass p v * hiddenGiven p v h = p v h := by
    calc
      rowMass p v * hiddenGiven p v h =
          (p v h / rowMass p v) * rowMass p v := mul_comm _ _
      _ = p v h := div_mul_cancel₀ _ (hr v).ne'
  have col_split (v : V) (k : H) :
      visibleGiven p k v * colMass p k = p v k :=
    div_mul_cancel₀ _ (hc k).ne'

  constructor
  · intro hrev
    have bal (v : V) (h : H) (u : V) (k : H) :
        (rowMass p v * hiddenGiven p v h) *
            (hiddenGiven p v k * visibleGiven p k u) =
        (rowMass p u * hiddenGiven p u k) *
            (hiddenGiven p u h * visibleGiven p h v) := by
      rw [row_split v h, row_split u k]
      exact hrev (v, h) (u, k)

    have same (v : V) (h k : H) : visibleGiven p k v = visibleGiven p h v :=
      GibbsResearch.visible_conditional_eq_of_pair_balance
        (rowMass p) (hiddenGiven p) (visibleGiven p)
        hr (fun a b => div_pos (hp a b) (hr a)) bal v h k

    intro v h
    -- Average the common conditional against the *normalized* hidden marginal.
    have avg : rowMass p v = visibleGiven p h v := by
      calc
        rowMass p v = ∑ k : H, visibleGiven p h v * colMass p k := by
          unfold rowMass
          refine Finset.sum_congr rfl ?_
          intro k _
          calc
            p v k = visibleGiven p k v * colMass p k := (col_split v k).symm
            _ = visibleGiven p h v * colMass p k := by rw [same v h k]
        _ = visibleGiven p h v * (∑ k : H, colMass p k) := by
          rw [← Finset.mul_sum]
        _ = visibleGiven p h v := by rw [hcols, mul_one]
    calc
      p v h = visibleGiven p h v * colMass p h := (col_split v h).symm
      _ = rowMass p v * colMass p h := by rw [avg]

  · intro hprod
    have hA (v : V) (k : H) : hiddenGiven p v k = colMass p k := by
      change p v k / rowMass p v = colMass p k
      apply (div_eq_iff (hr v).ne').2
      exact (hprod v k).trans (mul_comm _ _)
    have hB (k : H) (u : V) : visibleGiven p k u = rowMass p u := by
      change p u k / colMass p k = rowMass p u
      exact (div_eq_iff (hc k).ne').2 (hprod u k)

    -- In the product case every transition row is the joint law itself.
    have step (x y : V × H) : pairSweep p x y = p y.1 y.2 := by
      change hiddenGiven p x.1 y.2 * visibleGiven p y.2 y.1 = p y.1 y.2
      rw [hA x.1 y.2, hB y.2 y.1]
      exact (mul_comm _ _).trans (hprod y.1 y.2).symm
    intro x y
    rw [step x y, step y x]
    exact mul_comm _ _

end

end GibbsResearch.FiniteTable

#print axioms GibbsResearch.FiniteTable.pairSweep_reversible_iff_product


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
