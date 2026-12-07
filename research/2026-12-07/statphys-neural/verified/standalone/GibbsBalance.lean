import Mathlib.Tactic

/- A standalone algebraic lemma used by the finite positive Gibbs-sweep argument.
   It assumes the exact detailed-balance identity, not reversibility of a projection. -/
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


variable [Fintype H]

/-- A finite, strictly positive Gibbs disintegration has a reversible systematic pair sweep
exactly when its joint masses are the product of its marginals. -/
theorem pair_balance_iff_joint_product
    (pv : V → K) (ph : H → K) (hidden : V → H → K) (visible : H → V → K)
    (hpv : ∀ v, 0 < pv v) (hph : ∀ h, 0 < ph h)
    (hhidden : ∀ v h, 0 < hidden v h)
    (hphsum : ∑ h, ph h = 1) (hhsum : ∀ v, ∑ h, hidden v h = 1)
    (bayes : ∀ v h, pv v * hidden v h = ph h * visible h v) :
    (∀ v h u k, (pv v * hidden v h) * (hidden v k * visible k u) =
      (pv u * hidden u k) * (hidden u h * visible h v)) ↔
    ∀ v h, pv v * hidden v h = pv v * ph h := by
  constructor
  · intro balance
    have hc (v : V) (h k : H) : visible k v = visible h v :=
      visible_conditional_eq_of_pair_balance pv hidden visible hpv hhidden balance v h k
    have hmarg (v : V) : pv v = ∑ k, ph k * visible k v := by
      calc
        pv v = pv v * ∑ k, hidden v k := by rw [hhsum, mul_one]
        _ = ∑ k, pv v * hidden v k := Finset.mul_sum _ _ _
        _ = _ := Finset.sum_congr rfl fun k _ ↦ bayes v k
    have hv (v : V) (h : H) : visible h v = pv v := by
      calc
        visible h v = (∑ k, ph k) * visible h v := by rw [hphsum, one_mul]
        _ = ∑ k, ph k * visible h v := Finset.sum_mul _ _ _
        _ = ∑ k, ph k * visible k v :=
          Finset.sum_congr rfl fun k _ ↦ congrArg (ph k * ·) (hc v h k).symm
        _ = pv v := (hmarg v).symm
    intro v h
    rw [bayes, hv]
    ring
  · intro hprod
    have hh (v : V) (h : H) : hidden v h = ph h :=
      mul_left_cancel₀ (ne_of_gt (hpv v)) (hprod v h)
    have hv (h : H) (v : V) : visible h v = pv v := by
      apply mul_left_cancel₀ (ne_of_gt (hph h))
      calc
        ph h * visible h v = pv v * hidden v h := (bayes v h).symm
        _ = pv v * ph h := hprod v h
        _ = ph h * pv v := mul_comm _ _
    intro v h u k
    rw [hh, hh, hh, hh, hv, hv]
    ring

#print axioms visible_conditional_eq_of_pair_balance
#print axioms pair_balance_iff_joint_product
end GibbsResearch
