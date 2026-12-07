`GibbsResearch.FiniteTable.pairSweep_reversible_iff_product` below uses detailed balance on **pairs**, with the row of the transition matrix indexed by the old pair. Its entry formula is the finite-table analogue of `TauCeti.RestrictedBoltzmannMachine.visibleUpdate_comp_hiddenUpdate_singleton` in the supplied diff. It does not use `TauCeti.RestrictedBoltzmannMachine.isReversible_visibleChain`, which concerns the projected chain.

This is candidate code targeting Mathlib v4.33.1, not a compilation claim. To make it a single file, the first namespace block reproduces the supplied cancellation lemma. When using `import GibbsBalance`, omit that block; the rest uses only the lemma's statement.

```lean
import Mathlib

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
```

**Proof.** Write \(r_v=\sum_h p_{vh}\) and \(c_h=\sum_v p_{vh}\). If either type is empty, the iterated sum of \(p\) is zero, contradicting normalization. Thus every marginal is a nonempty sum of positive entries. Set
\[
A_{vk}=p_{vk}/r_v,\qquad B_{ku}=p_{uk}/c_k .
\]
Both denominators are positive. The hidden-first sweep has entry \(S_{(v,h),(u,k)}=A_{vk}B_{ku}\): the intermediate pair must be \((v,k)\). This is a probability matrix since its entries are positive and its row sum is
\[
\sum_k A_{vk}\sum_u B_{ku}
=\sum_k A_{vk}\frac{c_k}{c_k}
=\frac{r_v}{r_v}=1 .
\]

Suppose \(S\) satisfies pair detailed balance. Using \(p_{vh}=r_vA_{vh}\), balance between \((v,h)\) and \((v,k)\) gives
\[
(r_v A_{vh} A_{vk})B_{kv}=(r_v A_{vk} A_{vh})B_{hv}.
\]
The two parenthesized factors are equal and strictly positive, so \(B_{kv}=B_{hv}\). This is exactly the cancellation in `GibbsResearch.visible_conditional_eq_of_pair_balance`. To identify the common value, fix \(v,h\) and sum over \(k\):
\[
r_v=\sum_k p_{vk}
   =\sum_k B_{kv}c_k
   =B_{hv}\sum_k c_k
   =B_{hv}.
\]
The last equality uses \(\sum_k c_k=\sum_k\sum_u p_{uk}=\sum_u\sum_k p_{uk}=1\). Hence \(p_{vh}=B_{hv}c_h=r_vc_h\).

Conversely, if \(p_{vh}=r_vc_h\), division by the positive marginals gives \(A_{vk}=c_k\) and \(B_{ku}=r_u\). Thus \(S_{(v,h),(u,k)}=c_kr_u=p_{uk}\), so the forward flux is \(p_{vh}p_{uk}\) and the reverse flux is \(p_{uk}p_{vh}\).

**Why strict positivity matters.** Positive *marginals* alone do not suffice. On \(V=H=\{0,1\}\), take \(p_{00}=p_{11}=1/2\) and \(p_{01}=p_{10}=0\). All conditionals are defined, and the sweep sends \((v,h)\) deterministically to \((v,v)\). Each positive-mass state stays fixed, so all fluxes between distinct states vanish and detailed balance holds. Yet \(p_{00}=1/2\ne r_0c_0=1/4\). This is precisely the case in which the common factor in the cancellation can vanish.