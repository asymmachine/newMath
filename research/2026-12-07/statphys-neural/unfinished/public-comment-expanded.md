Independent mathematical cross-check of head `f539a4211440167da2d808b6541fde8dd31a24b6`, contributed by @Woomou using Codex and `gpt-6.2-astra` as research tools.

I independently enumerated 64 one-visible/one-hidden machines and all 81 two-visible/two-hidden coupling-factor matrices with factors in `{1/2, 1, 2}`, using exact rational arithmetic and unequal positive bias factors. This includes opposing-sign hidden couplings. Every case satisfied joint invariance and visible-chain reversibility; the full pair sweep was reversible exactly when every weight vanished. These are finite cross-checks, not a Lean proof or compilation result.

The source's nonreversibility argument also rules out cancellation generally: detailed balance between `(v, 0)` and `(v, e_i)` for **every** visible configuration cancels a strictly positive finite common factor, forcing equality of the two conditional visible laws. Evaluating the `j`-coordinate event then isolates `σ(b_j + W_ij) = σ(b_j)`, so neither other rows nor other columns can compensate for a nonzero `W_ij`. Empty index types do not create a counterexample: their configuration spaces are singletons, and there is no witness for the nonzero-weight hypothesis.

A useful optional follow-up is the sharp iff criterion: the pair sweep is reversible iff all weight coordinates vanish, with arbitrary biases allowed. The converse is that both conditionals become input-independent and one sweep samples the product joint law. This is not a prerequisite for this PR.

No blocking mathematical issue found in this cross-check. I have **not** run the Lean compiler, and this comment is not a formal approval or a claim of kernel acceptance.


**Checked standalone proof artifact:** I subsequently compiled the following general cancellation lemma **and sharp iff theorem** with Lean4.33.1 and Mathlibv4.33.1 (`0df444a360eaa60ab8c11dca51a86af692955474`). For a normalized finite strictly positive Gibbs disintegration, `pair_balance_iff_joint_product` proves that pair-sweep detailed balance is equivalent to joint masses being product marginals. Its axiom audit reports only `propext`, `Classical.choice`, and `Quot.sound`. This is independent of Tau Ceti and does not claim that this PR was compiled.

```lean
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

```



Additional checked refinement (reviewed follow-up head `ab62fe28e305f87032967bca1c0b625627a8df04`, including the visible-layer projection and field-shift changes): for **arbitrary positive 2x2 joint weights** `(a,b;c,d)`, the visible chain has exact second eigenvalue `(ad-bc)^2/((a+b)(c+d)(a+c)(b+d))`. This lies in `[0,1)`, vanishes iff `ad=bc`, and its signed zero-mass rows evolve exactly by its nth power. The following standalone source, including stationary marginal and all n, compiled on Lean4.33.1 / mathlib `0df444a360eaa60ab8c11dca51a86af692955474`; printed axioms are only `propext`, `Classical.choice`, `Quot.sound`. This is a finite-field algebra refinement, not a full build of this PR.

<details><summary>Complete kernel-checked parametric 2x2 source</summary>

```lean
import Mathlib.Tactic

namespace BinaryGibbs

theorem visible_gap {K : Type*} [Field K] {a b c d : K}
    (hr0 : a + b ≠ 0) (hr1 : c + d ≠ 0)
    (hs0 : a + c ≠ 0) (hs1 : b + d ≠ 0) :
    (a / (a + b) * (a / (a + c)) +
     b / (a + b) * (b / (b + d))) -
    (c / (c + d) * (a / (a + c)) +
     d / (c + d) * (b / (b + d))) =
    (a * d - b * c)^2 /
      ((a + b) * (c + d) * (a + c) * (b + d)) := by
  field_simp [hr0, hr1, hs0, hs1] <;> ring

theorem denom_pos {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {a b c d : K}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    0 < (a + b) * (c + d) * (a + c) * (b + d) := by
  exact mul_pos
    (mul_pos (mul_pos (add_pos ha hb) (add_pos hc hd)) (add_pos ha hc))
    (add_pos hb hd)

abbrev Row (K : Type*) := K × K
abbrev Mat (K : Type*) := Row K × Row K

def kernel {K : Type*} [Field K] (a b c d : K) : Mat K :=
  ((a / (a+b) * (a / (a+c)) + b / (a+b) * (b / (b+d)),
    a / (a+b) * (c / (a+c)) + b / (a+b) * (d / (b+d))),
   (c / (c+d) * (a / (a+c)) + d / (c+d) * (b / (b+d)),
    c / (c+d) * (c / (a+c)) + d / (c+d) * (d / (b+d))))

def rate {K : Type*} [Field K] (a b c d : K) : K :=
  (a*d-b*c)^2 / ((a+b)*(c+d)*(a+c)*(b+d))

def act {K : Type*} [Field K] (u : Row K) (M : Mat K) : Row K :=
  (u.1*M.1.1 + u.2*M.2.1, u.1*M.1.2 + u.2*M.2.2)

section Field
variable {K : Type*} [Field K] {a b c d : K}
  (hr0 : a+b ≠ 0) (hr1 : c+d ≠ 0) (hs0 : a+c ≠ 0) (hs1 : b+d ≠ 0)

include hr0 hs0 hs1 in
theorem row_zero_sum_one : (kernel a b c d).1.1 + (kernel a b c d).1.2 = 1 := by
  unfold kernel
  dsimp only
  field_simp [hr0, hs0, hs1] <;> ring

include hr1 hs0 hs1 in
theorem row_one_sum_one : (kernel a b c d).2.1 + (kernel a b c d).2.2 = 1 := by
  unfold kernel
  dsimp only
  field_simp [hr1, hs0, hs1] <;> ring

include hr0 hr1 hs0 hs1 in
theorem signed_step (s : K) : act (s,-s) (kernel a b c d) =
    (rate a b c d * s, -(rate a b c d * s)) := by
  apply Prod.ext <;> dsimp [act, kernel, rate] <;>
    field_simp [hr0,hr1,hs0,hs1] <;> ring

def iterate {K : Type*} [Field K] (M : Mat K) : ℕ → Row K → Row K
  | 0, u => u
  | n+1, u => act (iterate M n u) M

include hr0 hr1 hs0 hs1 in
theorem signed_iterate (n : ℕ) (s : K) :
    iterate (kernel a b c d) n (s,-s) =
      ((rate a b c d)^n*s, -((rate a b c d)^n*s)) := by
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
    simp only [iterate, ih]
    rw [signed_step hr0 hr1 hs0 hs1]
    congr 1 <;> ring

include hr0 hr1 hs0 hs1 in
theorem stationary (hz : a+b+c+d ≠ 0) :
    act ((a+b)/(a+b+c+d), (c+d)/(a+b+c+d)) (kernel a b c d) =
      ((a+b)/(a+b+c+d), (c+d)/(a+b+c+d)) := by
  apply Prod.ext <;> dsimp [act, kernel] <;>
    field_simp [hr0,hr1,hs0,hs1,hz] <;> ring

end Field

section Ordered
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {a b c d : K} (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)

include ha hb hc hd

theorem rate_nonneg : 0 ≤ rate a b c d :=
  div_nonneg (sq_nonneg _) (denom_pos ha hb hc hd).le

theorem rate_lt_one : rate a b c d < 1 := by
  have h01 : 0 < (kernel a b c d).1.2 := by
    exact add_pos (mul_pos (div_pos ha (add_pos ha hb)) (div_pos hc (add_pos ha hc)))
      (mul_pos (div_pos hb (add_pos ha hb)) (div_pos hd (add_pos hb hd)))
  have h10 : 0 < (kernel a b c d).2.1 := by
    exact add_pos (mul_pos (div_pos hc (add_pos hc hd)) (div_pos ha (add_pos ha hc)))
      (mul_pos (div_pos hd (add_pos hc hd)) (div_pos hb (add_pos hb hd)))
  have hrow := row_zero_sum_one (add_pos ha hb).ne' (add_pos ha hc).ne' (add_pos hb hd).ne'
  have hgap : (kernel a b c d).1.1 - (kernel a b c d).2.1 = rate a b c d :=
    visible_gap (add_pos ha hb).ne' (add_pos hc hd).ne' (add_pos ha hc).ne' (add_pos hb hd).ne'
  linarith

theorem rate_eq_zero_iff : rate a b c d = 0 ↔ a*d=b*c := by
  have hden := (denom_pos ha hb hc hd).ne'
  constructor
  · intro h
    have he : rate a b c d * ((a+b)*(c+d)*(a+c)*(b+d)) = (a*d-b*c)^2 :=
      div_mul_cancel₀ _ hden
    rw [h, zero_mul] at he
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp he.symm)
  · intro h
    simp [rate, h]

end Ordered
#print axioms signed_iterate
#print axioms stationary
#print axioms visible_gap
#print axioms signed_step
#print axioms rate_lt_one
#print axioms rate_eq_zero_iff
end BinaryGibbs

```
</details>
