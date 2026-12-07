import Mathlib.Tactic

open scoped BigOperators

namespace Woomou

private theorem orderedCollision {B : Type*} [Fintype B]
    (f : Fin (Fintype.card B + 1) → B) :
    ∃ i j, i < j ∧ f i = f j := by
  classical
  by_contra hn
  have hinj : Function.Injective f := by
    intro i j e
    rcases lt_trichotomy i j with h | h | h
    · exact (hn ⟨i, j, h, e⟩).elim
    · exact h
    · exact (hn ⟨j, i, h, e.symm⟩).elim
  have hc : Fintype.card B + 1 ≤ Fintype.card B := by
    simpa only [Fintype.card_fin] using
      (Fintype.card_le_of_injective f hinj)
  omega

/-- Equal length-`d` windows determine the next symbol. Only windows
occurring in `u` need satisfy this condition. -/
theorem finiteWindow {A : Type*} [Fintype A]
    (u : ℕ → A) (d : ℕ)
    (step : ∀ i j : ℕ,
      (∀ r : ℕ, r < d → u (i + r) = u (j + r)) →
      u (i + d) = u (j + d)) :
    ∃ s p : ℕ, 0 < p ∧ s + p ≤ (Fintype.card A) ^ d ∧
      ∀ t : ℕ, u (s + t + p) = u (s + t) := by
  classical
  let W := Fin d → A
  let win : Fin (Fintype.card W + 1) → W :=
    fun i r => u (i.val + r.val)
  obtain ⟨i, j, hij, hw⟩ := orderedCollision win

  have pref (r : ℕ) (hr : r < d) :
      u (i.val + r) = u (j.val + r) :=
    congrFun hw (⟨r, hr⟩ : Fin d)

  have agree (t : ℕ) : u (i.val + t) = u (j.val + t) := by
    induction t using Nat.strongRecOn
    rename_i t ih
    by_cases ht : t < d
    · exact pref t ht
    · have hcut : t - d + d = t := by omega
      have hs := step (i.val + (t - d)) (j.val + (t - d)) (by
        intro r hr
        have hsmall : t - d + r < t := by omega
        simpa only [Nat.add_assoc] using ih (t - d + r) hsmall)
      simpa only [Nat.add_assoc, hcut] using hs

  have hij' : i.val < j.val := hij
  have hj : j.val ≤ Fintype.card W := Nat.le_of_lt_succ j.isLt
  have hsize : Fintype.card W = (Fintype.card A) ^ d := by
    simp [W, Fintype.card_fun]

  refine ⟨i.val, j.val - i.val, by omega, by omega, ?_⟩
  intro t
  have e : i.val + t + (j.val - i.val) = j.val + t := by omega
  rw [e]
  exact (agree t).symm

/-- A finite alphabet injectively labelled in an integral domain.
`rhs` is allowed to be any constant. The witness `d` is the highest
offset with a nonzero coefficient, not necessarily the maximum of `S`. -/
theorem recurrenceOnAlphabet {A : Type*} {R : Type*}
    [Fintype A] [CommRing R] [IsDomain R]
    (u : ℕ → A) (v : A → R) (hv : Function.Injective v)
    (S : Finset ℕ) (c : ℕ → R) (rhs : R)
    (hnz : ∃ r ∈ S, c r ≠ 0)
    (hrec : ∀ k : ℕ, (∑ r ∈ S, c r * v (u (k + r))) = rhs) :
    ∃ d ∈ S, c d ≠ 0 ∧ (∀ r ∈ S, c r ≠ 0 → r ≤ d) ∧
      ∃ s p : ℕ, 0 < p ∧ s + p ≤ (Fintype.card A) ^ d ∧
        ∀ t : ℕ, u (s + t + p) = u (s + t) := by
  classical
  let T : Finset ℕ := S.filter (fun r => c r ≠ 0)
  have hT : T.Nonempty := by
    obtain ⟨r, hr, hc⟩ := hnz
    exact ⟨r, Finset.mem_filter.mpr ⟨hr, hc⟩⟩
  let d := T.max' hT
  have hdT : d ∈ T := Finset.max'_mem T hT
  have hd : d ∈ S ∧ c d ≠ 0 := Finset.mem_filter.mp hdT
  have top (r : ℕ) (hr : r ∈ S) (hc : c r ≠ 0) : r ≤ d := by
    have hm : r ∈ T := Finset.mem_filter.mpr ⟨hr, hc⟩
    exact Finset.le_max' T r hm

  refine ⟨d, hd.1, hd.2, top, ?_⟩
  apply finiteWindow u d
  intro i j hwin
  let g : ℕ → R := fun r =>
    c r * (v (u (i + r)) - v (u (j + r)))

  have hsum : (∑ r ∈ S, g r) = 0 := by
    simp only [g, mul_sub, Finset.sum_sub_distrib, hrec, sub_self]
  have hone : (∑ r ∈ S, g r) = g d := by
    apply Finset.sum_eq_single
    · intro r hr hrd
      by_cases hc : c r = 0
      · simp [g, hc]
      · have hlt : r < d := lt_of_le_of_ne (top r hr hc) hrd
        simp [g, hwin r hlt]
    · intro hnot
      exact (hnot hd.1).elim

  have hprod : c d * (v (u (i + d)) - v (u (j + d))) = 0 :=
    hone.symm.trans hsum
  rcases mul_eq_zero.mp hprod with hc | he
  · exact (hd.2 hc).elim
  · exact hv (sub_eq_zero.mp he)

/-- Bounded integer sequence, rational coefficients, recurrence valid
only from `N` onwards. Set `rhs := 0` for a homogeneous recurrence. -/
theorem boundedInt_eventuallyPeriodic
    (a : ℕ → ℤ) (N : ℕ) (lo hi : ℤ)
    (S : Finset ℕ) (c : ℕ → ℚ) (rhs : ℚ)
    (hb : ∀ k : ℕ, N ≤ k → lo ≤ a k ∧ a k ≤ hi)
    (hnz : ∃ r ∈ S, c r ≠ 0)
    (hrec : ∀ k : ℕ, N ≤ k →
      (∑ r ∈ S, c r * (a (k + r) : ℚ)) = rhs) :
    ∃ d ∈ S, c d ≠ 0 ∧ (∀ r ∈ S, c r ≠ 0 → r ≤ d) ∧
      ∃ M p : ℕ, N ≤ M ∧ 0 < p ∧
        M + p ≤ N + (Finset.Icc lo hi).card ^ d ∧
        ∀ k : ℕ, M ≤ k → a (k + p) = a k := by
  classical
  let A : Finset ℤ := Finset.Icc lo hi
  let u : ℕ → ↥A := fun t =>
    ⟨a (N + t), Finset.mem_Icc.mpr (hb (N + t) (by omega))⟩
  let v : ↥A → ℚ := fun x => (x.val : ℚ)
  have hv : Function.Injective v := by
    intro x y h
    apply Subtype.ext
    change (x.val : ℚ) = (y.val : ℚ) at h
    exact_mod_cast h
  have hu (k : ℕ) :
      (∑ r ∈ S, c r * v (u (k + r))) = rhs := by
    simpa only [u, v, Nat.add_assoc] using hrec (N + k) (by omega)

  obtain ⟨d, hd, hc, htop, s, p, hp, hsp, htail⟩ :=
    recurrenceOnAlphabet u v hv S c rhs hnz hu
  have hs : s + p ≤ (Finset.Icc lo hi).card ^ d := by
    simpa only [Fintype.card_coe, A] using hsp

  refine ⟨d, hd, hc, htop, N + s, p, by omega, hp, by omega, ?_⟩
  intro k hk
  have he (t : ℕ) : a (N + s + t + p) = a (N + s + t) := by
    simpa only [u, Nat.add_assoc] using
      congrArg (fun x : ↥A => x.val) (htail t)
  have idx : N + s + (k - (N + s)) = k := by omega
  simpa only [idx] using he (k - (N + s))

end Woomou

#print axioms Woomou.boundedInt_eventuallyPeriodic
