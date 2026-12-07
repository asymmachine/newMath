import Mathlib.Tactic

open Filter
open scoped Topology

namespace RegularizationDiagonal

def prefixBound (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => a 0
  | n + 1 => max (prefixBound a n) (a (n + 1))

theorem prefixBound_ge (a : ℕ → ℕ) (n : ℕ) :
    ∀ i, i ≤ n → a i ≤ prefixBound a n := by
  induction n with
  | zero =>
      intro i hi
      have h : i = 0 := by omega
      subst i
      exact le_rfl
  | succ n ih =>
      intro i hi
      by_cases h : i ≤ n
      · exact (ih i h).trans (le_max_left _ _)
      · have he : i = n + 1 := by omega
        subst i
        exact le_max_right _ _

/-- `u n` bounds the outer thresholds; `v n d` bounds the inner
thresholds at stage `n` for rows through `d`. -/
def ladder (u : ℕ → ℕ) (v : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => u 0
  | n + 1 =>
      let d := ladder u v n
      max (d + 1) (max (u (n + 1)) (v n d))

theorem ladder_spec (u : ℕ → ℕ) (v : ℕ → ℕ → ℕ) :
    StrictMono (ladder u v) ∧
    (∀ n, u n ≤ ladder u v n) ∧
    (∀ n, v n (ladder u v n) ≤ ladder u v (n + 1)) := by
  refine ⟨strictMono_nat_of_lt_succ ?_, ?_, ?_⟩
  · intro n
    exact (Nat.lt_succ_self (ladder u v n)).trans_le (le_max_left _ _)
  · intro n
    cases n with
    | zero => exact le_rfl
    | succ n =>
        exact (le_max_left (u (n + 1)) (v n (ladder u v n))).trans
          (le_max_right _ _)
  · intro n
    exact (le_max_right (u (n + 1)) (v n (ladder u v n))).trans
      (le_max_right _ _)

/-- Finite-prefix selection for iterated tails, not product-filter tails. -/
theorem staircase
    (A : ℕ → ℕ → ℕ → Prop) (B : ℕ → ℕ → ℕ → ℕ → Prop)
    (hA : ∀ n i, ∃ d : ℕ, ∀ r ≥ d, A n i r)
    (hB : ∀ n i r, ∃ d : ℕ, ∀ s ≥ d, B n i r s) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      (∀ n i, i ≤ n → ∀ r ≥ k n, A n i r) ∧
      (∀ n i, i ≤ n → ∀ r ≤ k n, ∀ s ≥ k (n + 1), B n i r s) := by
  classical
  let a : ℕ → ℕ → ℕ := fun n i => Nat.find (hA n i)
  let b : ℕ → ℕ → ℕ → ℕ := fun n i r => Nat.find (hB n i r)
  let u : ℕ → ℕ := fun n => prefixBound (a n) n
  let v : ℕ → ℕ → ℕ := fun n d =>
    prefixBound (fun r => prefixBound (fun i => b n i r) n) d
  obtain ⟨hm, hu, hv⟩ := ladder_spec u v
  refine ⟨ladder u v, hm, ?_, ?_⟩
  · intro n i hi r hr
    have h₁ : a n i ≤ u n := prefixBound_ge (a n) n i hi
    have H : ∀ m ≥ a n i, A n i m := Nat.find_spec (hA n i)
    exact H r (h₁.trans ((hu n).trans hr))
  · intro n i hi r hr s hs
    have h₁ : b n i r ≤ prefixBound (fun j => b n j r) n :=
      prefixBound_ge _ n i hi
    have h₂ : prefixBound (fun j => b n j r) n ≤ v n (ladder u v n) :=
      prefixBound_ge (fun t => prefixBound (fun j => b n j t) n)
        (ladder u v n) r hr
    have H : ∀ m ≥ b n i r, B n i r m := Nat.find_spec (hB n i r)
    exact H s (h₁.trans (h₂.trans ((hv n).trans hs)))

def eps (t : ℕ → ℕ → ℝ) (n i : ℕ) : ℝ :=
  min (t n i) (1 / (2 : ℝ) ^ (n + 1))

private theorem realTail {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    {e : ℝ} (he : 0 < e) : ∃ d : ℕ, ∀ m ≥ d, f m < e := by
  have h : ∀ᶠ m in atTop, f m < e := hf.eventually (gt_mem_nhds he)
  exact eventually_atTop.1 h

theorem halfScales
    (a : ℕ → ℕ → ℝ) (b : ℕ → ℕ → ℕ → ℝ) (t : ℕ → ℕ → ℝ)
    (ha : ∀ i, Tendsto (a i) atTop (𝓝 0))
    (hb : ∀ i r, Tendsto (b i r) atTop (𝓝 0))
    (ht : ∀ n i, 0 < t n i) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      (∀ n i, i ≤ n → ∀ r ≥ k n, a i r < eps t n i / 2) ∧
      (∀ n i, i ≤ n → ∀ r ≤ k n, ∀ s ≥ k (n + 1),
        b i r s < eps t n i / 2) := by
  have he (n i : ℕ) : 0 < eps t n i / 2 := by
    have h : 0 < eps t n i := by
      unfold eps
      exact lt_min (ht n i) (by positivity)
    exact div_pos h (by norm_num)
  exact staircase
    (fun n i r => a i r < eps t n i / 2)
    (fun n i r s => b i r s < eps t n i / 2)
    (fun n i => realTail (ha i) (he n i))
    (fun n i r => realTail (hb i r) (he n i))

theorem lagged
    (a : ℕ → ℕ → ℝ) (b : ℕ → ℕ → ℕ → ℝ) (t : ℕ → ℕ → ℝ)
    (ha : ∀ i, Tendsto (a i) atTop (𝓝 0))
    (hb : ∀ i r, Tendsto (b i r) atTop (𝓝 0))
    (ht : ∀ n i, 0 < t n i) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ n i, i ≤ n → ∀ s ≥ k (n + 1),
        a i (k n) + b i (k n) s < eps t n i := by
  obtain ⟨k, hm, hA, hB⟩ := halfScales a b t ha hb ht
  refine ⟨k, hm, ?_⟩
  intro n i hi s hs
  have h₁ := hA n i hi (k n) le_rfl
  have h₂ := hB n i hi (k n) le_rfl s hs
  linarith only [h₁, h₂]

/-- Independent one-parameter majorants give a whole rectangle,
in particular the literal same-index diagonal. -/
theorem commonTail
    (a b t : ℕ → ℕ → ℝ)
    (ha : ∀ i, Tendsto (a i) atTop (𝓝 0))
    (hb : ∀ i, Tendsto (b i) atTop (𝓝 0))
    (ht : ∀ n i, 0 < t n i) :
    ∃ K : ℕ → ℕ, StrictMono K ∧
      ∀ n i, i ≤ n → ∀ r ≥ K n, ∀ s ≥ K n,
        a i r + b i s < eps t n i := by
  obtain ⟨k, hm, hA, hB⟩ :=
    halfScales a (fun i _ s => b i s) t ha (fun i _ => hb i) ht
  refine ⟨fun n => k (n + 1), ?_, ?_⟩
  · intro x y hxy
    exact hm (Nat.succ_lt_succ hxy)
  · intro n i hi r hr s hs
    have h₁ := hA n i hi r ((hm.monotone (Nat.le_succ n)).trans hr)
    have h₂ : b i s < eps t n i / 2 := hB n i hi 0 (Nat.zero_le _) s hs
    linarith only [h₁, h₂]

end RegularizationDiagonal
