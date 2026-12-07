The base case requires **`f 1 = g 1`**. Multiplicativity on coprime positive arguments does not force it: the zero function and the indicator of `1`, both valued in `ℕ`, are multiplicative and agree at every prime but disagree at `1`. The file proves an `↔` showing that agreement at `1` is exactly the missing condition; neither function needs to be normalized to `1`.

The insertion step uses `Nat.primeFactors_prod` to discharge the coprimality obligation: if the new prime divided the remaining product, it would belong to the remaining finset. The file uses the supplied APIs; I could not run Lean or external API queries in this interface.

```lean
import Mathlib

open scoped BigOperators

namespace SquarefreeBridge

/-- Multiplicativity is required only for positive, coprime natural inputs. -/
def PosCoprimeMul {α : Type*} [Mul α] (f : ℕ → α) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b →
    f (a * b) = f a * f b

variable {α : Type*} [Mul α] {f g : ℕ → α}

/-- Induct on a finset of distinct primes. The codomain needs only `Mul`:
we use the same product decomposition on both sides. -/
theorem eq_prime_product
    (h_one : f 1 = g 1)
    (h_prime : ∀ p : ℕ, p.Prime → f p = g p)
    (hf : PosCoprimeMul f) (hg : PosCoprimeMul g)
    (s : Finset ℕ) :
    (∀ q ∈ s, Nat.Prime q) →
      f (∏ q ∈ s, q) = g (∏ q ∈ s, q) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro _
      simpa only [Finset.prod_empty] using h_one
  | @insert p s hps ih =>
      intro hall
      have hp : p.Prime := hall p (Finset.mem_insert_self p s)
      have hs : ∀ q ∈ s, Nat.Prime q :=
        fun q hq => hall q (Finset.mem_insert_of_mem hq)
      have hpos : 0 < ∏ q ∈ s, q :=
        Finset.prod_pos fun q hq => (hs q hq).pos
      have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
        apply hp.coprime_iff_not_dvd.mpr
        intro hd
        have hm : p ∈ (∏ q ∈ s, q).primeFactors :=
          (Nat.mem_primeFactors_of_ne_zero (ne_of_gt hpos)).2 ⟨hp, hd⟩
        rw [Nat.primeFactors_prod hs] at hm
        exact hps hm
      rw [Finset.prod_insert hps, hf p _ hp.pos hpos hcop,
        hg p _ hp.pos hpos hcop, h_prime p hp, ih hs]

/-- A squarefree natural is the product of its finset of prime factors.
No separate positivity premise is needed because `hsq.ne_zero` supplies it. -/
theorem eq_on_squarefree
    (h_one : f 1 = g 1)
    (h_prime : ∀ p : ℕ, p.Prime → f p = g p)
    (hf : PosCoprimeMul f) (hg : PosCoprimeMul g)
    {m : ℕ} (hsq : Squarefree m) : f m = g m := by
  have hs : ∀ p ∈ m.primeFactors, Nat.Prime p := by
    intro p hp
    exact ((Nat.mem_primeFactors_of_ne_zero hsq.ne_zero).1 hp).1
  simpa only [Nat.prod_primeFactors_of_squarefree hsq] using
    (eq_prime_product h_one h_prime hf hg m.primeFactors hs)

/-- With the prime and multiplicativity hypotheses fixed, agreement at `1`
is necessary and sufficient for agreement at all positive squarefree inputs. -/
theorem eq_on_pos_squarefree_iff
    (h_prime : ∀ p : ℕ, p.Prime → f p = g p)
    (hf : PosCoprimeMul f) (hg : PosCoprimeMul g) :
    (∀ m : ℕ, 0 < m → Squarefree m → f m = g m) ↔ f 1 = g 1 := by
  constructor
  · intro h
    exact h 1 Nat.zero_lt_one squarefree_one
  · intro h_one m _ hsq
    exact eq_on_squarefree h_one h_prime hf hg hsq

/-- Any proposed upper bound on the squarefree naturals is exceeded by a prime. -/
theorem infinite_squarefree : (Set.ofPred (Squarefree : ℕ → Prop)).Infinite := by
  intro hfin
  obtain ⟨b, hb⟩ := hfin.bddAbove
  obtain ⟨p, hbp, hp⟩ := Nat.exists_infinite_primes (b + 1)
  have hmem : p ∈ Set.ofPred (Squarefree : ℕ → Prop) := hp.squarefree
  have hpb : p ≤ b := hb hmem
  omega

theorem nth_squarefree_spec (k : ℕ) :
    0 < Nat.nth (Squarefree : ℕ → Prop) k ∧
      Squarefree (Nat.nth (Squarefree : ℕ → Prop) k) := by
  have hs := Nat.nth_mem_of_infinite infinite_squarefree k
  exact ⟨Nat.pos_of_ne_zero hs.ne_zero, hs⟩

/-- For `n ≥ 1`, `n - 1` converts the one-based index to the index of `Nat.nth`.
The equality also holds at `n = 0` because natural subtraction truncates. -/
theorem eq_nth_squarefree
    (h_one : f 1 = g 1)
    (h_prime : ∀ p : ℕ, p.Prime → f p = g p)
    (hf : PosCoprimeMul f) (hg : PosCoprimeMul g)
    (n : ℕ) :
    f (Nat.nth (Squarefree : ℕ → Prop) (n - 1)) =
      g (Nat.nth (Squarefree : ℕ → Prop) (n - 1)) := by
  obtain ⟨hpos, hsq⟩ := nth_squarefree_spec (n - 1)
  exact (eq_on_pos_squarefree_iff h_prime hf hg).2 h_one _ hpos hsq

end SquarefreeBridge
```