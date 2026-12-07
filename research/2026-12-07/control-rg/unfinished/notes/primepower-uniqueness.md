```lean
import Mathlib

theorem eq_on_pos_of_eq_on_prime_powers
    {M : Type*} [CommMonoid M] (f g : ℕ → M)
    (hf : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b →
      f (a * b) = f a * f b)
    (hg : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b →
      g (a * b) = g a * g b)
    (h1 : f 1 = g 1)
    (hpow : ∀ p r : ℕ, Nat.Prime p → 0 < r → f (p ^ r) = g (p ^ r)) :
    ∀ n : ℕ, 0 < n → f n = g n := by
  intro n
  refine Nat.recOnPosPrimePosCoprime
    (motive := fun k => 0 < k → f k = g k) ?_ ?_ ?_ ?_ n
  · intro p r hp hr _
    exact hpow p r hp hr
  · intro h
    exact (Nat.lt_irrefl 0 h).elim
  · intro _
    exact h1
  · intro a b ha hb hab iha ihb _
    have ha' : 0 < a := lt_trans Nat.zero_lt_one ha
    have hb' : 0 < b := lt_trans Nat.zero_lt_one hb
    calc
      f (a * b) = f a * f b := hf a b ha' hb' hab
      _ = g a * g b := by rw [iha ha', ihb hb']
      _ = g (a * b) := (hg a b ha' hb' hab).symm
```