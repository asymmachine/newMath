The key is to strengthen the finset induction invariant: the product is squarefree **and** `f` and `g` agree there. In the insert case, `Nat.primeFactors_prod` gives the nondivisibility proof, and `Nat.squarefree_mul` certifies the new product *before* either multiplication law is used.

The core proof needs only `[Mul α]` and the restricted prime-step law on **both** functions. `eq_on_squarefree` specializes this to the requested hypotheses, and `eq_nth_squarefree` recovers the original indexed target. I used the supplied mathlib declarations; I did not have a Lean runner or external API access to check the file independently.

```lean
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic

open scoped BigOperators

namespace SquarefreeBridge

def PosCoprimeMul {α : Type*} [Mul α] (f : ℕ → α) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b →
    f (a * b) = f a * f b

/-- No equation is required when the product is nonsquarefree. -/
def SqPrimeStep {α : Type*} [Mul α] (f : ℕ → α) : Prop :=
  ∀ p m : ℕ, p.Prime → 0 < m → (¬ p ∣ m) → Squarefree (p * m) →
    f (p * m) = f p * f m

variable {α : Type*} [Mul α] {f g : ℕ → α}

theorem sqPrimeStep_of_posCoprimeMul (hg : PosCoprimeMul g) :
    SqPrimeStep g := by
  intro p m hp hm hnd _
  exact hg p m hp.pos hm (hp.coprime_iff_not_dvd.mpr hnd)

/-- Carry squarefreeness along with agreement so that the insert step can
invoke the restricted equation at the new product. -/
theorem prime_product_spec
    (h_one : f 1 = g 1)
    (h_prime : ∀ p : ℕ, p.Prime → f p = g p)
    (hf : SqPrimeStep f) (hg : SqPrimeStep g)
    (s : Finset ℕ) :
    (∀ q ∈ s, Nat.Prime q) →
      Squarefree (∏ q ∈ s, q) ∧
        f (∏ q ∈ s, q) = g (∏ q ∈ s, q) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro _
      simpa only [Finset.prod_empty] using
        (And.intro (squarefree_one : Squarefree (1 : ℕ)) h_one)
  | @insert p s hps ih =>
      intro hall
      have hp : p.Prime := hall p (Finset.mem_insert_self p s)
      have hs : ∀ q ∈ s, Nat.Prime q :=
        fun q hq => hall q (Finset.mem_insert_of_mem hq)
      obtain ⟨hsq, heq⟩ := ih hs
      have hpos : 0 < ∏ q ∈ s, q :=
        Finset.prod_pos fun q hq => (hs q hq).pos
      have hnd : ¬ p ∣ (∏ q ∈ s, q) := by
        intro hd
        have hm : p ∈ (∏ q ∈ s, q).primeFactors :=
          (Nat.mem_primeFactors_of_ne_zero (ne_of_gt hpos)).2 ⟨hp, hd⟩
        rw [Nat.primeFactors_prod hs] at hm
        exact hps hm
      have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
        hp.coprime_iff_not_dvd.mpr hnd
      have hmul : Squarefree (p * (∏ q ∈ s, q)) :=
        (Nat.squarefree_mul hcop).2 ⟨hp.squarefree, hsq⟩
      simp only [Finset.prod_insert hps]
      refine ⟨hmul, ?_⟩
      rw [hf p _ hp hpos hnd hmul, hg p _ hp hpos hnd hmul,
        h_prime p hp, heq]

theorem eq_on_squarefree_of_steps
    (h_one : f 1 = g 1)
    (h_prime : ∀ p : ℕ, p.Prime → f p = g p)
    (hf : SqPrimeStep f) (hg : SqPrimeStep g)
    {m : ℕ} (hsq : Squarefree m) : f m = g m := by
  have hs : ∀ p ∈ m.primeFactors, Nat.Prime p := by
    intro p hp
    exact ((Nat.mem_primeFactors_of_ne_zero hsq.ne_zero).1 hp).1
  simpa only [Nat.prod_primeFactors_of_squarefree hsq] using
    (prime_product_spec h_one h_prime hf hg m.primeFactors hs).2

/-- The requested asymmetric bridge. In particular, take `α := ℤ`. -/
theorem eq_on_squarefree
    (h_one : f 1 = g 1)
    (h_prime : ∀ p : ℕ, p.Prime → f p = g p)
    (hf : SqPrimeStep f) (hg : PosCoprimeMul g)
    {m : ℕ} (hsq : Squarefree m) : f m = g m :=
  eq_on_squarefree_of_steps h_one h_prime hf
    (sqPrimeStep_of_posCoprimeMul hg) hsq

/-- Exactness: for a reference function satisfying the restricted step,
agreement on positive squarefrees is equivalent to the three local data. -/
theorem eq_on_pos_squarefree_iff_data (hg : SqPrimeStep g) :
    (∀ m : ℕ, 0 < m → Squarefree m → f m = g m) ↔
      f 1 = g 1 ∧ (∀ p : ℕ, p.Prime → f p = g p) ∧ SqPrimeStep f := by
  constructor
  · intro h
    refine ⟨h 1 Nat.zero_lt_one squarefree_one,
      fun p hp => h p hp.pos hp.squarefree, ?_⟩
    intro p m hp hm hnd hsq
    have hms : Squarefree m := (Nat.squarefree_mul_iff.mp hsq).2.2
    calc
      f (p * m) = g (p * m) := h _ (Nat.pos_of_ne_zero hsq.ne_zero) hsq
      _ = g p * g m := hg p m hp hm hnd hsq
      _ = f p * f m := by rw [h p hp.pos hp.squarefree, h m hm hms]
  · rintro ⟨h_one, h_prime, hf⟩ m _ hsq
    exact eq_on_squarefree_of_steps h_one h_prime hf hg hsq

theorem eq_on_pos_squarefree_iff
    (h_prime : ∀ p : ℕ, p.Prime → f p = g p)
    (hf : SqPrimeStep f) (hg : PosCoprimeMul g) :
    (∀ m : ℕ, 0 < m → Squarefree m → f m = g m) ↔ f 1 = g 1 := by
  have he := eq_on_pos_squarefree_iff_data (f := f)
    (sqPrimeStep_of_posCoprimeMul hg)
  exact ⟨fun h => (he.mp h).1, fun h => he.mpr ⟨h, h_prime, hf⟩⟩

theorem infinite_squarefree :
    (Set.ofPred (Squarefree : ℕ → Prop)).Infinite := by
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

theorem eq_nth_squarefree
    (h_one : f 1 = g 1)
    (h_prime : ∀ p : ℕ, p.Prime → f p = g p)
    (hf : SqPrimeStep f) (hg : PosCoprimeMul g)
    (n : ℕ) :
    f (Nat.nth (Squarefree : ℕ → Prop) (n - 1)) =
      g (Nat.nth (Squarefree : ℕ → Prop) (n - 1)) :=
  eq_on_squarefree h_one h_prime hf hg (nth_squarefree_spec (n - 1)).2

end SquarefreeBridge
```

The narrower H2 recovers the original **conclusion**, not the original hypothesis `PosCoprimeMul f`. For example, over `ℤ`, take `g` constantly `1` and let `f` differ from `g` only at `4`, with `f 4 = 2`. Then `SqPrimeStep f` holds: if `p * m` is squarefree, so is `m`, and none of `p`, `m`, or `p * m` is `4`. Yet multiplicativity fails at the coprime pair `(4, 3)`, since `f 12 = 1` while `f 4 * f 3 = 2`.