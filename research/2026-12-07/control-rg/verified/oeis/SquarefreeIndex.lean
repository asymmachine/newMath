import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic

namespace SquarefreeIndex

/-- The indexing convention used by the source's `A005117`. -/
noncomputable abbrev oneBased (p : ℕ → Prop) (n : ℕ) : ℕ :=
  Nat.nth p (n - 1)

/-- Recover a member from its zero-based rank. No infinitude premise. -/
theorem nth_at_count {p : ℕ → Prop} [DecidablePred p]
    {m : ℕ} (hm : p m) :
    Nat.nth p (Nat.count p m) = m := by
  first
  | apply Nat.nth_count <;> assumption
  | exact?

/-- The explicit witness for the indexing convention of `A005117`. -/
theorem oneBased_at_rank_succ {p : ℕ → Prop} [DecidablePred p]
    {m : ℕ} (hm : p m) :
    oneBased p (Nat.count p m + 1) = m := by
  simpa only [oneBased, Nat.add_sub_cancel] using
    (nth_at_count (p := p) hm)

/-- Quantifying over the shifted enumeration is exactly quantifying over
the members of an infinite predicate. This includes the index `n = 0`. -/
theorem forall_oneBased_iff {p : ℕ → Prop} [DecidablePred p]
    (hinf : (Set.ofPred p).Infinite) (P : ℕ → Prop) :
    (∀ n : ℕ, P (oneBased p n)) ↔
      (∀ m : ℕ, p m → P m) := by
  constructor
  · intro h m hm
    simpa only [oneBased_at_rank_succ (p := p) hm] using
      (h (Nat.count p m + 1))
  · intro h n
    exact h _ (Nat.nth_mem_of_infinite hinf (n - 1))

private theorem squarefree_infinite :
    (Set.ofPred (Squarefree : ℕ → Prop)).Infinite := by
  apply Nat.infinite_setOfPred_prime.mono
  intro p hp
  exact (show p.Prime from hp).squarefree

/-- The precise domain of the original target, with positivity explicit. -/
theorem forall_squarefree_index_iff (P : ℕ → Prop) :
    (∀ n : ℕ, P (oneBased Squarefree n)) ↔
      (∀ m : ℕ, 0 < m → Squarefree m → P m) := by
  classical
  refine (forall_oneBased_iff squarefree_infinite P).trans ?_
  constructor
  · intro h m _ hm
    exact h m hm
  · intro h m hm
    exact h m (Nat.pos_of_ne_zero hm.ne_zero) hm

/-- At fixed H2, `extend` is the already-established sufficiency direction.
For necessity, evaluate the indexed identity at each prime. The prime
value may depend on `hp`, allowing the source's local `NeZero p` instance. -/
theorem indexed_eq_iff_prime_input
    {α : Type*} (F G : ℕ → α)
    (primeValue : (p : ℕ) → p.Prime → α)
    (hG : ∀ (p : ℕ) (hp : p.Prime), G p = primeValue p hp)
    (extend :
      (∀ (p : ℕ) (hp : p.Prime), F p = primeValue p hp) →
        ∀ n : ℕ, F (oneBased Squarefree n) = G (oneBased Squarefree n)) :
    (∀ n : ℕ, F (oneBased Squarefree n) = G (oneBased Squarefree n)) ↔
      (∀ (p : ℕ) (hp : p.Prime), F p = primeValue p hp) := by
  refine ⟨?_, extend⟩
  intro h p hp
  have hall := (forall_squarefree_index_iff (fun m => F m = G m)).mp h
  exact (hall p hp.pos hp.squarefree).trans (hG p hp)

end SquarefreeIndex
