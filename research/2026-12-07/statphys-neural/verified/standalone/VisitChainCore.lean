import Mathlib.Tactic

namespace VisitChainCore

def adv {m : ℕ} (a : Fin m) (k : ℕ) : Fin m :=
  ⟨(a.val + k) % m, Nat.mod_lt _ (by have ha := a.isLt; omega)⟩

theorem adv_zero {m : ℕ} (a : Fin m) : adv a 0 = a := by
  apply Fin.ext
  change (a.val + 0) % m = a.val
  rw [Nat.add_zero, Nat.mod_eq_of_lt a.isLt]

private theorem reduce_left (x y m : ℕ) :
    (x % m + y) % m = (x + y) % m := by
  calc
    _ = (x % m + y % m) % m := by
      simpa only [Nat.mod_mod] using (Nat.add_mod (x % m) y m)
    _ = _ := (Nat.add_mod x y m).symm

theorem adv_add {m : ℕ} (a : Fin m) (r s : ℕ) :
    adv (adv a r) s = adv a (r + s) := by
  apply Fin.ext
  change ((a.val + r) % m + s) % m = (a.val + (r + s)) % m
  simpa only [Nat.add_assoc] using reduce_left (a.val + r) s m

theorem adv_period {m : ℕ} (a : Fin m) : adv a m = a := by
  apply Fin.ext
  change (a.val + m) % m = a.val
  calc
    _ = (a.val % m + m % m) % m := Nat.add_mod _ _ _
    _ = _ := by simp only [Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt a.isLt]

private theorem adv_swap {m : ℕ} (a b : Fin m) :
    adv a b.val = adv b a.val := by
  apply Fin.ext
  change (a.val + b.val) % m = (b.val + a.val) % m
  rw [Nat.add_comm a.val b.val]

def rotation {m : ℕ} (a : Fin m) : Fin m ≃ Fin m where
  toFun i := adv a i.val
  invFun b := adv b (m - a.val)
  left_inv := by
    intro i
    change adv (adv a i.val) (m - a.val) = i
    have e : a.val + (m - a.val) = m := by have ha := a.isLt; omega
    rw [adv_swap a i, adv_add, e, adv_period]
  right_inv := by
    intro b
    change adv a (adv b (m - a.val)).val = b
    have e : m - a.val + a.val = m := by have ha := a.isLt; omega
    rw [adv_swap a (adv b (m - a.val)), adv_add, e, adv_period]

-- Absence is expressed on indexed times. For the polygon, their range is S.
def Gap {m : ℕ} {T : Type*} [LinearOrder T]
    (t : Fin m → T) (a b : Fin m) : Prop :=
  (t a < t b ∧ ∀ i, ¬ (t a < t i ∧ t i < t b)) ∨
  (t b ≤ t a ∧ (∀ i, ¬ (t a < t i)) ∧ (∀ i, ¬ (t i < t b)))

def Link {m : ℕ} (a b : Fin m) : Prop :=
  a.val + 1 = b.val ∨ (a.val + 1 = m ∧ b.val = 0)

theorem link_of_gap {m : ℕ} {T : Type*} [LinearOrder T]
    {t : Fin m → T} (ht : StrictMono t) {a b : Fin m}
    (g : Gap t a b) : Link a b := by
  rcases g with ⟨hlt, hg⟩ | ⟨_, htail, hhead⟩
  · left
    have hab : a < b := ht.lt_iff_lt.mp hlt
    change a.val < b.val at hab
    by_contra hn
    have hb := b.isLt
    let j : Fin m := ⟨a.val + 1, by omega⟩
    have haj : a < j := Nat.lt_succ_self a.val
    have hjb : j < b := by change a.val + 1 < b.val; omega
    exact hg j ⟨ht haj, ht hjb⟩
  · right
    constructor
    · by_contra hn
      have ha := a.isLt
      let j : Fin m := ⟨a.val + 1, by omega⟩
      have haj : a < j := Nat.lt_succ_self a.val
      exact htail j (ht haj)
    · by_contra hn
      have hb := b.isLt
      let j : Fin m := ⟨0, by omega⟩
      have hjb : j < b := by change 0 < b.val; omega
      exact hhead j (ht hjb)

theorem step_of_link {m : ℕ} {a b : Fin m} (h : Link a b) :
    b = adv a 1 := by
  apply Fin.ext
  change b.val = (a.val + 1) % m
  rcases h with e | ⟨e, z⟩
  · rw [e, Nat.mod_eq_of_lt b.isLt]
  · rw [e, Nat.mod_self, z]

def Chain {m : ℕ} (v : ℕ → Fin m) (L : ℕ) : Prop :=
  ∀ r, r < L → Link (v r) (v (r+1))

theorem chain_of_gaps {m L : ℕ} {T : Type*} [LinearOrder T]
    {t : Fin m → T} (ht : StrictMono t) (v : ℕ → Fin m)
    (hg : ∀ r, r < L → Gap t (v r) (v (r+1))) : Chain v L :=
  fun r hr => link_of_gap ht (hg r hr)

theorem follow {m L : ℕ} {v : ℕ → Fin m} (h : Chain v L) (s : ℕ) :
    ∀ k, s + k ≤ L → v (s+k) = adv (v s) k := by
  intro k
  induction k with
  | zero =>
    intro _
    simpa only [Nat.add_zero] using (adv_zero (v s)).symm
  | succ k ih =>
    intro hk
    calc
      v (s+(k+1)) = adv (v (s+k)) 1 := step_of_link (h (s+k) (by omega))
      _ = adv (adv (v s) k) 1 := congrArg (fun x => adv x 1) (ih (by omega))
      _ = _ := adv_add (v s) k 1

def turns {m : ℕ} (v : ℕ → Fin m) : ℕ → ℕ
  | 0 => 0
  | k+1 => turns v k + (if (v k).val + 1 = m then 1 else 0)

theorem turns_spec {m L : ℕ} {v : ℕ → Fin m} (h : Chain v L) :
    ∀ k, k ≤ L → m * turns v k + (v k).val = (v 0).val + k := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [turns]
  | succ k ih =>
    intro hk
    have prev := ih (by omega)
    rcases h k (by omega) with e | ⟨e, z⟩
    · have hb := (v (k+1)).isLt
      have hn : (v k).val + 1 ≠ m := by omega
      simp only [turns, if_neg hn, Nat.add_zero]
      omega
    · simp only [turns, if_pos e, Nat.mul_add, Nat.mul_one, z, Nat.add_zero]
      omega

theorem closed_once {m L : ℕ} {v : ℕ → Fin m} (h : Chain v L)
    (hc : v L = v 0) (hw : turns v L = 1) :
    L = m ∧ Function.Bijective (fun i : Fin L => v i.val) := by
  have eqn := turns_spec h L (Nat.le_refl L)
  rw [hw, Nat.mul_one, hc] at eqn
  have len : L = m := by omega
  subst L
  refine ⟨rfl, ?_⟩
  have e : (fun i : Fin m => v i.val) =
      (fun i : Fin m => rotation (v 0) i) := by
    funext i
    change v i.val = adv (v 0) i.val
    simpa only [Nat.zero_add] using
      (follow h 0 i.val (by have hi := i.isLt; omega))
  rw [e]
  exact (rotation (v 0)).bijective

-- Small cycles: actual values, wrap vs. skip, full-turn equality, two laps.
example : ([0,1,2,3,4,5,6] : List ℕ).map (fun k => (adv (3 : Fin 4) k).val)
    = [3,0,1,2,3,0,1] := by decide

example : Gap (fun i : Fin 4 => i.val) 3 0 := by unfold Gap; decide
example : ¬ Gap (fun i : Fin 4 => i.val) 3 1 := by unfold Gap; decide
example : ¬ Gap (fun i : Fin 2 => i.val) 0 0 := by unfold Gap; decide
example : Gap (fun i : Fin 1 => i.val) 0 0 := by unfold Gap; decide
example : turns (fun k => adv (3 : Fin 4) k) 8 = 2 := by decide

end VisitChainCore

#print axioms VisitChainCore.follow
#print axioms VisitChainCore.closed_once
