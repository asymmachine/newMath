import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Rule 90 with independent post-update XOR inputs on a periodic ring.
A plan is stored most-recent pulse first. -/
namespace Rule90Control
abbrev Bit := ZMod 2
abbrev Board (n : ℕ) := ZMod n → Bit
abbrev Plan (t : ℕ) := Fin t → Bit × Bit
variable {n : ℕ} {a b : ZMod n} {t : ℕ}

def e (j : ZMod n) : Board n := fun i => if i = j then 1 else 0
def step (x : Board n) : Board n := fun i => x (i-1) + x (i+1)
def drive (a b : ZMod n) (v : Bit × Bit) : Board n :=
  fun i => v.1 * e a i + v.2 * e b i

def run (a b : ZMod n) (x : Board n) : (t : ℕ) → Plan t → Board n
  | 0, _ => x
  | k+1, u => step (run a b x k (fun i => u i.succ)) + drive a b (u 0)

def Reach (a b : ZMod n) (t : ℕ) (x : Board n) := ∃ u, run a b 0 t u = x

theorem step_add (x y : Board n) : step (x+y) = step x + step y := by
  funext i
  simp only [step, Pi.add_apply]
  abel

theorem run_add (a b : ZMod n) (x y : Board n) (t : ℕ) (u v : Plan t) :
    run a b (x+y) t (u+v) = run a b x t u + run a b y t v := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have d : drive a b ((u+v) 0) = drive a b (u 0) + drive a b (v 0) := by
      funext i
      simp only [drive, Pi.add_apply, Prod.fst_add, Prod.snd_add, add_mul]
      abel
    rw [run, run, run, d]
    rw [show (fun i : Fin t => (u+v) i.succ) =
      (fun i => u i.succ) + (fun i => v i.succ) from rfl, ih, step_add]
    abel

theorem vacant (a b : ZMod n) (t : ℕ) : Reach a b t 0 := by
  refine ⟨0, ?_⟩
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [run, show (fun i : Fin k => (0 : Plan (k+1)) i.succ) = 0 from rfl, ih]
    funext i
    simp [drive, step]

theorem Reach.add {x y : Board n} (h : Reach a b t x) (g : Reach a b t y) :
    Reach a b t (x+y) := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := g
  exact ⟨u+v, by simpa using run_add a b 0 0 t u v⟩

theorem Reach.push {x : Board n} (h : Reach a b t x) (v : Bit × Bit) :
    Reach a b (t+1) (step x + drive a b v) := by
  obtain ⟨u,rfl⟩ := h
  refine ⟨Fin.cons v u, ?_⟩
  simp [run]

theorem Reach.advance {x : Board n} (h : Reach a b t x) : Reach a b (t+1) (step x) := by
  have z : drive a b 0 = 0 := by funext i; simp [drive]
  simpa only [z, add_zero] using h.push 0

theorem Reach.more {x : Board n} (h : Reach a b t x) : Reach a b (t+1) x := by
  induction t generalizing x with
  | zero =>
    obtain ⟨u,rfl⟩ := h
    exact vacant a b 1
  | succ k ih =>
    obtain ⟨u,rfl⟩ := h
    exact (ih (x := run a b 0 k (fun i => u i.succ)) ⟨_,rfl⟩).push (u 0)

theorem extend {x : Board n} {s : ℕ} (h : Reach a b t x) (le : t ≤ s) : Reach a b s x := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih.more

theorem step_e (i : ZMod n) : step (e i) = e (i+1) + e (i-1) := by
  funext j
  simp only [step, e, Pi.add_apply, sub_eq_iff_eq_add, eq_sub_iff_add_eq]

theorem twice (x : Board n) : x+x = 0 := by
  funext i
  exact (show x i + x i = 0 by simpa only [ZMod.neg_eq_self_mod_two] using add_neg_cancel (x i))

theorem edges (a : ZMod n) (k : ℕ) :
    Reach a (a+1) (k+1) (e (a-k)) ∧ Reach a (a+1) (k+1) (e (a+1+k)) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      have z : step (0 : Board n) = 0 := by funext i; simp [step]
      have l := (vacant a (a+1) 0).push (1,0)
      have r := (vacant a (a+1) 0).push (0,1)
      simp only [z, zero_add] at l r
      constructor
      · rw [show drive a (a+1) (1,0) = e a by funext i; simp [drive]] at l
        simpa using l
      · rw [show drive a (a+1) (0,1) = e (a+1) by funext i; simp [drive]] at r
        simpa using r
    | succ k =>
      obtain ⟨l,r⟩ := ih k (by omega)
      have u : Reach a (a+1) (k+2) (e (a-k+1)) ∧
          Reach a (a+1) (k+2) (e (a+1+k-1)) := by
        cases k with
        | zero => simpa using And.intro r.more l.more
        | succ j =>
          obtain ⟨h₁,h₂⟩ := ih j (by omega)
          rw [Nat.cast_succ, show a - (↑j + 1) + 1 = a - ↑j by abel,
            show a + 1 + (↑j + 1) - 1 = a + 1 + ↑j by abel]
          exact ⟨h₁.more.more,h₂.more.more⟩
      have hl := u.1.add l.advance
      have hr := r.advance.add u.2
      rw [step_e, ← add_assoc, twice, zero_add] at hl
      rw [step_e, add_assoc (e _), twice, add_zero] at hr
      rw [Nat.cast_succ, ← sub_sub, ← add_assoc (a+1)]
      exact ⟨hl,hr⟩

variable [NeZero n]

theorem basis (a j : ZMod n) (ht : n ≤ 2*t) : Reach a (a+1) t (e j) := by
  let d := (j-a).val
  have hd : d < n := ZMod.val_lt _
  have cast : (d : ZMod n) = j-a := ZMod.natCast_zmod_val _
  by_cases h : 0 < d ∧ d ≤ t
  · have eq : a+1+((d-1 : ℕ) : ZMod n) = j := by
      rw [Nat.cast_sub h.1, Nat.cast_one, cast]; abel
    rw [← eq]
    exact extend (edges a (d-1)).2 (by omega)
  · by_cases hz : d = 0
    · rw [hz, Nat.cast_zero] at cast
      have eq : a - ((0 : ℕ) : ZMod n) = j := by rw [Nat.cast_zero, sub_zero]; exact (sub_eq_zero.mp cast.symm).symm
      rw [← eq]
      exact extend (edges a 0).1 (by omega)
    · have eq : a - ((n-d : ℕ) : ZMod n) = j := by
        rw [Nat.cast_sub hd.le, ZMod.natCast_self, cast]; abel
      rw [← eq]
      exact extend (edges a (n-d)).1 (by omega)

theorem all_zero_start (a : ZMod n) (ht : n ≤ 2*t) (x : Board n) :
    Reach a (a+1) t x := by
  have fill (s : Finset (ZMod n)) :
      Reach a (a+1) t (fun i => if i ∈ s then x i else 0) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.notMem_empty, ite_false]; exact vacant a (a+1) t
    | @insert i s hi ih =>
      have bit : x i = 0 ∨ x i = 1 := by
        have h := ZMod.val_lt (x i)
        have hc := ZMod.natCast_zmod_val (x i)
        rcases (show (x i).val = 0 ∨ (x i).val = 1 by omega) with g|g
        · left; rw [g, Nat.cast_zero] at hc; exact hc.symm
        · right; rw [g, Nat.cast_one] at hc; exact hc.symm
      have part : Reach a (a+1) t (fun j => if j = i then x i else 0) := by
        rcases bit with h|h
        · simp only [h, ite_self]; exact vacant a (a+1) t
        · rw [h]; exact basis a i ht
      convert part.add ih using 1
      funext j
      by_cases hj : j = i
      · subst j; simp [hi]
      · simp [hj]
  simpa using fill Finset.univ

theorem optimal (a : ZMod n) (x : Board n) (t : ℕ) :
    Function.Surjective (run a (a+1) x t) ↔ n ≤ 2*t := by
  constructor
  · intro sur
    have h := Fintype.card_le_of_surjective _ sur
    simp only [Board, Plan, Bit, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      ZMod.card] at h
    rw [show 2*2 = 2^2 by decide, ← Nat.pow_mul] at h
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  · intro ht y
    obtain ⟨u,hu⟩ := all_zero_start a ht (y - run a (a+1) x t 0)
    refine ⟨u, ?_⟩
    have h := run_add a (a+1) 0 x t u 0
    simpa only [zero_add, add_zero, hu, sub_add_cancel] using h

def Symmetric (x : Board n) := ∀ i, x (-i) = x i

omit [NeZero n] in
theorem reflection (ha : -a = a) (hb : -b = b) {x : Board n}
    (h : Reach a b t x) : Symmetric x := by
  obtain ⟨u,rfl⟩ := h
  induction t with
  | zero => exact fun _ => rfl
  | succ k ih =>
    intro i
    have f (j : ZMod n) (hj : -j = j) : e j (-i) = e j i := by
      have iff : -i = j ↔ i = j := by rw [neg_eq_iff_eq_neg, hj]
      simp only [e, iff]
    let v : Plan k := fun i => u i.succ
    rw [run]
    simp only [Pi.add_apply, step, drive, f a ha, f b hb,
      show -i - 1 = -(i+1) by abel, show -i + 1 = -(i-1) by abel]
    rw [ih v (i+1), ih v (i-1)]
    abel

theorem opposite_fixed (m : ℕ) : -(m : ZMod (2*m)) = m := by
  apply neg_eq_of_add_eq_zero_left
  rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]

theorem opposite_obstruction (m : ℕ) (hm : 2 ≤ m) [NeZero (2*m)] (t : ℕ) :
    ¬ Reach (0 : ZMod (2*m)) m t (e 1) := by
  intro h
  have eq := reflection neg_zero (opposite_fixed m) h 1
  have ne : -(1 : ZMod (2*m)) ≠ 1 := by
    intro bad
    have h2 := congrArg ZMod.val bad
    have : Fact (1 < 2*m) := ⟨by omega⟩
    rw [ZMod.val_neg_of_ne_zero, ZMod.val_one] at h2
    omega
  simp [e,ne] at eq

omit [NeZero n] in
theorem pair (b : ZMod n) (k : ℕ) :
    Reach 0 b (k+1) (e (k : ZMod n) + e (-(k : ZMod n))) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => rw [Nat.cast_zero,neg_zero,twice]; exact vacant _ _ _
    | 1 =>
      have h := (vacant 0 b 0).push (1,0)
      rw [show drive 0 b (1,0) = e 0 by funext i; simp [drive],
        show step (0 : Board n) = 0 by funext i; simp [step],zero_add (e _)] at h
      have g := h.advance
      rw [step_e, zero_add, zero_sub] at g
      simpa using g
    | j+2 =>
      have h := (ih (j+1) (by omega)).advance.add (ih j (by omega)).more.more
      rw [step_add, step_e, step_e, Nat.cast_succ,
        show -(↑j + 1 : ZMod n) + 1 = -↑j by abel,
        show -(↑j + 1 : ZMod n) - 1 = -(↑j + 1 + 1) by abel, add_sub_cancel_right] at h
      rw [Nat.cast_succ, Nat.cast_succ]
      convert h using 1
      have z := twice (e (j : ZMod n) + e (-↑j))
      calc
        _ = (e ((j : ZMod n)+1+1) + e (-(↑j+1+1))) +
            ((e (↑j : ZMod n) + e (-↑j)) + (e (↑j : ZMod n) + e (-↑j))) := by rw [z,add_zero]
        _ = _ := by abel

theorem opposite_complete (m : ℕ) (hm : 0 < m) [NeZero (2*m)] (x : Board (2*m)) :
    Reach 0 m m x ↔ Symmetric x := by
  constructor
  · exact reflection neg_zero (opposite_fixed m)
  intro hx
  have orbit (i : ZMod (2*m)) :
      Reach 0 m m (fun j => if j = i ∨ j = -i then 1 else 0) := by
    have bound := ZMod.val_lt i
    by_cases fixed : -i = i
    · simp only [fixed, or_self]
      have a : i = 0 ∨ i = m := by
        by_cases hi : i = 0
        · exact .inl hi
        have : NeZero i := ⟨hi⟩
        have e := congrArg ZMod.val fixed
        rw [ZMod.val_neg_of_ne_zero] at e
        right
        exact (ZMod.natCast_zmod_val i).symm.trans (congrArg (fun v : ℕ => (v : ZMod (2*m))) (by omega : i.val = m))
      rcases a with hi|hi
      · subst i
        have h := (vacant (0 : ZMod (2*m)) m 0).push (1,0)
        rw [show drive (0 : ZMod (2*m)) m (1,0) = e 0 by funext j; simp [drive],
          show step (0 : Board (2*m)) = 0 by funext j; simp [step],zero_add (e _)] at h
        exact extend h hm
      · subst i
        have h := (vacant (0 : ZMod (2*m)) m 0).push (0,1)
        rw [show drive (0 : ZMod (2*m)) m (0,1) = e m by funext j; simp [drive],
          show step (0 : Board (2*m)) = 0 by funext j; simp [step],zero_add (e _)] at h
        exact extend h hm
    · have g : Reach 0 m m (e i + e (-i)) := by
        by_cases h : i.val < m
        · have v := pair (m : ZMod (2*m)) i.val
          rw [ZMod.natCast_zmod_val] at v
          exact extend v h
        · have hi : i ≠ 0 := by intro he; subst i; simp at fixed
          have : NeZero i := ⟨hi⟩
          have hne : i.val ≠ m := by
            intro he
            have eq : i = m := (ZMod.natCast_zmod_val i).symm.trans (congrArg (fun v : ℕ => (v : ZMod (2*m))) he)
            rw [eq] at fixed
            exact fixed (opposite_fixed m)
          have v := pair (m : ZMod (2*m)) (-i).val
          rw [ZMod.natCast_zmod_val, neg_neg, add_comm (e _)] at v
          exact extend v (by rw [ZMod.val_neg_of_ne_zero]; omega)
      convert g using 1
      funext j
      by_cases h : j = -i
      · subst j; simp [e,fixed]
      · simp [e,h]
  have fill (s : Finset (ZMod (2*m))) :
      Reach 0 m m (fun j => if j ∈ s ∨ -j ∈ s then x j else 0) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.notMem_empty, or_self, ite_false]; exact vacant _ _ _
    | @insert i s hi ih =>
      by_cases overlap : -i ∈ s ∨ x i = 0
      · convert ih using 1
        funext j
        by_cases h : j = i
        · subst j; rcases overlap with h|h <;> simp [h]
        by_cases g : -j = i
        · rw [← g] at overlap
          rcases overlap with a|a
          · simp only [neg_neg] at a; simp [a]
          · rw [hx] at a; simp [a]
        simp [h,g]
      · have xi : x i = 1 := by
          have h := ZMod.val_lt (x i)
          have hc := ZMod.natCast_zmod_val (x i)
          rcases (show (x i).val = 0 ∨ (x i).val = 1 by omega) with f|f
          · rw [f,Nat.cast_zero] at hc; exact False.elim (overlap (.inr hc.symm))
          · rw [f,Nat.cast_one] at hc; exact hc.symm
        have no : -i ∉ s := fun e => overlap (.inl e)
        convert (orbit i).add ih using 1
        funext j
        by_cases h : j = i
        · subst j; simp [hi,no,xi]
        by_cases g : j = -i
        · subst j; simp [hi,no,hx i,xi]
        simp [h,g,neg_eq_iff_eq_neg]
  simpa using fill Finset.univ
end Rule90Control
