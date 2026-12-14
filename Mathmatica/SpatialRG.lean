import Mathmatica.OrbitCost

/-! Spatial elimination of a binary chain. Work counts gate occurrences in a
formula. Depth assumes parallel children and unit-cost fan-in-two gates. -/
namespace SpatialRG
open OrbitCost

def parity (x : Input) : List Nat → Bool
  | [] => false
  | i :: is => x i ^^ parity x is

/-- Each site relates two adjacent boundary spins to one visible bit. -/
def chain (x : Input) : List Nat → Bool → Bool → Prop
  | [], a, b => a = b
  | i :: is, a, b => ∃ c, c = (a ^^ x i) ∧ chain x is c b

theorem eliminate (x : Input) (l : List Nat) (a b : Bool) :
    chain x l a b ↔ (a ^^ parity x l) = b := by
  induction l generalizing a with
  | nil => simp [chain, parity]
  | cons i l ih => simp [chain, parity, ih]

theorem join (x : Input) (l r : List Nat) :
    parity x (l ++ r) = (parity x l ^^ parity x r) := by
  induction l with
  | nil => simp [parity]
  | cons i l ih => simp [parity, ih]

theorem block (x : Input) (l r : List Nat) (a b : Bool) :
    chain x (l ++ r) a b ↔ ∃ c, chain x l a c ∧ chain x r c b := by
  simp [eliminate, join]

def oddFn (n : Nat) (x : Input) := parity x (List.range n)
def zero : Input := fun _ => false
def unitAt (j : Nat) : Input := fun i => decide (i = j)

theorem base (n : Nat) : oddFn n zero = false := by
  unfold oddFn
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, join, ih, parity, zero]

theorem single (n j : Nat) : oddFn n (unitAt j) = decide (j < n) := by
  unfold oddFn
  induction n with
  | zero => simp [parity]
  | succ n ih =>
    rw [List.range_succ, join, ih]
    by_cases e : n = j
    · subst j; simp [parity, unitAt]
    · have h : j < n+1 ↔ j < n := by omega
      simp [parity, unitAt, e, h]

/-- Without auxiliary variables, some conjunct must see every visible site. -/
theorem full_scope {I : Type} (n : Nat) (C : I → Input → Prop)
    (exactC : ∀ x, (∀ i, C i x) ↔ chain x (List.range n) false true) :
    ∃ i, ∀ j < n, ¬ C i zero ∧ C i (unitAt j) := by
  have eq (x) : (∀ i, C i x) ↔ oddFn n x = true := by
    rw [exactC, eliminate, Bool.false_xor]; rfl
  have bad : ¬ ∀ i, C i zero := by rw [eq, base]; simp
  obtain ⟨i, hi⟩ := Classical.not_forall.mp bad
  refine ⟨i, fun j hj => ⟨hi, (eq _).mpr ?_ i⟩⟩
  simp [single, hj]

theorem adaptive_lower {S : Type} (M : Machine S) (n : Nat)
    (ok : Computes M (oddFn n)) {t} (h : Run M zero M.start t (oddFn n zero)) :
    n ≤ t.length := by
  apply block_time M ok h id n
  intro j hj
  refine ⟨unitAt j, by simp [base, single, hj], ?_⟩
  intro i hi
  change i ≠ j at hi
  simp [zero, unitAt, hi]

inductive Tree where
  | bit (i : Nat)
  | gate (op : Bool → Bool → Bool) (l r : Tree)

namespace Tree
def eval (x : Input) : Tree → Bool
  | bit i => x i
  | gate op l r => op (eval x l) (eval x r)

def sites : Tree → List Nat
  | bit i => [i]
  | gate _ l r => sites l ++ sites r

def work : Tree → Nat
  | bit _ => 0
  | gate _ l r => work l + work r + 1

def depth : Tree → Nat
  | bit _ => 0
  | gate _ l r => max (depth l) (depth r) + 1

theorem locality (T : Tree) {x y : Input} (h : ∀ i ∈ T.sites, x i = y i) :
    eval x T = eval y T := by
  induction T with
  | bit i => exact h i (by simp [sites])
  | gate op l r il ir =>
    simp only [sites, List.mem_append] at h
    rw [eval, eval, il (fun i hi => h i (.inl hi)), ir (fun i hi => h i (.inr hi))]

theorem cone (T : Tree) :
    T.sites.length = T.work + 1 ∧ T.sites.length ≤ 2^T.depth := by
  induction T with
  | bit i => simp [sites, work, depth]
  | gate op l r il ir =>
    simp only [sites, List.length_append, work, depth, Nat.pow_succ]
    have a := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_max_left l.depth r.depth)
    have b := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_max_right l.depth r.depth)
    omega

theorem lower (T : Tree) (n : Nat) (ok : ∀ x, eval x T = oddFn n x) :
    n ≤ T.work + 1 ∧ n ≤ 2^T.depth := by
  have sub : List.range n ⊆ T.sites := by
    intro j hj
    apply Classical.byContradiction
    intro miss
    have same : eval zero T = eval (unitAt j) T := by
      apply locality
      intro i hi
      have ne : i ≠ j := by intro e; subst j; contradiction
      simp [zero, unitAt, ne]
    simp [ok, base, single, List.mem_range.mp hj] at same
  have size := nodup_length_le List.nodup_range sub
  rw [List.length_range] at size
  exact ⟨by rw [← T.cone.1]; exact size, Nat.le_trans size T.cone.2⟩

/-- Binary spatial blocking for arbitrary nonempty sizes, with no padding. -/
theorem build (d : Nat) (l : List Nat) (pos : 0 < l.length) (cap : l.length ≤ 2^d) :
    ∃ T : Tree, T.sites = l ∧ T.depth ≤ d ∧ ∀ x, eval x T = parity x l := by
  induction d generalizing l with
  | zero =>
    match l with
    | [] => contradiction
    | [i] => exact ⟨bit i, rfl, Nat.zero_le _, by simp [eval, parity]⟩
    | _ :: _ :: _ => simp at cap
  | succ d ih =>
    by_cases small : l.length ≤ 2^d
    · obtain ⟨T,sites',dep,ok⟩ := ih l pos small
      exact ⟨T,sites',Nat.le_succ_of_le dep,ok⟩
    rw [Nat.pow_succ] at cap
    have pow := Nat.two_pow_pos d
    obtain ⟨L,hl,dl,el⟩ := ih (l.take (2^d)) (by rw [List.length_take]; omega)
      (by rw [List.length_take]; omega)
    obtain ⟨R,hr,dr,er⟩ := ih (l.drop (2^d)) (by rw [List.length_drop]; omega)
      (by rw [List.length_drop]; omega)
    refine ⟨gate Bool.xor L R, ?_, ?_, ?_⟩
    · rw [sites, hl, hr, List.take_append_drop]
    · rw [depth]; omega
    · intro x
      rw [eval, el, er, ← join, List.take_append_drop]

theorem optimal (n w d : Nat) (pos : 0 < n) :
    (∃ T : Tree, T.work ≤ w ∧ T.depth ≤ d ∧
      ∀ x, eval x T = true ↔ chain x (List.range n) false true) ↔
    n ≤ w + 1 ∧ n ≤ 2^d := by
  constructor
  · rintro ⟨T, hw, hd, ok⟩
    have correct (x) : eval x T = oddFn n x := by
      have h := ok x
      rw [eliminate, Bool.false_xor] at h
      exact Bool.eq_iff_iff.mpr h
    obtain ⟨a,b⟩ := lower T n correct
    exact ⟨by omega, Nat.le_trans b (Nat.pow_le_pow_right (by decide) hd)⟩
  · rintro ⟨wcap,dcap⟩
    obtain ⟨T,st,dep,ev⟩ := build d (List.range n) (by simpa using pos) (by simpa using dcap)
    have h := T.cone.1
    rw [st, List.length_range] at h
    refine ⟨T, by omega, dep, fun x => ?_⟩
    rw [ev, eliminate, Bool.false_xor]
end Tree
end SpatialRG

namespace SpatialRG.Tree
open OrbitCost

/-- The left boundary advances one site at a time in this serial formula. -/
def serial : Nat → Tree
  | 0 => bit 0
  | n+1 => gate Bool.xor (serial n) (bit (n+1))

theorem serial_cost (m : Nat) :
    (serial m).work = m ∧ (serial m).depth = m ∧
    ∀ x, eval x (serial m) = oddFn (m+1) x := by
  induction m with
  | zero => simp [serial, work, depth, eval, oddFn, List.range_succ, parity]
  | succ m ih =>
    refine ⟨by simp [serial, work, ih.1], by simp [serial, depth, ih.2.1], ?_⟩
    intro x
    rw [serial, eval, ih.2.2, eval]
    unfold oddFn
    rw [List.range_succ (n := m+1), join]
    simp [parity]

/-- Equal gate counts but a strictly shorter critical path, in the same units. -/
theorem parallel_gain (m d : Nat) (cap : m+1 ≤ 2^d) (gain : d < m) :
    ∃ T : Tree, T.work = (serial m).work ∧ T.depth < (serial m).depth ∧
      ∀ x, eval x T = eval x (serial m) := by
  obtain ⟨T, st, dep, ev⟩ := build d (List.range (m+1)) (by simp) (by simpa using cap)
  have h := T.cone.1
  rw [st, List.length_range] at h
  obtain ⟨w,s,e⟩ := serial_cost m
  exact ⟨T, by omega, by omega, fun x => (ev x).trans (e x).symm⟩
end SpatialRG.Tree
