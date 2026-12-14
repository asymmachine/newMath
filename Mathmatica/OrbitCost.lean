import Std

namespace OrbitCost

abbrev Input := Nat → Bool

-- All access to the input goes through a single Boolean observation per step.
structure Machine (S : Type) where
  start : S
  action : S → Sum Bool (Nat × (Bool → S))

variable {S : Type} (M : Machine S)

inductive Run (M : Machine S) (x : Input) : S → List Nat → Bool → Prop where
  | halt {s b} : M.action s = .inl b → Run M x s [] b
  | step {s i k t b} : M.action s = .inr (i,k) →
      Run M x (k (x i)) t b → Run M x s (i :: t) b

def Computes (f : Input → Bool) : Prop :=
  ∀ x, ∃ t, Run M x M.start t (f x)

-- Even adaptive trajectories cannot diverge before a differing observation.
theorem coupling {x y : Input} {s t u b c}
    (hx : Run M x s t b) (hy : Run M y s u c)
    (agree : ∀ i ∈ t, x i = y i) : b = c := by
  induction hx generalizing u with
  | halt h =>
    cases hy with
    | halt h' => exact Sum.inl.inj (h.symm.trans h')
    | step h' _ => cases h.symm.trans h'
  | @step s i k t b h _ ih =>
    cases hy with
    | halt h' => cases h.symm.trans h'
    | step h' rest =>
      cases Sum.inr.inj (h.symm.trans h')
      apply ih
      · rw [agree i (by simp)]
        exact rest
      · exact fun j hj => agree j (by simp [hj])

theorem nodup_length_le {a b : List Nat} (nd : a.Nodup) (sub : a ⊆ b) :
    a.length ≤ b.length := by
  induction a generalizing b with
  | nil => simp
  | cons i a ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have hi : i ∈ b := sub (by simp)
    have h := ih (b := b.erase i) tail (by
      intro j hj
      have ne : j ≠ i := by intro e; subst j; contradiction
      exact (List.mem_erase_of_ne ne).mpr (sub (by simp [hj])))
    rw [List.length_erase_of_mem hi] at h
    have pos : 0 < b.length := List.length_pos_of_mem hi
    simp only [List.length_cons]
    omega

-- Each label represents a disjoint block, possibly containing many coordinates.
theorem block_time {f : Input → Bool} (ok : Computes M f)
    {x : Input} {t} (run : Run M x M.start t (f x))
    (label : Nat → Nat) (n : Nat)
    (sensitive : ∀ j < n, ∃ y : Input, f x ≠ f y ∧
      ∀ i, label i ≠ j → x i = y i) : n ≤ t.length := by
  have sub : List.range n ⊆ t.map label := by
    intro j hj
    obtain ⟨y, diff, same⟩ := sensitive j (List.mem_range.mp hj)
    obtain ⟨u, hy⟩ := ok y
    apply Classical.byContradiction
    intro miss
    exact diff (coupling M run hy (fun i hi =>
      same i (fun e => miss (List.mem_map.mpr ⟨i,hi,e⟩))))
  simpa using nodup_length_le List.nodup_range sub

def anyBit (n : Nat) (x : Input) := (List.range n).any x

theorem or_time (n : Nat) (ok : Computes M (anyBit n))
    {t} (run : Run M (fun _ => false) M.start t (anyBit n (fun _ => false))) :
    n ≤ t.length := by
  apply block_time M ok run id n
  intro j hj
  refine ⟨fun i => decide (i = j), ?_, ?_⟩
  · have hit : anyBit n (fun i => decide (i = j)) = true :=
      List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj, by simp⟩
    rw [hit]
    simp [anyBit]
  · intro i hi
    change i ≠ j at hi
    simp [hi]

end OrbitCost

namespace OrbitCost
-- Column j is a bit mask over the equations. XOR is vector addition over GF(2).
def syndrome (a : Nat → Nat) (x : Input) : Nat → Nat
  | 0 => 0
  | n+1 => syndrome a x n ^^^ (if x n then a n else 0)

def accepts (a : Nat → Nat) (n : Nat) (x : Input) :=
  decide (syndrome a x n = 0)

theorem zero_syn (a : Nat → Nat) (n : Nat) :
    syndrome a (fun _ => false) n = 0 := by
  induction n <;> simp_all [syndrome]

theorem unit_syn (a : Nat → Nat) (n j : Nat) :
    syndrome a (fun i => decide (i = j)) n = if j < n then a j else 0 := by
  induction n with
  | zero => simp [syndrome]
  | succ n ih =>
    rw [syndrome, ih]
    by_cases e : n = j
    · subst j; simp
    · have h : j < n+1 ↔ j < n := by omega
      simp [e,h]

theorem linear_time {S : Type} (M : Machine S) (a : Nat → Nat) (n : Nat)
    (nz : ∀ j < n, a j ≠ 0) (ok : Computes M (accepts a n))
    {t} (run : Run M (fun _ => false) M.start t (accepts a n (fun _ => false))) :
    n ≤ t.length := by
  apply block_time M ok run id n
  intro j hj
  refine ⟨fun i => decide (i = j), ?_, ?_⟩
  · simp [accepts, zero_syn, unit_syn, hj, nz j hj]
  · intro i hi
    change i ≠ j at hi
    simp [hi]

-- A matching upper bound: carry only the running syndrome and current index.
def scan (a : Nat → Nat) (n : Nat) : Machine (Nat × Nat) where
  start := (0,0)
  action := fun (i,v) => if i < n then
    .inr (i, fun b => (i+1,v ^^^ (if b then a i else 0)))
    else .inl (decide (v = 0))

theorem scan_exact (a : Nat → Nat) (n : Nat) (x : Input) :
    ∃ t, Run (scan a n) x (scan a n).start t (accepts a n x) ∧ t.length = n := by
  suffices h : ∀ k i : Nat, i+k = n →
      ∃ t, Run (scan a n) x (i,syndrome a x i) t (accepts a n x) ∧ t.length = k from
    h n 0 (by omega)
  intro k
  induction k with
  | zero =>
    intro i hi
    simp at hi
    subst i
    exact ⟨[], .halt (by simp [scan, accepts]), rfl⟩
  | succ k ih =>
    intro i hi
    obtain ⟨t,run,len⟩ := ih (i+1) (by omega)
    refine ⟨i::t, ?_, by simp [len]⟩
    apply Run.step (i := i) (k := fun b => (i+1,syndrome a x i ^^^ (if b then a i else 0)))
    · simp [scan, show i < n by omega]
    · exact run

end OrbitCost

namespace OrbitCost
variable {S : Type}

/-- Time blocking, with the input fixed throughout the orbit. -/
def advance (f : S → S) : Nat → S → S
  | 0 => id
  | n+1 => fun s => advance f n (f s)

theorem advance_add (f : S → S) (m n : Nat) (s : S) :
    advance f (m+n) s = advance f m (advance f n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact ih (f s)

theorem advance_mul (f : S → S) (b t : Nat) (s : S) :
    advance (advance f b) t s = advance f (b*t) s := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    simp only [advance, ih, Nat.mul_succ, advance_add]

def rescale (f : S → S) (b : Nat) : Nat → S → S
  | 0 => f
  | k+1 => advance (rescale f b k) b

theorem scale_law (f : S → S) (b k t : Nat) (s : S) :
    advance (rescale f b k) t s = advance f (b^k*t) s := by
  induction k generalizing t with
  | zero => simp [rescale]
  | succ k ih =>
    rw [rescale, advance_mul, ih, Nat.pow_succ, Nat.mul_assoc]

variable (M : Machine S)

/-- A halted state is absorbing. Nonterminal transitions cost one bit query. -/
def tick (x : Input) (s : S) : S :=
  match M.action s with
  | .inl _ => s
  | .inr (i,k) => k (x i)

theorem halt_iff {x : Input} {s l y} (h : Run M x s l y) (t : Nat) :
    M.action (advance (tick M x) t s) = .inl y ↔ l.length ≤ t := by
  induction h generalizing t with
  | @halt s y e =>
    have fixed : ∀ u, advance (tick M x) u s = s := by
      intro u
      induction u with
      | zero => rfl
      | succ u ih => simp only [advance, show tick M x s = s by simp [tick,e], ih]
    simp [fixed, e]
  | @step s i k l y e _ ih =>
    cases t with
    | zero => simp [advance,e]
    | succ t =>
      simp only [advance, show tick M x s = k (x i) by simp [tick,e]]
      simpa using ih t

def Done (x : Input) (y : Bool) (b k t : Nat) : Prop :=
  M.action (advance (rescale (tick M x) b k) t M.start) = .inl y

theorem scaled_halt_iff {x : Input} {l y} (h : Run M x M.start l y) (b k t : Nat) :
    Done M x y b k t ↔ l.length ≤ b^k*t := by
  unfold Done
  rw [scale_law, halt_iff M h]

/-- Exact worst-case feasibility at every scale. The lower bound covers
all adaptive machines; the upper bound is realized by scan on every input. -/
theorem scale_optimal (a : Nat → Nat) (n b k t : Nat) (nz : ∀ j < n, a j ≠ 0) :
    (∃ A : Type, ∃ P : Machine A, Computes P (accepts a n) ∧
      ∀ x, Done P x (accepts a n x) b k t) ↔ n ≤ b^k*t := by
  constructor
  · rintro ⟨A,P,ok,done⟩
    obtain ⟨l,h⟩ := ok (fun _ => false)
    exact Nat.le_trans (linear_time P a n nz ok h)
      ((scaled_halt_iff P h b k t).mp (done _))
  · intro budget
    refine ⟨Nat × Nat, scan a n, ?_, ?_⟩
    · intro x
      obtain ⟨l,h,_⟩ := scan_exact a n x
      exact ⟨l,h⟩
    · intro x
      obtain ⟨l,h,len⟩ := scan_exact a n x
      exact (scaled_halt_iff _ h b k t).mpr (len ▸ budget)
end OrbitCost
