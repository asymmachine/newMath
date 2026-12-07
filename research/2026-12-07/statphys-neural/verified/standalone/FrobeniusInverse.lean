import Std

namespace FrobeniusInverse

def hookCells (k u v : Nat) : List (Nat × Nat) :=
  ((List.range (u + 1)).map (fun t => (k, k + t))) ++
  ((List.range v).map (fun t => (k + (t + 1), k)))

def cells (a b : Nat → Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | n + 1 => cells a b n ++ hookCells n (a n) (b n)

def reconstruct (xs : List (Nat × Nat)) : List (Nat × Nat) :=
  let p := fun i : Nat => (xs[i]?).getD (0, 0)
  cells (fun i => (p i).1) (fun i => (p i).2) xs.length

def Fits (r : Nat) (a b : Nat → Nat) (i j : Nat) : Prop :=
  min i j < r ∧
  j ≤ min i j + a (min i j) ∧
  i ≤ min i j + b (min i j)

private theorem mem_hook (k u v i j : Nat) :
    (i, j) ∈ hookCells k u v ↔
      (i = k ∧ k ≤ j ∧ j ≤ k + u) ∨
      (j = k ∧ k < i ∧ i ≤ k + v) := by
  simp only [hookCells, List.mem_append, List.mem_map, List.mem_range,
    Prod.mk.injEq]
  constructor
  · intro h
    rcases h with ⟨t, ht, hx, hy⟩ | ⟨t, ht, hx, hy⟩
    · exact Or.inl ⟨by omega, by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega, by omega⟩
  · intro h
    rcases h with ⟨hx, h₁, h₂⟩ | ⟨hy, h₁, h₂⟩
    · exact Or.inl ⟨j - k, by omega, by omega, by omega⟩
    · exact Or.inr ⟨i - k - 1, by omega, by omega, by omega⟩

private theorem hook_key (k u v i j : Nat) :
    (i, j) ∈ hookCells k u v ↔
      min i j = k ∧ j ≤ k + u ∧ i ≤ k + v := by
  rw [mem_hook]
  by_cases h : i ≤ j
  · rw [Nat.min_eq_left h]
    omega
  · rw [Nat.min_eq_right (show j ≤ i by omega)]
    omega

theorem mem_cells (a b : Nat → Nat) (r i j : Nat) :
    (i, j) ∈ cells a b r ↔ Fits r a b i j := by
  induction r with
  | zero => simp [cells, Fits]
  | succ n ih =>
    rw [cells, List.mem_append, ih, hook_key]
    simp only [Fits]
    by_cases e : min i j = n
    · rw [e]
      omega
    · omega

def DecOn (r : Nat) (f : Nat → Nat) : Prop :=
  ∀ k : Nat, k + 1 < r → f (k + 1) < f k

private theorem endAnti {r : Nat} {f : Nat → Nat} (d : DecOn r f)
    (p : Nat) : ∀ q : Nat, p ≤ q → q < r → q + f q ≤ p + f p := by
  intro q
  induction q with
  | zero =>
    intro hp _
    have e : p = 0 := by omega
    subst p
    exact Nat.le_refl _
  | succ q ih =>
    intro hp hq
    by_cases e : p = Nat.succ q
    · subst p
      exact Nat.le_refl _
    · have h₁ := ih (by omega) (by omega)
      have h₂ := d q hq
      omega

theorem downclosed {r i j x y : Nat} {a b : Nat → Nat}
    (da : DecOn r a) (db : DecOn r b)
    (hx : x ≤ i) (hy : y ≤ j) (h : (i, j) ∈ cells a b r) :
    (x, y) ∈ cells a b r := by
  rcases (mem_cells a b r i j).1 h with ⟨hk, hA, hB⟩
  have hm : min x y ≤ min i j := by
    by_cases hij : i ≤ j
    · rw [Nat.min_eq_left hij]
      exact Nat.le_trans (Nat.min_le_left x y) hx
    · rw [Nat.min_eq_right (show j ≤ i by omega)]
      exact Nat.le_trans (Nat.min_le_right x y) hy
  have eA := endAnti da (min x y) (min i j) hm hk
  have eB := endAnti db (min x y) (min i j) hm hk
  exact (mem_cells a b r x y).2
    ⟨Nat.lt_of_le_of_lt hm hk,
     Nat.le_trans hy (Nat.le_trans hA eA),
     Nat.le_trans hx (Nat.le_trans hB eB)⟩

theorem diagonal (a b : Nat → Nat) (r k : Nat) :
    (k, k) ∈ cells a b r ↔ k < r := by
  rw [mem_cells]
  simp only [Fits, Nat.min_eq_left (Nat.le_refl k)] <;> omega

theorem arm_test (a b : Nat → Nat) {r k : Nat} (hk : k < r) (t : Nat) :
    (k, k + t) ∈ cells a b r ↔ t ≤ a k := by
  rw [mem_cells]
  simp only [Fits, Nat.min_eq_left (show k ≤ k + t by omega)] <;> omega

theorem leg_test (a b : Nat → Nat) {r k : Nat} (hk : k < r) (t : Nat) :
    (k + t, k) ∈ cells a b r ↔ t ≤ b k := by
  rw [mem_cells]
  simp only [Fits, Nat.min_eq_right (show k ≤ k + t by omega)] <;> omega

-- Last qualifying column plus one, or zero if none qualifies.
def cut (b : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => if i ≤ n + b n then n + 1 else cut b i n

private theorem cut_spec {r : Nat} {b : Nat → Nat} (db : DecOn r b)
    (i j : Nat) : ∀ n : Nat, n ≤ r →
      (j < cut b i n ↔ j < n ∧ i ≤ j + b j) := by
  intro n
  induction n with
  | zero => simp [cut]
  | succ n ih =>
    intro hr
    by_cases h : i ≤ n + b n
    · rw [cut, if_pos h]
      constructor
      · intro hj
        exact ⟨hj, Nat.le_trans h (endAnti db j n (by omega) (by omega))⟩
      · intro hh
        exact hh.1
    · rw [cut, if_neg h, ih (by omega)]
      constructor
      · intro hh
        rcases hh with ⟨hj, hv⟩
        exact ⟨by omega, hv⟩
      · intro hh
        rcases hh with ⟨hj, hv⟩
        have hn : j ≠ n := by
          intro e
          exact h (by simpa only [e] using hv)
        exact ⟨by omega, hv⟩

def rowLength (r : Nat) (a b : Nat → Nat) (i : Nat) : Nat :=
  if i < r then i + a i + 1 else cut b i r

-- Leg decrease alone already suffices for each row to be a prefix.
theorem row_spec (r : Nat) (a b : Nat → Nat) (db : DecOn r b) (i j : Nat) :
    (i, j) ∈ cells a b r ↔ j < rowLength r a b i := by
  rw [mem_cells]
  unfold rowLength
  by_cases h : i < r
  · rw [if_pos h]
    by_cases g : i ≤ j
    · simp only [Fits, Nat.min_eq_left g] <;> omega
    · have g' : j ≤ i := by omega
      have he := endAnti db j i g' h
      simp only [Fits, Nat.min_eq_right g'] <;> omega
  · rw [if_neg h, cut_spec db i j r (Nat.le_refl r)]
    by_cases g : j ≤ i
    · simp only [Fits, Nat.min_eq_right g] <;> omega
    · have g' : i ≤ j := by omega
      simp only [Fits, Nat.min_eq_left g'] <;> omega

def mass (a b : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => mass a b n + (a n + b n + 1)

theorem emitted_length (a b : Nat → Nat) (r : Nat) :
    (cells a b r).length = mass a b r := by
  induction r with
  | zero => rfl
  | succ n ih =>
    simp only [cells, mass, hookCells, List.length_append, List.length_map,
      List.length_range, ih] <;> omega

end FrobeniusInverse

#print axioms FrobeniusInverse.downclosed
#print axioms FrobeniusInverse.row_spec
#print axioms FrobeniusInverse.emitted_length
