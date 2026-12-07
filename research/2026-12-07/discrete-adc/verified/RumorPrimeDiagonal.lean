import Mathlib.Tactic

/-!
# Partial termination results for the rumor recurrence A177356

Credit: Woomou.

Index zero stores the seed without reduction. The modulus used to produce
the value at positive index `k` is `n + k`.
-/

namespace Woomou.A177356

def rumorSeq (b n z0 : ℕ) : ℕ → ℕ
  | 0 => z0
  | k + 1 => b * rumorSeq b n z0 k % (n + k + 1)

@[simp] theorem rumorSeq_zero (b n z0 : ℕ) :
    rumorSeq b n z0 0 = z0 := rfl

theorem rumorSeq_succ (b n z0 k : ℕ) :
    rumorSeq b n z0 (k + 1) =
      b * rumorSeq b n z0 k % (n + k + 1) := rfl

def Terminates (b n z0 : ℕ) : Prop :=
  ∃ k : ℕ, rumorSeq b n z0 k = 0

/-! ## Bounds and absorption -/

theorem lt_modulus_succ (b n z0 k : ℕ) :
    rumorSeq b n z0 (k + 1) < n + k + 1 :=
  Nat.mod_lt _ (Nat.zero_lt_succ _)

theorem lt_modulus_of_pos {b n z0 k : ℕ} (hk : 0 < k) :
    rumorSeq b n z0 k < n + k := by
  cases k with
  | zero => omega
  | succ k => exact lt_modulus_succ b n z0 k

theorem lt_modulus_of_seed_lt {b n z0 : ℕ} (hs : z0 < n) (k : ℕ) :
    rumorSeq b n z0 k < n + k := by
  cases k with
  | zero => exact hs
  | succ k => exact lt_modulus_succ b n z0 k

/-- For injection into the first step, the seed may even equal `n`. -/
theorem lt_next_modulus {b n z0 : ℕ} (hs : z0 < n + 1) (k : ℕ) :
    rumorSeq b n z0 k < n + k + 1 := by
  cases k with
  | zero => exact hs
  | succ k =>
    exact lt_trans (lt_modulus_succ b n z0 k) (Nat.lt_succ_self _)

theorem zero_succ_iff (b n z0 k : ℕ) :
    rumorSeq b n z0 (k + 1) = 0 ↔
      n + k + 1 ∣ b * rumorSeq b n z0 k := by
  change b * rumorSeq b n z0 k % (n + k + 1) = 0 ↔ _
  exact ⟨Nat.dvd_of_mod_eq_zero, Nat.mod_eq_zero_of_dvd⟩

theorem zero_add {b n z0 k : ℕ} (h : rumorSeq b n z0 k = 0) (t : ℕ) :
    rumorSeq b n z0 (k + t) = 0 := by
  induction t with
  | zero => exact h
  | succ t ih =>
    change b * rumorSeq b n z0 (k + t) % (n + (k + t) + 1) = 0
    simp [ih]

theorem zero_of_le {b n z0 k j : ℕ}
    (h : rumorSeq b n z0 k = 0) (hkj : k ≤ j) :
    rumorSeq b n z0 j = 0 := by
  calc
    rumorSeq b n z0 j = rumorSeq b n z0 (k + (j - k)) :=
      congrArg (rumorSeq b n z0) (by omega)
    _ = 0 := zero_add h _

@[simp] theorem zero_seed (b n k : ℕ) : rumorSeq b n 0 k = 0 := by
  exact zero_of_le (k := 0) rfl (Nat.zero_le k)

/-! ## Which moduli are actually used? -/

theorem step_modulus_occurs_iff (n m : ℕ) :
    (∃ k : ℕ, n + k + 1 = m) ↔ n < m := by
  constructor
  · rintro ⟨k, hk⟩
    omega
  · intro h
    exact ⟨m - n - 1, by omega⟩

/-- Any future modulus dividing the base kills every seed. -/
theorem zero_at_divisor {b n m : ℕ} (z0 : ℕ)
    (hm : n < m) (hd : m ∣ b) :
    rumorSeq b n z0 (m - n) = 0 := by
  obtain ⟨k, hk⟩ := (step_modulus_occurs_iff n m).2 hm
  have hi : m - n = k + 1 := by omega
  rw [hi, zero_succ_iff, hk]
  exact dvd_mul_of_dvd_left hd _

theorem zero_at_base {b n : ℕ} (z0 : ℕ) (hn : n < b) :
    rumorSeq b n z0 (b - n) = 0 :=
  zero_at_divisor z0 hn (dvd_refl b)

theorem terminates_of_offset_lt_base {b n : ℕ} (z0 : ℕ) (hn : n < b) :
    Terminates b n z0 :=
  ⟨b - n, zero_at_base z0 hn⟩

theorem zero_from_base {b n k : ℕ} (z0 : ℕ) (hn : n < b)
    (hk : b - n ≤ k) :
    rumorSeq b n z0 k = 0 :=
  zero_of_le (zero_at_base z0 hn) hk

/-- Why `n ≤ b` cannot replace `n < b` in `zero_at_base`. -/
theorem diagonal_at_base_index (b z0 : ℕ) :
    rumorSeq b b z0 (b - b) = z0 := by
  simp

/-! ## Restarting and reducing to a single possible survivor -/

theorem restart (b n z0 t r : ℕ) :
    rumorSeq b n z0 (t + r) =
      rumorSeq b (n + t) (rumorSeq b n z0 t) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change
      b * rumorSeq b n z0 (t + r) % (n + (t + r) + 1) =
        b * rumorSeq b (n + t) (rumorSeq b n z0 t) r % ((n + t) + r + 1)
    rw [ih, Nat.add_assoc n t r]

theorem terminates_restart_iff (b n z0 t : ℕ) :
    Terminates b (n + t) (rumorSeq b n z0 t) ↔ Terminates b n z0 := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨t + r, (restart b n z0 t r).trans hr⟩
  · rintro ⟨r, hr⟩
    exact ⟨r, (restart b n z0 t r).symm.trans (zero_of_le hr (by omega))⟩

/-- At modulus `b*c`, the previous state need only be known modulo `c`. -/
theorem at_multiple {b n c : ℕ} (z0 : ℕ) (hn : n < b * c) :
    rumorSeq b n z0 (b * c - n) =
      b * (rumorSeq b n z0 (b * c - n - 1) % c) := by
  let k := b * c - n - 1
  have hi : b * c - n = k + 1 := by
    dsimp [k]
    omega
  calc
    rumorSeq b n z0 (b * c - n) = rumorSeq b n z0 (k + 1) :=
      congrArg (rumorSeq b n z0) hi
    _ = b * rumorSeq b n z0 k % (n + k + 1) := rfl
    _ = b * (rumorSeq b n z0 k % c) := by
      rw [show n + k + 1 = b * c by omega, Nat.mul_mod_mul_left]

theorem at_double {b n : ℕ} (z0 : ℕ) (hn : n < b * 2) :
    rumorSeq b n z0 (b * 2 - n) = 0 ∨
    rumorSeq b n z0 (b * 2 - n) = b := by
  have he := at_multiple z0 hn
  rcases (show rumorSeq b n z0 (b * 2 - n - 1) % 2 = 0 ∨
               rumorSeq b n z0 (b * 2 - n - 1) % 2 = 1 by omega) with h | h
  · exact Or.inl (by simpa only [h, Nat.mul_zero] using he)
  · exact Or.inr (by simpa only [h, Nat.mul_one] using he)

/-- Sufficient for *all* offsets strictly before `2b`, not only `n = b`. -/
theorem terminates_of_double {b n : ℕ} (z0 : ℕ) (hn : n < b * 2)
    (hs : Terminates b (b * 2) b) :
    Terminates b n z0 := by
  rcases at_double z0 hn with h | h
  · exact ⟨_, h⟩
  · apply (terminates_restart_iff b n z0 (b * 2 - n)).mp
    simpa only [h, show n + (b * 2 - n) = b * 2 by omega] using hs

/-! ## For prime bases the survivor is genuinely reachable from the diagonal -/

private theorem not_dvd_between {p m : ℕ} (h₁ : p < m) (h₂ : m < p + p) :
    ¬ p ∣ m := by
  rintro ⟨a, ha⟩
  by_cases h : a ≤ 1
  · have hc := Nat.mul_le_mul_left p h
    rw [Nat.mul_one] at hc
    omega
  · have hc := Nat.mul_le_mul_left p (show 2 ≤ a by omega)
    omega

/-- Multiplication by a prime cannot merge two residues at a modulus
not divisible by that prime. Proof by comparing the two quotients. -/
private theorem no_collision_lt {p m x y : ℕ}
    (hp : p.Prime) (hm : ¬ p ∣ m) (hxy : x < y) (hy : y < m) :
    p * x % m ≠ p * y % m := by
  intro hr
  obtain ⟨d, hd⟩ : ∃ d : ℕ, y = x + d := ⟨y - x, by omega⟩
  have hq : p * x / m ≤ p * y / m :=
    Nat.div_le_div_right (Nat.mul_le_mul_left p hxy.le)
  obtain ⟨c, hc⟩ : ∃ c : ℕ, p * y / m = p * x / m + c :=
    ⟨p * y / m - p * x / m, by omega⟩
  have ex := Nat.mod_add_div (p * x) m
  have ey := Nat.mod_add_div (p * y) m
  rw [← hr, hc, Nat.mul_add] at ey
  have hmul : p * y = p * x + p * d := by rw [hd, Nat.mul_add]
  have he : m * c = p * d := by omega
  have hpc : p ∣ c :=
    (hp.dvd_mul.mp (show p ∣ m * c from ⟨d, he⟩)).resolve_left hm
  have hb : p * y / m < p :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).2
      (Nat.mul_lt_mul_of_pos_left hy hp.pos)
  by_cases hz : c = 0
  · have hzero : m * c = 0 := by simp [hz]
    have hpos := Nat.mul_pos hp.pos (show 0 < d by omega)
    omega
  · have hle := Nat.le_of_dvd (show 0 < c by omega) hpc
    have hcq : c ≤ p*y/m := by
      calc
        c ≤ p*x/m+c := Nat.le_add_left _ _
        _ = p*y/m := hc.symm
    exact (not_lt_of_ge hle) (lt_of_le_of_lt hcq hb)

/-- Start at offset `p` with seeds `0,...,p`. None of these `p+1`
trajectories merge before the step using modulus `2p`. -/
theorem prime_diagonal_injective {p : ℕ} (hp : p.Prime)
    (k : ℕ) (hk : k < p) :
    Function.Injective (fun i : Fin (p + 1) => rumorSeq p p i.val k) := by
  induction k with
  | zero =>
    intro i j hij
    exact Fin.ext hij
  | succ k ih =>
    intro i j hij
    apply ih (by omega)
    have hm : ¬ p ∣ p + k + 1 := not_dvd_between (by omega) (by omega)
    have hi := lt_next_modulus (b := p) (n := p) i.isLt k
    have hj := lt_next_modulus (b := p) (n := p) j.isLt k
    change p * rumorSeq p p i.val k % (p + k + 1) =
           p * rumorSeq p p j.val k % (p + k + 1) at hij
    rcases lt_trichotomy (rumorSeq p p i.val k) (rumorSeq p p j.val k) with
      h | h | h
    · exact (no_collision_lt hp hm h hj hij).elim
    · exact h
    · exact (no_collision_lt hp hm h hi hij.symm).elim

/-- If every state just before modulus `2p` were even, halving would
inject `Fin (p+1)` into `Fin p`. Thus some seed gives the nonzero survivor. -/
theorem prime_diagonal_survivor {p : ℕ} (hp : p.Prime) :
    ∃ i : Fin (p + 1), rumorSeq p p i.val p = p := by
  have hp2 := hp.two_le
  let t := p - 1
  have ht : t + 1 = p := by dsimp [t]; omega
  let f : Fin (p + 1) → ℕ := fun i => rumorSeq p p i.val t
  have hf : Function.Injective f :=
    prime_diagonal_injective hp t (by omega)
  have hlt (i : Fin (p + 1)) : f i < p * 2 := by
    have hi := lt_next_modulus (b := p) (n := p) i.isLt t
    change rumorSeq p p i.val t < p * 2
    omega
  by_contra hn
  have heven (i : Fin (p + 1)) : f i % 2 = 0 := by
    by_contra h
    have hone : f i % 2 = 1 := by omega
    apply hn
    refine ⟨i, ?_⟩
    calc
      rumorSeq p p i.val p = rumorSeq p p i.val (t + 1) :=
        congrArg (rumorSeq p p i.val) ht.symm
      _ = p * (f i % 2) := by
        change p * f i % (p + t + 1) = p * (f i % 2)
        rw [show p + t + 1 = p * 2 by omega, Nat.mul_mod_mul_left]
      _ = p := by rw [hone, Nat.mul_one]
  let g : Fin (p + 1) → Fin p :=
    fun i => ⟨f i / 2, by have hi := hlt i; omega⟩
  have hg : Function.Injective g := by
    intro i j hij
    have hdiv : f i / 2 = f j / 2 := congrArg Fin.val hij
    apply hf
    have hi := heven i
    have hj := heven j
    omega
  have hcard := Fintype.card_le_of_injective g hg
  simp at hcard <;> omega

/-- Exact single-orbit reduction for the requested range at a prime base.
This equivalence does not assert that the orbit on the right terminates. -/
theorem prime_small_offsets_iff {p : ℕ} (hp : p.Prime) :
    (∀ n z0 : ℕ, 0 < n → n ≤ p → Terminates p n z0) ↔
      Terminates p (p * 2) p := by
  constructor
  · intro hall
    obtain ⟨i, hi⟩ := prime_diagonal_survivor hp
    have hr := (terminates_restart_iff p p i.val p).2
      (hall p i.val hp.pos (Nat.le_refl p))
    simpa only [hi, Nat.mul_two] using hr
  · intro hs n z0 _hn hnp
    exact terminates_of_double z0 (by have := hp.pos; omega) hs

end Woomou.A177356

#print axioms Woomou.A177356.prime_small_offsets_iff
#print axioms Woomou.A177356.prime_diagonal_survivor
