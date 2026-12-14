import Mathmatica.OrbitCost

/-! Exact deterministic communication cost of projecting a strip of copy constraints.
One packet per round, public sender determined by earlier packets, output on the right.
Local computation is free. Words of width n are naturals below 2^n. -/
namespace BoundaryCapacity

def row : Nat → Bool → Bool → Prop
  | 0, a, b => a = b
  | d+1, a, b => ∃ c, a = c ∧ row d c b

theorem project (d : Nat) (a b : Bool) : row d a b ↔ a = b := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih => simp [row, ih]

def strip (n d x y : Nat) : Prop :=
  ∀ i < n, row d (x.testBit i) (y.testBit i)

theorem eliminate {n x y : Nat} (d : Nat) (hx : x < 2^n) (hy : y < 2^n) :
    strip n d x y ↔ x = y := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < n
    · exact (project _ _ _).mp (h i hi)
    · have le := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_not_gt hi)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx le),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy le)]
  · rintro rfl i _
    exact (project _ _ _).mpr rfl

/-- Eliminate the shared column when joining strips horizontally. -/
theorem glue {n x y : Nat} (d e : Nat) (hx : x < 2^n) (hy : y < 2^n) :
    strip n (d+e) x y ↔ ∃ z < 2^n, strip n d x z ∧ strip n e z y := by
  rw [eliminate _ hx hy]
  constructor
  · rintro rfl
    exact ⟨x,hx,(eliminate _ hx hx).mpr rfl,(eliminate _ hx hx).mpr rfl⟩
  · rintro ⟨z,hz,left,right⟩
    exact ((eliminate _ hx hz).mp left).trans ((eliminate _ hz hy).mp right)

private theorem capacity {N K : Nat} (f : Nat → Nat)
    (bound : ∀ i < N, f i < K)
    (inj : ∀ i < N, ∀ j < N, f i = f j → i = j) : N ≤ K := by
  have nd : ((List.range N).map f).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun {i j} hi hj ne e =>
      ne (inj i (List.mem_range.mp hi) j (List.mem_range.mp hj) e)) List.nodup_range
  have sub : (List.range N).map f ⊆ List.range K := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact List.mem_range.mpr (bound i (List.mem_range.mp hi))
  simpa using OrbitCost.nodup_length_le nd sub

/-- An arbitrary exact block summary, including nonlinear encodings. -/
theorem summary_iff (n d K : Nat) :
    (∃ E : Nat → Nat, ∃ D : Nat → Nat → Prop, (∀ x < 2^n, E x < K) ∧
      ∀ x < 2^n, ∀ y < 2^n, D (E x) y ↔ strip n d x y) ↔ 2^n ≤ K := by
  constructor
  · rintro ⟨E,D,bound,ok⟩
    apply capacity E bound
    intro i hi j hj e
    apply (eliminate d hi hj).mp
    rw [← ok i hi j hj, e, ok j hj j hj, eliminate d hj hj]
  · intro h
    exact ⟨id, strip n d, fun _ hx => Nat.lt_of_lt_of_le hx h, fun _ _ _ _ => Iff.rfl⟩

inductive Protocol (q : Nat) (α : Type) : Nat → Type where
  | out (read : Nat → α) : Protocol q α 0
  | send {t} (left : Bool) (msg : Nat → Fin q) (next : Fin q → Protocol q α t) :
      Protocol q α (t+1)

namespace Protocol
variable {α : Type} {q t : Nat}

def run {t : Nat} : Protocol q α t → Nat → Nat → α
  | .out read, _, y => read y
  | .send left msg next, x, y => run (next (msg (if left then x else y))) x y

def trace {t : Nat} : Protocol q α t → Nat → Nat → Nat
  | .out _, _, _ => 0
  | .send left msg next, x, y =>
    let a := msg (if left then x else y)
    a.val + q * trace (next a) x y

theorem bounded (P : Protocol q α t) (x y : Nat) : P.trace x y < q^t := by
  induction P with
  | out => exact Nat.zero_lt_one
  | @send t left msg next ih =>
    let a := msg (if left then x else y)
    change a.val + q * (next a).trace x y < q^(t+1)
    rw [Nat.pow_succ, Nat.mul_comm (q^t)]
    have h := Nat.mul_le_mul_left q (Nat.succ_le_of_lt (ih a))
    rw [Nat.mul_succ] at h
    have := a.isLt
    omega

private theorem unpack {a b : Fin q} {u v : Nat}
    (h : a.val + q*u = b.val + q*v) : a = b ∧ u = v := by
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  have e := congrArg (fun z => z % q) h
  have f := congrArg (fun z => z / q) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at e
  simp only [Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt a.isLt, Nat.div_eq_of_lt b.isLt,
    Nat.zero_add] at f
  exact ⟨Fin.ext e, f⟩

/-- Equal transcripts force the crossed input to give the same right-hand output. -/
theorem rectangle (P : Protocol q α t) (x y u v : Nat)
    (h : P.trace x y = P.trace u v) : P.run x v = P.run u v := by
  induction P with
  | out => rfl
  | send left msg next ih =>
    cases left <;> simp only [trace, run, Bool.false_eq_true, ↓reduceIte] at h ⊢
    · obtain ⟨e,_⟩ := unpack h
      rw [e] at h
      exact ih _ (unpack h).2
    · obtain ⟨e,_⟩ := unpack h
      rw [e] at h ⊢
      exact ih _ (unpack h).2

/-- Construct the upper bound by sending the low digit, then the quotient. -/
theorem transmit (q t : Nat) (pos : 0 < q) (g : Nat → Nat) (D : Nat → Nat → α) :
    ∃ P : Protocol q α t, ∀ x y, g x < q^t → P.run x y = D (g x) y := by
  induction t generalizing g D with
  | zero =>
    refine ⟨.out (D 0), fun x y h => ?_⟩
    rw [Nat.pow_zero] at h
    rw [run, show g x = 0 by omega]
  | succ t ih =>
    let msg (x : Nat) : Fin q := ⟨g x % q, Nat.mod_lt _ pos⟩
    have branches (a : Fin q) := ih (fun x => g x / q) (fun z y => D (a.val + q*z) y)
    refine ⟨.send true msg (fun a => (branches a).choose), fun x y h => ?_⟩
    rw [Nat.pow_succ] at h
    change (branches (msg x)).choose.run x y = _
    rw [(branches (msg x)).choose_spec x y ((Nat.div_lt_iff_lt_mul pos).mpr h)]
    exact congrArg (fun z => D z y) (Nat.mod_add_div (g x) q)

end Protocol

/-- Local preprocessing may depend arbitrarily on one party's own word. -/
def Solves (n d : Nat) (L R : Nat → Nat) {q t} (P : Protocol q Bool t) : Prop :=
  ∀ x < 2^n, ∀ y < 2^n, P.run (L x) (R y) = true ↔ strip n d x y

theorem local_lower {n d b t : Nat} {L R : Nat → Nat} {P : Protocol (2^b) Bool t}
    (ok : Solves n d L R P) : n ≤ b*t := by
  have h : 2^n ≤ (2^b)^t := by
    apply capacity (fun i => P.trace (L i) (R i)) (fun i _ => P.bounded _ _)
    intro i hi j hj eq
    apply (eliminate d hi hj).mp
    rw [← ok i hi j hj, P.rectangle _ _ _ _ eq, ok j hj j hj, eliminate d hj hj]
  rw [← Nat.pow_mul] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

/-- Local reversible basis changes preserve the exact feasible region. -/
theorem optimal (n d b t : Nat) (L R Linv Rinv : Nat → Nat)
    (hl : ∀ x < 2^n, Linv (L x) = x) (hr : ∀ y < 2^n, Rinv (R y) = y) :
    (∃ P : Protocol (2^b) Bool t, Solves n d L R P) ↔ n ≤ b*t := by
  constructor
  · rintro ⟨P,ok⟩
    exact local_lower ok
  · intro h
    obtain ⟨P,ok⟩ := Protocol.transmit (2^b) t (Nat.two_pow_pos _) Linv
      (fun x y => decide (x = Rinv y))
    refine ⟨P, fun x hx y hy => ?_⟩
    have bound : Linv (L x) < (2^b)^t := by
      rw [hl x hx, ← Nat.pow_mul]
      exact Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) h)
    rw [ok _ _ bound, hl x hx, hr y hy, decide_eq_true_eq, eliminate d hx hy]

/-- Square blocks at doubling scale k. Width grows with the side, not the area. -/
theorem square (k b t : Nat) :
    (∃ P : Protocol (2^b) Bool t, Solves (2^k) (2^k) id id P) ↔ 2^k ≤ b*t :=
  optimal _ _ _ _ id id id id (fun _ _ => rfl) (fun _ _ => rfl)

/-- The joint GF(2) shear (x,y) ↦ (x,x xor y) is an involution on n-bit pairs. -/
theorem shear {n x y : Nat} (hx : x < 2^n) (hy : y < 2^n) :
    (x ^^^ y) < 2^n ∧ (x ^^^ (x ^^^ y)) = y := by
  exact ⟨Nat.xor_lt_two_pow hx hy, by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]⟩

theorem xor_zero (x y : Nat) : (x ^^^ y) = 0 ↔ x = y := by
  constructor
  · intro h
    have e := congrArg (fun z => x ^^^ z) h
    simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] at e
    exact e.symm
  · rintro rfl
    exact Nat.xor_self _

/-- Zero rounds suffice after the mixed coordinate has been supplied. -/
theorem mixed_free (n d b : Nat) :
    ∃ P : Protocol (2^b) Bool 0, ∀ x < 2^n, ∀ y < 2^n,
      P.run x (x ^^^ y) = true ↔ strip n d x y := by
  refine ⟨.out (fun z => decide (z = 0)), fun x hx y hy => ?_⟩
  rw [Protocol.run, decide_eq_true_eq, xor_zero, eliminate d hx hy]


/-- Charge for actually delivering the mixed coordinate to the right side. -/
theorem shear_cost (n b t : Nat) :
    (∃ P : Protocol (2^b) Nat t, ∀ x < 2^n, ∀ y < 2^n,
      P.run x y = (x ^^^ y)) ↔ n ≤ b*t := by
  constructor
  · rintro ⟨P,ok⟩
    have h : 2^n ≤ (2^b)^t := by
      apply capacity (fun i => P.trace i 0) (fun i _ => P.bounded _ _)
      intro i hi j hj eq
      have e := P.rectangle i 0 j 0 eq
      rw [ok i hi 0 (Nat.two_pow_pos _), ok j hj 0 (Nat.two_pow_pos _),
        Nat.xor_zero, Nat.xor_zero] at e
      exact e
    rw [← Nat.pow_mul] at h
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  · intro h
    obtain ⟨P,ok⟩ := Protocol.transmit (2^b) t (Nat.two_pow_pos _) id Nat.xor
    refine ⟨P, fun x hx y _ => ok x y ?_⟩
    rw [← Nat.pow_mul]
    exact Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) h)


namespace Protocol
variable {q s t : Nat}

/-- At each leaf both parties know the transcript, so they can use different
local recodings at different leaves without any extra communication. -/
theorem recode (P : Protocol q Bool t) (L R : Nat → Nat) :
    ∃ Q : Protocol q Bool t, ∀ x y, Q.run x y = P.run (L x) (R y) := by
  induction P with
  | out read => exact ⟨.out (read ∘ R), fun _ _ => rfl⟩
  | send left msg next ih =>
    refine ⟨.send left (msg ∘ (if left then L else R)) (fun a => (ih a).choose), ?_⟩
    intro x y
    cases left
    · exact (ih (msg (R y))).choose_spec x y
    · exact (ih (msg (L x))).choose_spec x y

/-- The first stage can return an arbitrary right-hand coordinate. Both sides
can also use the entire first transcript, which is represented by the branch. -/
theorem compose (P : Protocol q Nat s) (Q : Protocol q Bool t)
    (L R : Nat → Nat → Nat) :
    ∃ U : Protocol q Bool (t+s), ∀ x y,
      U.run x y = Q.run (L (P.trace x y) x) (R (P.trace x y) (P.run x y)) := by
  induction P generalizing L R with
  | out read => exact recode Q (L 0) (R 0 ∘ read)
  | send left msg next ih =>
    have branch (a : Fin q) := ih a (fun z => L (a.val + q*z)) (fun z => R (a.val + q*z))
    refine ⟨.send left msg (fun a => (branch a).choose), fun x y => ?_⟩
    exact (branch (msg (if left then x else y))).choose_spec x y
end Protocol

/-- Total packet capacity counts both preprocessing and decision rounds. -/
theorem staged_lower (n d b s t : Nat) (P : Protocol (2^b) Nat s)
    (Q : Protocol (2^b) Bool t) (L R : Nat → Nat → Nat)
    (ok : ∀ x < 2^n, ∀ y < 2^n,
      Q.run (L (P.trace x y) x) (R (P.trace x y) (P.run x y)) = true ↔ strip n d x y) :
    n ≤ b*s + b*t := by
  obtain ⟨U,hu⟩ := P.compose Q L R
  have sol : Solves n d id id U := by
    intro x hx y hy
    change U.run x y = true ↔ strip n d x y
    rw [hu, ok x hx y hy]
  rw [Nat.add_comm, ← Nat.mul_add]
  exact local_lower sol
end BoundaryCapacity
