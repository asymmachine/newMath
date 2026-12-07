The witness is \(s=(0,0)\), \(t=(0,1)\), in **(visible, hidden)** order. Both have joint mass \(1/6\). In the forward scan, drawing hidden bit \(1\) and then visible bit \(0\) has probability \((1/2)(1/4)=1/8\). In the reverse transition **of the same scan**, drawing hidden bit \(0\) and then visible bit \(0\) has probability \((1/2)(1/2)=1/4\). Thus the stationary fluxes are \(1/48\) and \(1/24\). The module also shows what *does* reverse the flux: applying the blocks in the opposite order (`reverse_scan_flux`).

**`RBMStandardPair.lean`** — target: Lean 4.33.1. It uses `Rat` and imports only `Std`. No compilation log is available; I am not claiming a checked build.

```lean
import Std

namespace RBMStandardPair

-- State order throughout: (v,h) = 00, 01, 10, 11.
abbrev State := Bool × Bool
abbrev PairKernel := State → State → Rat

def sumPair (f : State → Rat) : Rat :=
  f (false, false) + f (false, true) +
  f (true, false) + f (true, true)

def IsLaw (p : State → Rat) : Prop :=
  (∀ s, 0 ≤ p s) ∧ sumPair p = 1

def DetailedBalance {α : Type} (p : α → Rat) (K : α → α → Rat) : Prop :=
  ∀ s t, p s * K s t = p t * K t s

-- Row convention: first A, then B.
def thenPair (A B : PairKernel) (s t : State) : Rat :=
  sumPair (fun u => A s u * B u t)

-- Reduces a universal pointwise check to exactly four closed checks.
private theorem forall_state (P : State → Prop) :
    (∀ s, P s) ↔
      P (false, false) ∧ P (false, true) ∧
      P (true, false) ∧ P (true, true) := by
  constructor
  · intro hp
    exact ⟨hp _, hp _, hp _, hp _⟩
  · intro hs s
    rcases hs with ⟨h00, h01, h10, h11⟩
    rcases s with ⟨v, h⟩
    cases v <;> cases h <;> assumption

-- Rational input from the standard example: Boltzmann weights 1,1,1,3.
def joint : State → Rat
  | (true, true) => 3 / 6
  | _            => 1 / 6

theorem joint_law : IsLaw joint := by
  simp only [IsLaw, forall_state] <;> decide

def visibleMass (v : Bool) : Rat :=
  joint (v, false) + joint (v, true)

def hiddenMass (h : Bool) : Rat :=
  joint (false, h) + joint (true, h)

theorem marginals :
    visibleMass false = 1 / 3 ∧ visibleMass true = 2 / 3 ∧
    hiddenMass false = 1 / 3 ∧ hiddenMass true = 2 / 3 := by
  decide

-- C(conditioning bit, new bit). The layers have the same table here.
def C : Bool → Bool → Rat
  | false, _     => 1 / 2
  | true,  false => 1 / 4
  | true,  true  => 3 / 4

-- Check both interpretations of C against the actual joint masses.
theorem conditional_factorizations (v h : Bool) :
    joint (v, h) = visibleMass v * C v h ∧
    joint (v, h) = hiddenMass h * C h v := by
  cases v <;> cases h <;> decide

def hiddenUpdate (s t : State) : Rat :=
  if t.1 = s.1 then C s.1 t.2 else 0

def visibleUpdate (s t : State) : Rat :=
  if t.2 = s.2 then C s.2 t.1 else 0

theorem hidden_rows : ∀ s, IsLaw (hiddenUpdate s) := by
  simp only [IsLaw, forall_state] <;> decide

theorem visible_rows : ∀ s, IsLaw (visibleUpdate s) := by
  simp only [IsLaw, forall_state] <;> decide

theorem hidden_reversible : DetailedBalance joint hiddenUpdate := by
  simp only [DetailedBalance, forall_state] <;> decide

theorem visible_update_reversible : DetailedBalance joint visibleUpdate := by
  simp only [DetailedBalance, forall_state] <;> decide

-- The new hidden bit t.2 is used in BOTH factors.
def scan (s t : State) : Rat :=
  C s.1 t.2 * C t.2 t.1

-- Verify the product formula against matrix multiplication on pairs.
theorem scan_composition : ∀ s t, scan s t = thenPair hiddenUpdate visibleUpdate s t := by
  simp only [forall_state] <;> decide

theorem scan_rows : ∀ s, IsLaw (scan s) := by
  simp only [IsLaw, forall_state] <;> decide

-- Incoming joint flux, summed separately for each destination.
theorem scan_stationary :
    ∀ t, sumPair (fun s => joint s * scan s t) = joint t := by
  simp only [forall_state] <;> decide

-- Reversing the order of the two updates gives the time-reversed flux.
theorem reverse_scan_flux :
    ∀ s t, joint s * scan s t =
      joint t * thenPair visibleUpdate hiddenUpdate t s := by
  simp only [forall_state] <;> decide

theorem flux_00_01 :
    joint (false, false) * scan (false, false) (false, true) = 1 / 48 := by
  decide

theorem flux_01_00 :
    joint (false, true) * scan (false, true) (false, false) = 1 / 24 := by
  decide

theorem scan_not_reversible : ¬ DetailedBalance joint scan := by
  intro hb
  have hne : (1 / 48 : Rat) ≠ 1 / 24 := by decide
  apply hne
  calc
    (1 / 48 : Rat) = joint (false, false) * scan (false, false) (false, true) :=
      flux_00_01.symm
    _ = joint (false, true) * scan (false, true) (false, false) :=
      hb (false, false) (false, true)
    _ = 1 / 24 := flux_01_00

-- The visible kernel, not the visible-update kernel on pairs.
def Q (v w : Bool) : Rat :=
  C v false * C false w + C v true * C true w

-- Sum over the destination hidden bit. No assumption on the old h is needed.
theorem scan_visible_projection (v h w : Bool) :
    scan (v, h) (w, false) + scan (v, h) (w, true) = Q v w := by
  rfl

theorem Q_table :
    Q false false = 3 / 8 ∧ Q false true = 5 / 8 ∧
    Q true false = 5 / 16 ∧ Q true true = 11 / 16 := by
  decide

theorem Q_rows (v : Bool) :
    (∀ w, 0 ≤ Q v w) ∧ Q v false + Q v true = 1 := by
  constructor
  · intro w
    cases v <;> cases w <;> decide
  · cases v <;> decide

theorem visible_chain_reversible : DetailedBalance visibleMass Q := by
  intro v w
  cases v <;> cases w <;> decide

end RBMStandardPair
```

The source correspondence is at the level of **singleton masses**. In the supplied `BlockGibbs.lean` diff, namespace `TauCeti.RestrictedBoltzmannMachine`, the scan formula is `visibleUpdate_comp_hiddenUpdate_singleton`; the block results are `isReversible_hiddenUpdate` and `isReversible_visibleUpdate`; the distinct pair-chain conclusions are `invariant_visibleUpdate_comp_hiddenUpdate` and `not_isReversible_visibleUpdate_comp_hiddenUpdate`. On the visible side, `scan_visible_projection` connects the pair calculation to the matrix in `RBMStandardVisible.conditional_square`, whose balance statement is `RBMStandardVisible.detailed_balance`. The module takes the weights from roadmap §1.1 as rational input; it does not assume, or purport to formalize, a coercion from these tables to Tau Ceti’s measure-valued kernels.