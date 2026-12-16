import Std
namespace SeedUnion
variable {I : Type} (prev : I → I) (mask : Nat → I → Prop)
def run (seed : Nat → I → Prop) : Nat → I → Prop
  | 0, _ => False
  | t+1, i => mask t i ∧
    ((run seed t i ∨ seed t i) ∨ (run seed t (prev i) ∨ seed t (prev i)))
theorem union {K : Type} (u : K → Nat → I → Prop) (t : Nat) (i : I) :
    run prev mask (fun s j => ∃ k, u k s j) t i ↔ ∃ k, run prev mask (u k) t i := by
  induction t generalizing i with
  | zero => simp [run]
  | succ t ih =>
    simp only [run, ih]
    grind
end SeedUnion
