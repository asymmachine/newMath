import Mathlib.Tactic
import Mathlib.Combinatorics.Enumerative.DoubleCounting

namespace IndependentFiniteDegree
open scoped BigOperators

theorem pair_family_card_le_vertices {α : Type*} [DecidableEq α]
    (V : Finset α) (F : Finset (Finset α))
    (hsub : ∀ e ∈ F, e ⊆ V)
    (hcard : ∀ e ∈ F, e.card = 2)
    (hdegree : ∀ v ∈ V, (F.filter (fun e => v ∈ e)).card ≤ 2) :
    F.card ≤ V.card := by
  have h := Finset.card_nsmul_le_card_nsmul
    (r := fun (e : Finset α) (v : α) => v ∈ e) (s := F) (t := V)
    (m := (2 : ℕ)) (n := (2 : ℕ))
    (by
      intro e he
      have heq : V.bipartiteAbove (fun (e : Finset α) (v : α) => v ∈ e) e = e := by
        ext v
        simp only [Finset.bipartiteAbove, Finset.mem_filter]
        exact ⟨fun hv => hv.2, fun hv => ⟨hsub e he hv, hv⟩⟩
      simpa [heq, hcard e he])
    (by
      intro v hv
      exact hdegree v hv)
  exact Nat.le_of_mul_le_mul_right h (by decide)

#print axioms pair_family_card_le_vertices
end IndependentFiniteDegree
