import Mathlib.Tactic

namespace PR55024Extraction

def linearEquivOfScalarSquares
    {R M N : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (e : M ≃+ N)
    (s : R → (M →+ M)) (t : R → (N →+ N))
    (hs : ∀ (r : R) (x : M), (s r) x = r • x)
    (ht : ∀ (r : R) (y : N), (t r) y = r • y)
    (square : ∀ (r : R) (x : M), e ((s r) x) = (t r) (e x)) :
    M ≃ₗ[R] N where
  __ := e
  map_smul' r x := by
    change e (r • x) = r • e x
    calc
      e (r • x) = e ((s r) x) :=
        congrArg (fun z : M => e z) (hs r x).symm
      _ = (t r) (e x) := square r x
      _ = r • e x := ht r (e x)

end PR55024Extraction

#print axioms PR55024Extraction.linearEquivOfScalarSquares
