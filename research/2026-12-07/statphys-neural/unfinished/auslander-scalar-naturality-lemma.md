**Scalar-identity lifting theorem.** Let \(R\) be a commutative ring, \(F,G:C\to R\text{-}\mathrm{Mod}\) functors, and \(U:R\text{-}\mathrm{Mod}\to\mathrm{Ab}\) the forgetful functor. Suppose that for each \(N\) and \(r\in R\) there is an arrow \(c_N(r):N\to N\) such that
\[
F(c_N(r))(x)=rx,\qquad G(c_N(r))(y)=ry.
\]
Then every natural transformation \(e:UF\Rightarrow UG\) lifts uniquely to a natural transformation \(F\Rightarrow G\). If \(e\) is a natural isomorphism, so is its lift.

Indeed, naturality at the **single endomorphism** \(c_N(r)\) gives
\[
e_N(rx)=e_N\bigl(F(c_N(r))(x)\bigr)
       =G(c_N(r))\bigl(e_N(x)\bigr)=r e_N(x).
\]
Together with additivity of \(e_N\), this proves linearity. The naturality squares for the lifted maps are the original equalities of functions, and the lift is unique because \(U\) is faithful. In the isomorphism case the argument also applies to \(e^{-1}\). In particular, the comparison must only be natural **after forgetting scalars**; requiring it to be a natural transformation in \(R\text{-}\mathrm{Mod}\) at the outset would assume the conclusion. No finite generation, functor additivity, or scalar law on *other* arrows is needed for this lifting step.

### Elementary Lean extraction

Here is a proposed definition, not a compilation claim. At one object, `s r` and `t r` stand for the two images of \(c_N(r)\), and `square` is precisely the specialization of naturality. Using additive endomorphisms rather than linear endomorphisms lets the elementary statement work even for left modules over a noncommutative semiring.

```lean
import Mathlib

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
```

### Exact instantiation in PR #55024

In `TauCeti/Algebra/Homology/BalancedTor/Transpose.lean`, take \(S\) to be the projective stable quotient functor, \(D=\mathrm{AuslanderReitenTranspose}(f)\), and \(T=(\mathrm{BalancedTor}\ R\ A\ 1)(D,-)\). At the left \(A\)-module \(N\), the inputs to the extraction are:

| Input | PR specialization |
|---|---|
| `e` | The private `stableHomAddEquivBalancedTorTranspose R hfπ hπ N`. |
| `s r` | \(\phi\mapsto\phi\mathbin{\gg}S(r\,1_N)\) on \(\operatorname{Hom}(SX,SN)\). This is **postcomposition**, since \(N\) is the target. |
| `hs` | \(S(r\,1_N)=r\,1_{SN}\) by `Functor.map_smul` and `CategoryTheory.Functor.map_id`; then `Linear.comp_smul` and `Category.comp_id` give \(\phi\mathbin{\gg}S(r\,1_N)=r\phi\). |
| `t r`, `ht` | \(T(r\,1_N)\), which equals \(r\,1_{T(N)}\) by the fixed-right-module `.Linear R` instance in `BalancedTor/Basic.lean`. Evaluation gives \(y\mapsto ry\). |
| `square` | The private `stableHomAddEquivBalancedTorTranspose_naturality` at \(g=r\,1_N\). |

This is the `map_smul'` proof of `TauCeti.stableHomLinearEquivBalancedTorTranspose`. It is the **private additive** naturality theorem that supplies the square, not the later public `TauCeti.stableHomLinearEquivBalancedTorTranspose_naturality`. Finiteness and projectivity of the presentation modules enter the construction of `e`, not its upgrade.

### Handedness and the centrality boundary

Write \(z=\mathrm{algebraMap}(R,A)(r)\). On a left \(A\)-module \(N\), the proposed scalar arrow is \(n\mapsto zn\). It is \(A\)-linear **exactly when** \((za-az)n=0\) for all \(a\in A,n\in N\), by comparing its value at \(an\) with \(a(zn)\). For this to work on *every* left module one needs and suffices that \(z\in Z(A)\): necessity follows by taking \(N={}_AA\) and \(n=1\). This is where `[CommRing R] [Algebra R A]` matters in the PR. It is not a commutativity requirement of the elementary square proof.

The fixed Tor argument is a **right** \(A\)-module: on \(P^*=\operatorname{Hom}_A(P,A)\) the action is \((d\cdot a)(p)=d(p)a\), as checked in the private `BalancedTorTranspose.dualAddEquiv_smul`. Precomposition \(d\mapsto d\circ f\) preserves that action, so its cokernel \(D\) is right-sided as required. In the varying left argument the tensor identity is
\[
m\otimes (zn)=(mz)\otimes n=r(m\otimes n).
\]
The fixed-right-module `.Linear R` instance in `TauCeti/LinearAlgebra/TensorProduct/Balanced/Functor.lean` uses `tensorHom_tmul` and `tmul_smul` on pure tensors; `BalancedTor/Basic.lean` obtains the derived instance via `inferInstanceAs` from `leftDerivedLeft`. The scalar on the **output** is its \(R\)-module scalar. No left \(A\)-action on the output, or \(A\)-linearity of the comparison, follows.

**Finite counterexample if one scalar identity is dropped.** Take \(k=\mathbf F_4\), \(F=\mathrm{Id}\) on finite-dimensional \(k\)-modules, and let \(G(V)\) have the same additive group as \(V\) but action \(a\star v=a^2v\). Set \(G(g)=g\); this is linear between the twisted modules since \(g(a^2v)=a^2g(v)\). The identity functions give a natural additive isomorphism \(UF\cong UG\). Yet at \(V=k\), for \(\omega\notin\mathbf F_2\), one has \(e_k(\omega\cdot1)=\omega\ne\omega^2=\omega\star e_k(1)\). Naturality still holds at \(\omega\,1_V\): its image under \(G\) acts by the *old* multiplication by \(\omega\), not by the target scalar \(\omega\star(-)\). Thus even naturality for **all** module maps cannot replace the target scalar-identity check made in the PR.