**Verdict:** In the supplied diff for PR #55024, identified as head `2ee9f073cad71d127a406b8212e14e13526c5620`, the statement is the Auslander–Bridger formula with the correct handedness and hypotheses. I find no mathematical blocker. The proof imports the substantive **categorical** formula, but none of the comparison isomorphisms in the diff assumes the **ring** formula. I found one inaccurate explanation of scalar actions in a proof comment; the proof itself uses the correct identity.

This is a source audit of the supplied snapshot, not an independent fetch of the live head, a Lean compilation, or a transitive audit of the imports.

### Audit of the code

1. **Left modules, right duals, and the two naturality checks.** Put \(C=\mathrm{SingleObj}(A^{\mathrm{op}})\). An additive presheaf on \(C\) has the correct variance for a **left** \(A\)-module. The decisive check is not the name of the equivalence: `dualAddEquiv_hom_app` computes the image of \(d:P\to A\) at \(p\) as \(\operatorname{op}(d(p))\). Postcomposing this value with \(b=\operatorname{op}(a)\) in \(C\) gives
   \[
   b\,\operatorname{op}(d(p))=\operatorname{op}(d(p)a).
   \]
   This is precisely the **right** action on \(\operatorname{Hom}_A(P,A)\), as checked by `dualAddEquiv_smul`. Separately, `dualAddEquiv_lcomp` identifies `f.lcomp Aᵐᵒᵖ A` with \(d\mapsto d\circ f\). Thus `dualIso_hom_naturality` identifies the *arrow* \(P_0^*\to P_1^*\), not just its source and target up to unrelated isomorphisms. That distinction is essential to taking its cokernel.

2. **Finiteness and exactness.** `proj_obj` supplies both parts of `proj_iff`: it transports projectivity using `ModuleCat.projective_moduleCatEquivModCat_functor_obj_iff`, and finite generation using `ModuleCat.isFinitelyGeneratedFunctor_moduleCatEquivModCat_iff`. These hypotheses are on \(P_0,P_1\), not on \(N\). There is no monicity hypothesis on \(f\), no projectivity hypothesis on its image, and no assumption that \(A\) is Noetherian.

   The two cokernel comparisons have different justifications. In `cokernelIso`, `Function.Exact f π` gives \(\operatorname{im}f=\ker\pi\); `Function.Surjective π` makes **\(X\)**, rather than just \(\operatorname{im}\pi\), the cokernel. `ModuleCat.isColimitCokernelCofork` uses both. The inverse of the colimit-point comparison followed by `PreservesCokernel.iso` has the required direction \(E(X)\simeq\operatorname{coker}E(f)\). In `transposeIso`, the corresponding inputs are `AuslanderReitenTranspose.ker_mk` and `AuslanderReitenTranspose.mk_surjective` for the **dual** arrow. Here there is a further `cokernel.mapIso` justified by `dualIso_hom_naturality`. Neither construction uses stable Hom or Tor.

3. **The stable quotient and the imported formula.** `TauCeti.ExactStructure.abelian_projectiveStableIdeal_eq_comap` checks the ideal for **all** projectives. In the reflection direction, a factorization through \(Q\) in the target category is pulled back through \(e^{-1}Q\): inserting the inverse counit and counit between the two legs makes their preimages composable, and the counit pair cancels. This needs no Frobenius hypothesis. `abelianStableHomAddEquiv` then uses full faithfulness of the induced quotient equivalence, with `abelianStableHomAddEquiv_apply` recording the conjugation on endpoints.

   In `stableHomAddEquivBalancedTorTranspose`, after this quotient transport, `homCongr` changes the **source** of stable Hom by precomposition with the inverse of the stable cokernel comparison. Only then does the proof invoke `TauCeti.ModCat.stableHomAddEquivTorTranspose (projHom f) _`. On its output, the inverse of the Tor isomorphism induced by `transposeIso f` changes the categorical transpose back to the image of the ring transpose; the inverse component of `balancedTorForgetIso R A 1` returns the underlying group of ring `BalancedTor`. Thus the imported categorical theorem is exactly where stable Hom is exchanged for Tor. The other steps identify ideals, cokernels, or functors. This is a specialization, not a second formal proof of the categorical theorem; its imported proof is not in the diff.

4. **Naturality and coefficient linearity.** The private naturality proof uses `ExactStructure.abelianStableHomAddEquiv_naturality`, `ModCat.stableHomAddEquivTorTranspose_naturality`, and the naturality squares of the last two Tor comparisons. This gives naturality for every actual \(g:N\to N'\), which is enough. Write \(S\) for the stable quotient, \(T=(\mathrm{BalancedTor}\ R\ A\ 1)(\mathrm{Tr} f,-)\), and \(\alpha\) for the resulting additive equivalence. With \(g=r\,1_N\), the proof of `TauCeti.stableHomLinearEquivBalancedTorTranspose` is the calculation
   \[
   \alpha_N(r\phi)
   =\alpha_N(\phi\mathbin{\gg}S(r1_N))
   =T(r1_N)(\alpha_N(\phi))
   =r\,\alpha_N(\phi).
   \]
   The first and last equalities need the scalar actions on the **functors**, not just additivity of \(\alpha\). The new tensor instance proves its `map_smul` on pure tensors using `tmul_smul`; `BalancedTor/Basic.lean` obtains the fixed-right-module derived instance by `inferInstanceAs`. No \(R\)-linear enhancement of the intermediate category of abelian-group-valued functors is being assumed. The public naturality theorem is in \(N\) only, and `TauCeti.nonempty_stableHomEquivBalancedTorTranspose` is just its companion equivalence packaged in `Nonempty`. Nothing here asserts functoriality in stable maps of presented modules.

**One local correction.** The comment in `LinearAlgebra/TensorProduct/Balanced/Functor.lean` says that the scalar actions, including the one on morphisms of `ModuleCat R`, are “all the action through `algebraMap R A`.” On the output one only has an \(R\)-module in general. For instance, with \(A=M_2(k)\) and \(e=E_{11}\), \(eA\otimes_A Ae\simeq eAe\simeq k\) cannot even carry a unital \(A\)-action extending its \(k\)-action: that would give a unital \(k\)-algebra map \(M_2(k)\to k\). The accurate explanation is simply: “On pure tensors the two maps agree because \(m\otimes(r\,g(n))=r(m\otimes g(n))\).” That is what the code proves.

### Independent proof of the formula being transported

Write \(P^*=\operatorname{Hom}_A(P,A)\) and \(D=\operatorname{coker}(f^*)\). Exactness and surjectivity in the presentation identify \(X^*\) with \(\ker f^*\) via \(\pi^*\). Choose a free right module \(L\) surjecting onto \(X^*\). Then
\[
L\longrightarrow P_0^*\xrightarrow{f^*}P_1^*\longrightarrow D\longrightarrow0
\]
is the start of a projective resolution: the two duals are summands of finite free right modules. In particular, one must **not** discard the term mapping into \(P_0^*\). Computing Tor by the right resolution is legitimate also for Tor derived in the left module: tensoring projective resolutions of both modules gives the same homology by taking rows or columns first, since the projectives are flat.

For \(i=0,1\), finite projectivity gives the evaluation isomorphism
\[
P_i^*\otimes_A N \simeq \operatorname{Hom}_A(P_i,N),\qquad
d\otimes n\longmapsto [p\mapsto d(p)n].
\]
Under it the degree-one differential is precomposition by \(f\). Its cycles identify via \(\pi\) with \(\operatorname{Hom}_A(X,N)\). Its boundaries identify with the **image** of \(X^*\otimes_A N\to\operatorname{Hom}_A(X,N)\), because \(L\otimes_A N\to X^*\otimes_A N\) is surjective. No injectivity after tensoring \(\pi^*\) is required.

That image consists precisely of the maps factoring through finite free modules, by writing a tensor as a finite sum. It is also the ideal of maps factoring through *arbitrary* projectives for this source \(X\): given \(X\to Q\to N\) with \(Q\) projective, split \(Q\) into a free module as a summand. The image of \(X\) in that free module lies in a finite coordinate summand because \(X\), a quotient of \(P_0\), is finitely generated. Restrict the map from the free module to \(N\) to those coordinates. This proves that the cycles modulo boundaries are exactly \(\underline{\operatorname{Hom}}_A(X,N)\), naturally in arbitrary \(N\). It independently verifies both the degree **one** and the particular stable ideal used in the code.

### Executable noncommutative check

Take \(k=\mathbf F_3\) and the four-dimensional algebra with orthogonal idempotents \(e_1+e_2=1\), arrows \(u=e_1ue_2,\ v=e_2ve_1\), and all products of two arrows zero. Present \(X=S_2\) by \(Ae_1\xrightarrow{(-)u}Ae_2\twoheadrightarrow S_2\). The first map has kernel \(kv\). Its dual is **left** multiplication by \(u:e_2A\to e_1A\), so the transpose is the simple **right** module at 1. Its resolution starts
\[
e_1A\xrightarrow{v(-)}e_2A\xrightarrow{u(-)}e_1A\twoheadrightarrow\mathrm{Tr} f.
\]

Use \(N=S_2\oplus Ae_1\oplus Ae_2\), with coordinates \((p,q)\) on \(e_1N\) and \((s,t,w)\) on \(e_2N\). Here \(u(s,t,w)=(0,w)\) and \(v(p,q)=(0,p,0)\). The following standalone Python computes the stable side from images of the generator of \(X\) and composites \(X\to A\to N\); it computes the Tor side from the two resolution differentials.

```python
from itertools import product

k = range(3)
def vec(d): return list(product(k, repeat=d))

# Action of a*e1 + b*e2 + c*u + d*v on N.
def act(h, n):
    a, b, c, d = h
    p, q, s, t, w = n
    return tuple(x % 3 for x in (a*p, a*q+c*w, b*s, b*t+d*p, b*w))

ns = vec(5)
hom = {n for n in ns if act((0,1,0,0), n) == n
                       and act((0,0,1,0), n) == (0,)*5}
# In the regular module, e2*h = h and u*h = 0 force h in k*v.
# A -> N is specified by the arbitrary image of 1.
fact = {act((0,0,0,d), n) for d in k for n in ns}
# Here fact is already a subspace, so sums through finite free add nothing.

def U(y): return (0, y[2])
def V(x): return (0, x[0], 0)
cycles = {y for y in vec(3) if U(y) == (0,0)}
bdry = {V(x) for x in vec(2)}

assert {n[2:] for n in hom} == cycles
assert {n[2:] for n in fact} == bdry
assert (len(hom), len(fact), len(cycles), len(bdry)) == (9, 3, 9, 3)
# Using the right simple at 2 instead would swap U and V.
assert {x for x in vec(2) if V(x) == (0,0,0)} == {U(y) for y in vec(3)}
```

Both correct quotients are one-dimensional, detected by the coordinate \(s\). Swapping the right simple gives zero; omitting the incoming boundary gives dimension two. Thus the test distinguishes two errors that a commutative or zero-boundary example would miss. It also shows why the presentation hypotheses matter separately: for this same \(X\), \(0\to0\to X\) is exact at the middle but not surjective onto \(X\), while \(0\to Ae_2\twoheadrightarrow X\) is surjective but not exact at the middle. In either replacement the putative transpose is zero although the computed stable Hom is nonzero. Neither is a counterexample to the PR; both are excluded by its actual signature.