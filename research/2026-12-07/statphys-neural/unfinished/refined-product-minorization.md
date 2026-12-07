**Theorem (endpoint product floor).** Let \(I\) be the finite set of visible units and \(K\) the finite set of hidden units, with configurations in \(\{0,1\}^I\) and \(\{0,1\}^K\). Define
\[
 f_j^- = b_j+\sum_{i\in K}\min(0,W_{ij}),\qquad
 f_j^+ = b_j+\sum_{i\in K}\max(0,W_{ij}),
 \qquad
 l_j(1)=\sigma(f_j^-),\quad l_j(0)=\sigma(-f_j^+).
\]
Then the hidden-to-visible conditional \(B\) and the visible block-Gibbs transition \(Q\) have the common singleton floor
\[
 L(z)=\prod_{j\in I}l_j(z_j),\qquad
 \boxed{\ \varepsilon_P=\sum_z L(z)
       =\prod_{j\in I}\bigl(\sigma(f_j^-)+\sigma(-f_j^+)\bigr)\in(0,1].\ }
\]
In fact the assertion for \(Q\) holds for **any** stochastic first step \(T(v,h)\) in \(Q=TB\). The floor dominates the roadmap floor *pointwise*, not just in total mass. Its mass is strictly larger than the roadmap mass whenever at least one visible bias or weight is nonzero.

### Proof and source connection

Use the parameter indexing of `TauCeti.RestrictedBoltzmannMachine.visibleField_def` in `Basic.lean`: \(W_{ij}=\theta(\mathrm{inl}(i,j))\), \(b_j=\theta(\mathrm{inr}(\mathrm{inl}\,j))\). The field at \(h\) is \(f_{hj}=b_j+\sum_i W_{ij}h_i\). For each \(i\), the summand is either \(0\) or \(W_{ij}\); hence \(f_j^-\le f_{hj}\le f_j^+\). Both endpoints are attained for each fixed \(j\): switch on exactly the negative weights for the lower endpoint, or exactly the positive weights for the upper endpoint. These choices are allowed to depend on \(j\).

By `TauCeti.RestrictedBoltzmannMachine.visibleKernel_real_singleton`,
\[
 B(h,z)=\prod_j p_{hj}(z_j),\qquad
 p_{hj}(1)=\sigma(f_{hj}),\qquad p_{hj}(0)=\sigma(-f_{hj}).
\]
Monotonicity of \(\sigma\), with the order **reversed before applying it** for bit \(0\), gives \(l_j(t)=\min_h p_{hj}(t)\). In particular these are the largest possible floors under the coordinatewise requirement \(l_j(t)\le p_{hj}(t)\) for every \(h\).

All factors are positive, so multiplication gives \(L(z)\le B(h,z)\). Multiplying by \(T(v,h)\ge0\) and summing gives \(L(z)\le Q(v,z)\) since \(\sum_h T(v,h)=1\). For the RBM, \(T(v,h)=(\texttt{hiddenKernel }\theta\,v).\mathrm{real}\{h\}\). The supplied `visible-doeblin-lemma.md`, §3, identifies `TauCeti.RestrictedBoltzmannMachine.visibleChain_singleton` as the hidden-mixture formula in `ℝ≥0∞`; taking real values distributes over this finite sum of products because the singleton masses and partial sums are finite.

Distributing a finite product of two-term sums gives the asserted mass identity. Write \(s_j=l_j(1)+l_j(0)\). The identity \(\sigma(-x)=1-\sigma(x)\) gives the useful expression
\[
 s_j=1-\bigl(\sigma(f_j^+)-\sigma(f_j^-)\bigr).
\]
Thus \(s_j\le1\), and \(s_j>0\) since both original summands are positive. In particular \(u(z)=L(z)/\varepsilon_P=\prod_j(l_j(z_j)/s_j)\) is a product probability law. Summing the singleton bound gives \(Q(v,E)\ge\varepsilon_P u(E)\) for every event \(E\).

The row sums needed for contraction follow from `RBMFiniteFloor.atom_sum_one` and `RBMFiniteFloor.mix_sum_one` in `DoeblinFloor.lean`. Applying `RBMFiniteFloor.signed_l1_iterate_contraction` to \(d=\mu-\nu\) and this \(L\) yields, for \(D=\tfrac12\|\cdot-\cdot\|_1\),
\[
 D(\mu Q^n,\nu Q^n)\le (1-\varepsilon_P)^nD(\mu,\nu).
\]
There is no division by \(1-\varepsilon_P\).

### Comparison and equality cases

Let \(S_j=\sum_i |W_{ij}|\), \(A_j=|b_j|+S_j\), and \(a_j=\sigma(-A_j)\). The roadmap floor in `RBMFiniteFloor.mix_minorizes_fair` uses \(a_j\) for **both** bits; its mass is \(\varepsilon_U=\prod_j 2a_j\), namely `RBMRigidity.epsilon W b`. Termwise bounds give
\[
 -A_j\le f_j^-\le f_j^+\le A_j,\qquad f_j^+-f_j^-=S_j .
\]
Consequently both endpoint bit floors are at least \(a_j\), so \(\prod_j a_j\le L(z)\) for every \(z\) and \(\varepsilon_U\le\varepsilon_P\). This compares the **unnormalized** floors; it does not claim \(u\) dominates the uniform probability law.

There are two different rigidity statements:

* **Equality with the roadmap:** \(s_j=2a_j\) requires equality in both bit bounds. Strict sigmoid monotonicity then gives \(f_j^-=-A_j\) and \(f_j^+=A_j\), so \(S_j=2A_j=2|b_j|+2S_j\). Thus \(b_j=0\) and every \(W_{ij}=0\); conversely these conditions give equality. Since all factors are positive, equality of the products requires equality in every coordinate. Hence \(\varepsilon_U=\varepsilon_P\) exactly when all visible biases and weights vanish.
* **Full product mass:** \(s_j=1\) exactly when \(f_j^+=f_j^-\), i.e. \(S_j=0\). Therefore \(\varepsilon_P=1\) exactly when **all weights vanish**, with no restriction on either layer's biases. In that case every row is the same product law with on-probabilities \(\sigma(b_j)\). In contrast, `RBMRigidity.epsilon_eq_one_iff` also requires the visible biases to vanish for the roadmap mass to be one.

If \(K=\varnothing\), there is one hidden configuration and \(f_j^-=f_j^+=b_j\). The product floor is the entire return law, with mass one. For example, one visible unit with \(b=\log 3\) gives \(L=(1/4,3/4)\), whereas the roadmap gives \((1/4,1/4)\). If \(I=\varnothing\), there is one visible configuration; \(L\) on it is the empty product \(1\), both masses are \(1\), and \(Q=[1]\). This also covers both layers empty.

### What the product theorem does not optimize

Put \(C(z)=\min_h B(h,z)\) and \(M(z)=\min_v Q(v,z)\). Then
\[
 L(z)\le C(z)\le M(z).
\]
The last floor is the greatest common floor of the *mixed rows*: any common floor must be below each row in each column. Coordinatewise optimality of \(l_j(t)\) does not imply \(L=C\).

More precisely, fix \(z\), and let \(d_j=1\) for \(z_j=1\) and \(-1\) otherwise. Then \(C(z)=L(z)\) **if and only if** no hidden unit \(i\) has both a positive and a negative entry among the numbers \((d_jW_{ij})_{j\in I}\). Indeed, equality in the product of positive factors requires one \(h\) minimizing every signed field \(d_j f_{hj}\). A positive coefficient requires \(h_i=0\), a negative one requires \(h_i=1\), and zero imposes no requirement. Absence of conflicts is both necessary and sufficient.

Mixing yields another strictness result for the actual finite-parameter RBM: if some \(W_{ij}\ne0\), then \(\sum_z M(z)>\varepsilon_P\). Flipping that hidden bit changes the on-probability at \(j\); hence two return laws differ in a marginal and must differ in some singleton \(z\). For this column, \(B(\cdot,z)\) is nonconstant. By `TauCeti.RestrictedBoltzmannMachine.hiddenKernel_singleton_pos`, every hidden configuration has positive first-step probability from every \(v\). Every mixed entry in that column therefore strictly exceeds its conditional minimum, and taking the minimum over finitely many \(v\) preserves the strict inequality. This argument needs positivity of the actual first step; the basic product minorization did not.

### Exact rational separations

1. **One visible and one hidden bit.** With \(b=c=0\), \(W=\log 3\), use \(\sigma(0)=1/2\) and \(\sigma(\log 3)=3/4\). In state order \(0,1\),
   \[
   T=B=\begin{pmatrix}1/2&1/2\\1/4&3/4\end{pmatrix},
   \qquad Q=\begin{pmatrix}3/8&5/8\\5/16&11/16\end{pmatrix}.
   \]
   The uniform, endpoint-product, and mixed-row floors are respectively
   \[
     (1/4,1/4),\qquad (1/4,1/2),\qquad (5/16,5/8).
   \]
   Their masses are \(1/2<3/4<15/16\). Here \(C=L\); the last improvement is entirely due to mixing. This recovers the check in `visible-doeblin-lemma.md`, §5.

2. **One shared hidden bit, two visible bits.** Take zero biases and \(W=(\log 3,-\log 3)\). In order \(00,01,10,11\), \(B(0,\cdot)=(4,4,4,4)/16\) and \(B(1,\cdot)=(3,1,9,3)/16\). The mixing weight of the second row is \(\sigma((v_1-v_2)\log 3)\), with attained extremes \(1/4\) and \(3/4\). Each mixed column is affine in this weight, so its minimum is obtained by using \(3/4\) for a decreasing column and \(1/4\) for an increasing one. The resulting floors are:
   
   | Floor | Entries, in units of \(1/64\) | Mass |
   |---|---:|---:|
   | Roadmap uniform | \(4,4,4,4\) | \(1/4\) |
   | Endpoint product \(L\) | \(8,4,16,8\) | \(9/16\) |
   | Conditional column minimum \(C\) | \(12,4,16,12\) | \(11/16\) |
   | Mixed column minimum \(M\) | \(13,7,21,13\) | \(27/32\) |

   For instance at \(00\), minimizing the first off-probability requires \(h=1\), while minimizing the second requires \(h=0\); this explains the strict gap already **before** mixing. Also \(13\cdot13\ne7\cdot21\), so \(M\) is not even proportional to a product law here.

### Lean-ready finite product proof

The following is new code using the two supplied standalone Lean files as modules. The reusable result `mix_product_certificate` takes arbitrary nonnegative bit floors and proves both minorization and its exact mass; normalization of the return factors is unnecessary for these two claims. The specialization uses `if h i then W i j else 0` for the \(W_{ij}\operatorname{bit}(h_i)\) summand of `visibleField_def`. No compilation logs were supplied; this is a proof script, not a claim of a checked Tau Ceti build or a formalization of the `ℝ≥0∞` kernel bridge.

```lean
import DoeblinFloor
import RBMRigidity

open scoped BigOperators

namespace RBMFiniteFloor
noncomputable section

private theorem sumTF (g : Bool → ℝ) :
    (∑ t : Bool, g t) = g true + g false := by
  have e : (Finset.univ : Finset Bool) = {true, false} := by decide
  simp [e, add_comm]

theorem mix_product_certificate {X R V : Type*}
    [Fintype R] [Fintype V] [DecidableEq V]
    (T : X → R → ℝ) (p : R → V → Bool → ℝ) (l : V → Bool → ℝ)
    (ht0 : ∀ x r, 0 ≤ T x r) (ht1 : ∀ x, (∑ r, T x r) = 1)
    (hl : ∀ j t, 0 ≤ l j t) (hp : ∀ r j t, l j t ≤ p r j t) :
    (∀ x z, atom l z ≤ mix T (fun r => atom (p r)) x z) ∧
    (∑ z : V → Bool, atom l z) = ∏ j, (l j true + l j false) := by
  classical
  constructor
  · intro x z
    exact mix_floor T (fun r => atom (p r)) (atom l) ht0 ht1
      (fun r y => atom_floor l (p r) hl (hp r) y) x z
  · exact (atom_mass l).trans
      (Finset.prod_congr rfl (fun j _ => sumTF (l j)))

section Fields
variable {K V : Type*} [Fintype K]
variable (W : K → V → ℝ) (b : V → ℝ)

def loField (j : V) : ℝ := b j + ∑ i, min 0 (W i j)
def hiField (j : V) : ℝ := b j + ∑ i, max 0 (W i j)
def cubeField (h : K → Bool) (j : V) : ℝ :=
  b j + ∑ i, (if h i then W i j else 0)

theorem cubeField_range (h : K → Bool) (j : V) :
    loField W b j ≤ cubeField W b h j ∧
    cubeField W b h j ≤ hiField W b j := by
  constructor
  · unfold loField cubeField
    apply add_le_add (le_refl _)
    apply Finset.sum_le_sum
    intro i _
    cases h i
    · exact min_le_left _ _
    · exact min_le_right _ _
  · unfold cubeField hiField
    apply add_le_add (le_refl _)
    apply Finset.sum_le_sum
    intro i _
    cases h i
    · exact le_max_left _ _
    · exact le_max_right _ _

def endpointBits (j : V) (t : Bool) : ℝ :=
  Real.sigmoid (if t then loField W b j else -(hiField W b j))

def cubeBits (h : K → Bool) (j : V) (t : Bool) : ℝ :=
  Real.sigmoid (if t then cubeField W b h j else -(cubeField W b h j))

theorem endpointBits_le (h : K → Bool) (j : V) (t : Bool) :
    endpointBits W b j t ≤ cubeBits W b h j t := by
  unfold endpointBits cubeBits
  apply Real.sigmoid_strictMono.monotone
  obtain ⟨hd, hu⟩ := cubeField_range W b h j
  cases t
  · exact neg_le_neg hu
  · exact hd

theorem endpoint_certificate {X : Type*}
    [DecidableEq K] [Fintype V] [DecidableEq V]
    (T : X → (K → Bool) → ℝ)
    (ht0 : ∀ x h, 0 ≤ T x h) (ht1 : ∀ x, (∑ h, T x h) = 1) :
    (∀ x z, atom (endpointBits W b) z ≤
      mix T (fun h => atom (cubeBits W b h)) x z) ∧
    (∑ z : V → Bool, atom (endpointBits W b) z) =
      ∏ j, (Real.sigmoid (loField W b j) + Real.sigmoid (-(hiField W b j))) := by
  exact mix_product_certificate T (cubeBits W b) (endpointBits W b) ht0 ht1
    (fun j t => (Real.sigmoid_pos _).le) (endpointBits_le W b)

private theorem sigmoid_pair_sum (u : ℝ) :
    Real.sigmoid u + Real.sigmoid (-u) = 1 := by
  simp only [Real.sigmoid, neg_neg, Real.exp_neg]
  field_simp (disch := positivity) <;> ring

theorem endpoint_mass_range [Fintype V] :
    0 < (∏ j, (Real.sigmoid (loField W b j) + Real.sigmoid (-(hiField W b j)))) ∧
    (∏ j, (Real.sigmoid (loField W b j) + Real.sigmoid (-(hiField W b j)))) ≤ 1 := by
  classical
  apply RBMRigidity.prod_bounds (Finset.univ : Finset V)
    (fun j => Real.sigmoid (loField W b j) + Real.sigmoid (-(hiField W b j)))
  intro j _
  have h := cubeField_range W b (fun _ => false) j
  constructor
  · exact add_pos (Real.sigmoid_pos _) (Real.sigmoid_pos _)
  · calc
      _ ≤ Real.sigmoid (hiField W b j) + Real.sigmoid (-(hiField W b j)) :=
        add_le_add (Real.sigmoid_strictMono.monotone (h.1.trans h.2)) (le_refl _)
      _ = 1 := sigmoid_pair_sum _

end Fields
end
end RBMFiniteFloor
```