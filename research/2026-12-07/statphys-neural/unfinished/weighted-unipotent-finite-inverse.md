Let \(L=\texttt{lowerMask}\ \varepsilon'\ o\ Z\). The key fact for inversion is stronger than block triangularity: **every nonzero factor in a matrix-product path strictly increases \(o\), while keeping \(\varepsilon'\) fixed**. In particular, a path cannot take even one step within a repeated-weight block.

### The theorem

Use the row-column predicate
\[
P(i,j) \;:\Longleftrightarrow\; o(j)<o(i)\ \land\ \varepsilon'(i)=\varepsilon'(j).
\]
This is the test in `TauCeti.DiscreteSeries.diagonal_mul_one_add_lowerMask` in the supplied `LowerLiePart.lean` diff at `9205ef3`. The masked entry is \(Z_{ij}\) on \(P(i,j)\), zero otherwise. `TauCeti.DiscreteSeries.blockTriangular_one_add_lowerMask` gives triangularity for `OrderDual.toDual ∘ o`; triangularity alone would not give the strict-step property within ties.

Write \(N=|n|\). More sharply, let \(d\) be the maximum, over the nonempty sign fibers, of the **number of distinct \(o\)-values** in that fiber; set \(d=0\) for empty \(n\). Then
\[
 L^m=0\quad(m\ge d),\qquad
 G:=(I+L)^{-1}=\sum_{k=0}^{N-1}(-L)^k .
\]
The sum can equally well be truncated at \(d\) instead of \(N\). Moreover \(G-I\) is supported on \(P\).

For **any** integer weights \(v:n\to\mathbb Z\) and \(s\in\mathbb C^\times\), put \(D=\operatorname{diag}(s^{v(i)})\) and \(T(A)_{ij}=s^{v(i)-v(j)}A_{ij}\). Then
\[
\begin{aligned}
 DLD^{-1} &= \texttt{lowerMask}\ \varepsilon'\ o\ (T(Z)),\\
 (I+DLD^{-1})^{-1} &= DGD^{-1} = I+T(G-I).
\end{aligned}
\]
In particular, with \(v=o\), **both the unipotent and its inverse** after conjugation are polynomial matrices in \(s\), extending to \(I\) at \(s=0\). It is the conjugated matrices that extend this way, not necessarily \(D\) or \(D^{-1}\).

### Proof

For \(k>0\), expand \((L^k)_{ij}\) by matrix multiplication. Each nonzero summand has indices \(j=t_0,t_1,\ldots,t_k=i\) with
\[
 o(t_0)<o(t_1)<\cdots<o(t_k),\qquad
 \varepsilon'(t_0)=\cdots=\varepsilon'(t_k).
\]
Indeed the factors are \(L_{t_r,t_{r-1}}\), and a single failed test makes their product zero. Such a summand needs \(k+1\) distinct values in one sign fiber. This proves the vanishing bound and, by the endpoint conditions, the support assertion for every positive power. It applies to \(-L\) as well. For nonempty \(n\) the bound \(d\) is sharp uniformly in \(Z\): choose representatives of the \(d\) increasing levels in a maximizing fiber, and put ones just on the \(d-1\) successive steps. The entry of \(L^{d-1}\) from the first to the last representative is \(1\) (also for \(d=1\), by the zeroth-power convention).

In any ring, for \(S_m(X)=\sum_{k<m} X^k\), distributivity and \(XX^k=X^{k+1}=X^kX\) give
\[
 (1-X)S_m(X)=1-X^m=S_m(X)(1-X).
\]
Take \(X=-L\), \(m=N\) or \(m=d\). This proves a **two-sided** inverse. For \(N>0\), subtracting \(I\) leaves just positive powers, so \(G-I\) satisfies the same mask. If \(N=0\), there is only one matrix: \(L^0=I=0\), the empty sum is \(0=I\), both inverse equations hold, and the support assertion is vacuous.

Since \(s\ne0\), the inverse diagonal has entries \(s^{-v(i)}\), including when \(v(i)<0\). Multiplying on both sides of an arbitrary matrix \(A\) gives
\[
 (DAD^{-1})_{ij}=s^{v(i)} A_{ij}s^{-v(j)}
                 =s^{v(i)-v(j)} A_{ij}.
\]
Multiplication by this nonzero scalar commutes entrywise with the mask test. Conjugation also preserves the two inverse equations, proving the formula for \(G\). For \(v=o\), every supported entry of \(L\) or \(G-I\) has **positive** exponent difference, and all other entries of those two matrices are zero. This proves the polynomial extension. In particular the rescaling statement is about **masked entries**, not raw \(Z_{ij}\) off the mask, the distinction flagged by the supplied documentation review.

Two checks illustrate the hypotheses:

* With one sign and \(o=(-3,-3,-1)\), only entries \((3,1),(3,2)\) can survive (one-based indices). Thus \(L^2=0\), \(G=I-L\), and those entries scale by \(s^2\) for \(v=o\), by \(s^{-2}\) for \(v=-o\). The whole tied \(2\times2\) diagonal block of \(G\) is the identity. Neither nonnegative weights nor injectivity is needed.
* Allowing steps between *distinct indices of equal weight* would be wrong even with zero diagonal: on two equal-weight indices of the same sign the swap matrix squares to \(I\). Thus dropping strictness is not a valid generalization.

There is no use here of `TauCeti.DiscreteSeries.principalMinorProd_one_add_lowerMask_mul` or its injectivity hypothesis. The argument does not settle whether that hypothesis can be removed from the **minor-product** theorem.

### Standalone Lean core

Here is `StrictLower55027.lean`, targeting Lean 4.33.1 with Mathlib. The formal bound used here is the number of distinct levels on the **whole** index type, hence also `Fintype.card ι`; the sharper sign-fiber bound above is the mathematical refinement. The rank induction proves nilpotence from the entry test, without an input nilpotence, triangularization, determinant, or invertibility hypothesis. I have no compilation log for this code; the supplied “self-tested” comment is not such a log.

```lean
import Mathlib

open scoped BigOperators Matrix

namespace StrictLower55027

section Levels

variable {ι α : Type*} [Fintype ι] [LinearOrder α]

private def lowerLevels (o : ι → α) (i : ι) : Finset α :=
  (Finset.univ.image o).filter (fun a => a < o i)

private theorem level_mem (o : ι → α) (i : ι) :
    o i ∈ Finset.univ.image o :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

private theorem rank_step (o : ι → α) {t i : ι} (h : o t < o i) :
    (lowerLevels o t).card < (lowerLevels o i).card := by
  apply Finset.card_lt_card
  refine lt_of_le_of_ne ?_ ?_
  · intro a ha
    simp only [lowerLevels, Finset.mem_filter] at ha ⊢
    exact ⟨ha.1, lt_trans ha.2 h⟩
  · intro e
    have ht : o t ∈ lowerLevels o i := by
      simpa only [lowerLevels, Finset.mem_filter] using
        And.intro (level_mem o t) h
    rw [← e] at ht
    simpa [lowerLevels] using ht

private theorem rank_bound (o : ι → α) (i : ι) :
    (lowerLevels o i).card < (Finset.univ.image o).card := by
  apply Finset.card_lt_card
  refine lt_of_le_of_ne (Finset.filter_subset _ _) ?_
  intro e
  have hi := level_mem o i
  rw [← e] at hi
  simpa [lowerLevels] using hi

variable [DecidableEq ι]

/-- Strictly raising support kills the power at the number of distinct
levels, or at any larger exponent. -/
theorem pow_zero_of_levels_le {R : Type*} [Semiring R]
    (o : ι → α) (A : Matrix ι ι R)
    (hA : ∀ i j, (¬ (o j < o i)) → A i j = 0)
    {m : ℕ} (hm : (Finset.univ.image o).card ≤ m) :
    A ^ m = 0 := by
  have vanish : ∀ k : ℕ, ∀ i j : ι,
      (lowerLevels o i).card < k → (A ^ k) i j = 0 := by
    intro k
    induction k with
    | zero =>
        intro i j hi
        omega
    | succ k ih =>
        intro i j hi
        rw [pow_succ', Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro t ht
        by_cases h : o t < o i
        · have hstep := rank_step o h
          have htk : (lowerLevels o t).card < k := by omega
          rw [ih t j htk, mul_zero]
        · rw [hA i t h, zero_mul]
  apply Matrix.ext
  intro i j
  exact vanish m i j (lt_of_lt_of_le (rank_bound o i) hm)

/-- In particular, card many factors suffice, without `[Nonempty ι]`. -/
theorem pow_card_zero {R : Type*} [Semiring R]
    (o : ι → α) (A : Matrix ι ι R)
    (hA : ∀ i j, (¬ (o j < o i)) → A i j = 0) :
    A ^ Fintype.card ι = 0 := by
  apply pow_zero_of_levels_le o A hA
  simpa only [Finset.card_univ] using
    (show (Finset.univ.image o).card ≤ (Finset.univ : Finset ι).card by
      apply Finset.card_image_le)

end Levels

private theorem telescope {S : Type*} [Ring S] (x : S) (m : ℕ) :
    (1 - x) * (∑ k ∈ Finset.range m, x ^ k) = 1 - x ^ m ∧
    (∑ k ∈ Finset.range m, x ^ k) * (1 - x) = 1 - x ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      constructor
      · rw [Finset.sum_range_succ, mul_add, ih.1, sub_mul, one_mul,
            ← pow_succ' x m] <;> abel
      · rw [Finset.sum_range_succ, add_mul, ih.2, mul_sub, mul_one,
            ← pow_succ x m] <;> abel

section Inversion

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder α]

/-- Both inverse equations, even for noncommutative coefficient rings. -/
theorem geom_pair {R : Type*} [Ring R]
    (o : ι → α) (L : Matrix ι ι R)
    (hL : ∀ i j, (¬ (o j < o i)) → L i j = 0) :
    (1 + L) * (∑ k ∈ Finset.range (Fintype.card ι), (-L) ^ k) = 1 ∧
    (∑ k ∈ Finset.range (Fintype.card ι), (-L) ^ k) * (1 + L) = 1 := by
  have hn := pow_card_zero o (-L) (by
    intro i j hij
    change -(L i j) = 0
    simp [hL i j hij])
  simpa only [sub_neg_eq_add, hn, sub_zero] using
    (telescope (-L) (Fintype.card ι))

/-- The complex matrix inverse, not just a formal series identity. -/
theorem inv_one_add_eq_geom (o : ι → α) (L : Matrix ι ι ℂ)
    (hL : ∀ i j, (¬ (o j < o i)) → L i j = 0) :
    (1 + L)⁻¹ = ∑ k ∈ Finset.range (Fintype.card ι), (-L) ^ k := by
  apply Matrix.inv_eq_left_inv
  exact (geom_pair o L hL).2

end Inversion

section Weights

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def weightDiag (s : ℂ) (v : ι → ℤ) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun i => s ^ (v i))

theorem weightDiag_inv {s : ℂ} (hs : s ≠ 0) (v : ι → ℤ) :
    (weightDiag s v)⁻¹ = weightDiag s (fun i => -(v i)) := by
  apply Matrix.inv_eq_left_inv
  apply Matrix.ext
  intro i j
  by_cases hij : i = j
  · subst j
    simp only [weightDiag, Matrix.diagonal_mul, Matrix.diagonal_apply_eq,
      Matrix.one_apply_eq]
    rw [← zpow_add₀ hs]
    simp
  · simp only [weightDiag, Matrix.diagonal_mul, Matrix.one_apply_ne hij] <;>
      simp [Matrix.diagonal, hij, Ne.symm hij]

theorem conjugate_apply {s : ℂ} (hs : s ≠ 0) (v : ι → ℤ)
    (A : Matrix ι ι ℂ) (i j : ι) :
    (weightDiag s v * A * (weightDiag s v)⁻¹) i j =
      s ^ (v i - v j) * A i j := by
  rw [weightDiag_inv hs v]
  simp only [weightDiag, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [sub_eq_add_neg, zpow_add₀ hs]
  ring

end Weights

end StrictLower55027
```

### Specialization to the PR declaration

The following separate adapter uses the TauCeti module, not a locally redefined `lowerMask`. It is intended with the preceding file on the import path. The diagonal weights `v` are independent of the mask order `o`; taking `v := o` gives the positive-difference case of the theorem.

```lean
import StrictLower55027
import TauCeti.RepresentationTheory.DiscreteSeries.LowerLiePart

open scoped BigOperators Matrix

namespace TauCeti.DiscreteSeries

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem lowerMask_pow_card_zero (ε' : n → ℤˣ) (o : n → ℤ)
    (Z : Matrix n n ℂ) :
    (lowerMask ε' o Z) ^ Fintype.card n = 0 := by
  apply StrictLower55027.pow_card_zero o
  intro i j hij
  simp [lowerMask, hij]

theorem inv_one_add_lowerMask_eq_geom (ε' : n → ℤˣ) (o : n → ℤ)
    (Z : Matrix n n ℂ) :
    (1 + lowerMask ε' o Z)⁻¹ =
      ∑ k ∈ Finset.range (Fintype.card n), (-(lowerMask ε' o Z)) ^ k := by
  apply StrictLower55027.inv_one_add_eq_geom o
  intro i j hij
  simp [lowerMask, hij]

theorem zpow_conj_lowerMask (ε' : n → ℤˣ) (o v : n → ℤ)
    {s : ℂ} (hs : s ≠ 0) (Z : Matrix n n ℂ) :
    StrictLower55027.weightDiag s v * lowerMask ε' o Z *
        (StrictLower55027.weightDiag s v)⁻¹ =
      lowerMask ε' o (Matrix.of fun i j => s ^ (v i - v j) * Z i j) := by
  apply Matrix.ext
  intro i j
  rw [StrictLower55027.conjugate_apply hs v]
  by_cases ho : o j < o i <;> by_cases he : ε' i = ε' j <;>
    simp [lowerMask, ho, he]

end TauCeti.DiscreteSeries
```

The inverse thus stays in the same strict-mask chart: \(G=I+\texttt{lowerMask}\ \varepsilon'\ o\ (G-I)\), even for repeated weights. This uses the strict support of **all positive powers**, not just the diagonal entries or the existing diagonal-translation identity.