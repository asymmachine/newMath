**The missing direction is existence.** In the supplied diff, `YoungDiagram.frobeniusCoordinates_injective` gives at most one diagram, and `TauCeti.frobeniusCoordinates_hookDiagram` gives existence for a *single* pair. For arbitrary length, the issue is that a hook translated to \((k,k)\) need not be a lower set. The precise reconstruction result is that **the union of the translated hooks is a lower set if and only if both coordinate lists are strictly decreasing**.

### Reconstruction theorem

Use zero-based indices. Let \(a,b\) be lists of naturals of the same length \(r\). Write \(U_k=k+a_k\) and \(V_k=k+b_k\) for \(k<r\). Construct the finite set
\[
 D(a,b)=\bigcup_{k<r} H_k,\qquad
 H_k=\{(k,j):k\le j\le U_k\}\ \cup\
     \{(i,k):k\le i\le V_k\}.
\]
In particular the endpoints are **inclusive**, and a zero arm or leg does not delete the corner.

Suppose both lists are strictly decreasing. Then \(D(a,b)\) is the unique Young diagram whose Frobenius coordinate list is \([(a_k,b_k)]_{k<r}\). Its formulas are:
\[
\begin{aligned}
 i\le j:\quad (i,j)\in D &\iff i<r\ \land\ j\le U_i,\\
 j\le i:\quad (i,j)\in D &\iff j<r\ \land\ i\le V_j,\\[2mm]
 \operatorname{rowLen}_D(i)
 &=\begin{cases}
 U_i+1 & i<r,\\
 \#\{j<r:i\le V_j\} & r\le i,
 \end{cases}\\
 \operatorname{colLen}_D(j)
 &=\begin{cases}
 V_j+1 & j<r,\\
 \#\{i<r:j\le U_i\} & r\le j,
 \end{cases}\\
 |D|&=r+\sum_{k<r}a_k+\sum_{k<r}b_k,\qquad
 D(a,b)^{\mathsf T}=D(b,a).
\end{aligned}
\]
A bound involving a list entry in the membership formulas is tested only after its index passes the length test.

**Proof.** Every point of \(H_k\) has minimum coordinate \(k\). This proves disjointness for different \(k\), gives the two membership tests, and shows that the diagonal consists of precisely \((k,k)\) for \(k<r\). None of this yet uses strictness.

For lower closure, strictness over the **integers** gives \(a_{k+1}+1\le a_k\) and hence \(U_{k+1}\le U_k\); likewise \(V_{k+1}\le V_k\). In fact there is a second description of the very same finite set:
\[
 D=\bigcup_{k<r}
 \left( [0,k]\times[0,U_k]\ \cup\ [0,V_k]\times[0,k]\right).
\]
The inclusion from hooks to rectangles holds by inspection. For the converse, take a point in the first rectangle. If \(i\le j\), then \(i\le k<r\) and \(j\le U_k\le U_i\). If \(j\le i\), then \(j\le i\le k<r\) and \(i\le k\le V_k\le V_j\). In either case the membership test puts it in a hook. The second rectangle follows by exchanging the two coordinates and the two lists. The rectangles are lower sets, so their union is a lower set. This argument does not require a first or a last list entry and applies when \(r=0\).

For \(i<r\), the first rectangle at \(k=i\) fills row \(i\) through column \(U_i\); any column past \(U_i\) is above the diagonal and fails the membership test. For \(i\ge r\), no column \(j\ge i\) is possible, and the occupied columns are exactly the \(j<r\) with \(i\le V_j\). This proves both branches of the row formula. Transposition exchanges the horizontal and vertical segments of each hook, proving the transpose identity and the column formula. Each hook has \(1+a_k+b_k\) cells, counting its corner once. Disjointness gives the size formula.

Consequently the Durfee size is \(r\), and at \((k,k)\) the arm has length \((U_k+1)-(k+1)=a_k\) and the leg has length \((V_k+1)-(k+1)=b_k\). By the diff's `YoungDiagram.frobeniusCoordinates` definition, this is precisely the required list, in the required order. Uniqueness now follows directly from `YoungDiagram.frobeniusCoordinates_injective`.

**Necessity.** If strict decrease of \(a\) fails, there is an adjacent pair with \(a_{k+1}\ge a_k\). Then \(U_{k+1}>U_k\). The union contains \((k+1,U_{k+1})\) but not the point \((k,U_{k+1})\) immediately above it: the only possible hook for that point is \(H_k\). A failure for \(b\) gives the transposed obstruction. Thus strictness is necessary even just to make this construction a Young diagram. Nor could a different construction realize such inputs: the source proves `YoungDiagram.sortedGT_map_fst_frobeniusCoordinates` and `YoungDiagram.sortedGT_map_snd_frobeniusCoordinates` for every diagram.

### Lean reconstruction

Below is a single downstream module targeting Lean 4.33.1 **with the supplied PR module available**. It constructs the actual `YoungDiagram`, using the `cells` and `isLowerSet` fields exhibited in `TauCeti.hookDiagram`. `bands` is the hook union, not its downward closure; `rect_iff` proves why closure adds no cells. The natural-indexed functions in the core are read only below `r`; `fromLists` is the equal-length, `SortedGT` interface. `inputPairs` pairs entries at their common index, with its two projections proved explicitly.

The source API used for readback includes `YoungDiagram.mk_mem_iff_lt_durfeeSize`, `YoungDiagram.getElem_frobeniusCoordinates`, and `YoungDiagram.card_eq_durfeeSize_add_sum_armLength_add_sum_legLength`. The last theorem lets the implementation reuse the PR's cardinality proof rather than formalize a second finset partition count. No build log was supplied or obtained; this is proof source, not a compilation claim.

```lean
import TauCeti.Combinatorics.Young.FrobeniusCoordinates
import Mathlib.Tactic

namespace TauCeti.FrobeniusReconstruction

open Finset YoungDiagram

/-- Only adjacent entries inside the input length are constrained. -/
def Falling (r : ℕ) (a : ℕ → ℕ) : Prop :=
  ∀ k, k + 1 < r → a (k + 1) < a k

private theorem end_le {r : ℕ} {a : ℕ → ℕ} (ha : Falling r a)
    {i k : ℕ} (hik : i ≤ k) (hk : k < r) : k + a k ≤ i + a i := by
  induction k with
  | zero =>
    have e : i = 0 := by omega
    subst i
    exact le_rfl
  | succ k ih =>
    by_cases e : i = k + 1
    · subst i
      exact le_rfl
    · have p := ih (by omega : i ≤ k) (by omega : k < r)
      have q := ha k hk
      omega

/-- Union of the inclusive horizontal and vertical diagonal segments. -/
def bands (r : ℕ) (a b : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  (range r).biUnion fun k =>
    ({k} ×ˢ Icc k (k + a k)) ∪ (Icc k (k + b k) ×ˢ {k})

theorem bands_iff (r : ℕ) (a b : ℕ → ℕ) (i j : ℕ) :
    (i, j) ∈ bands r a b ↔
      (i < r ∧ i ≤ j ∧ j ≤ i + a i) ∨
      (j < r ∧ j ≤ i ∧ i ≤ j + b j) := by
  simp only [bands, mem_biUnion, mem_range, mem_union, mem_product,
    mem_singleton, mem_Icc]
  constructor
  · rintro ⟨k, hk, h | h⟩
    · obtain ⟨e, u, v⟩ := h
      subst i
      exact Or.inl ⟨hk, u, v⟩
    · obtain ⟨⟨u, v⟩, e⟩ := h
      subst j
      exact Or.inr ⟨hk, u, v⟩
  · rintro (⟨h, u, v⟩ | ⟨h, u, v⟩)
    · exact ⟨i, h, Or.inl ⟨rfl, u, v⟩⟩
    · exact ⟨j, h, Or.inr ⟨⟨u, v⟩, rfl⟩⟩

variable {r : ℕ} {a b : ℕ → ℕ}

/-- With falling inputs the rectangles under the endpoints add no cells. -/
theorem rect_iff (ha : Falling r a) (hb : Falling r b) (i j : ℕ) :
    (i, j) ∈ bands r a b ↔ ∃ k, k < r ∧
      ((i ≤ k ∧ j ≤ k + a k) ∨ (i ≤ k + b k ∧ j ≤ k)) := by
  rw [bands_iff]
  constructor
  · rintro (⟨h, _, v⟩ | ⟨h, _, v⟩)
    · exact ⟨i, h, Or.inl ⟨le_rfl, v⟩⟩
    · exact ⟨j, h, Or.inr ⟨v, le_rfl⟩⟩
  · rintro ⟨k, hk, ⟨u, v⟩ | ⟨u, v⟩⟩
    · rcases le_total i j with h | h
      · have E := end_le ha u hk
        exact Or.inl ⟨by omega, h, by omega⟩
      · have E := end_le hb (h.trans u) hk
        exact Or.inr ⟨by omega, h, by omega⟩
    · rcases le_total i j with h | h
      · have E := end_le ha (h.trans v) hk
        exact Or.inl ⟨by omega, h, by omega⟩
      · have E := end_le hb v hk
        exact Or.inr ⟨by omega, h, by omega⟩

def diagram (ha : Falling r a) (hb : Falling r b) : YoungDiagram where
  cells := bands r a b
  isLowerSet := by
    rintro ⟨i, j⟩ ⟨s, t⟩ ⟨hu, hv⟩ h
    obtain ⟨k, hk, H⟩ := (rect_iff ha hb _ _).mp h
    apply (rect_iff ha hb _ _).mpr
    refine ⟨k, hk, ?_⟩
    rcases H with ⟨u, v⟩ | ⟨u, v⟩
    · exact Or.inl ⟨le_trans hu u, le_trans hv v⟩
    · exact Or.inr ⟨le_trans hu u, le_trans hv v⟩

variable (ha : Falling r a) (hb : Falling r b)

theorem mem_diagram (i j : ℕ) :
    (i, j) ∈ diagram ha hb ↔
      (i < r ∧ i ≤ j ∧ j ≤ i + a i) ∨
      (j < r ∧ j ≤ i ∧ i ≤ j + b j) :=
  bands_iff r a b i j

theorem above {i j : ℕ} (h : i ≤ j) :
    (i, j) ∈ diagram ha hb ↔ i < r ∧ j ≤ i + a i := by
  rw [mem_diagram]
  omega

theorem below {i j : ℕ} (h : j ≤ i) :
    (i, j) ∈ diagram ha hb ↔ j < r ∧ i ≤ j + b j := by
  rw [mem_diagram]
  omega

theorem diagRank : (diagram ha hb).durfeeSize = r :=
  eq_of_forall_lt_iff fun i => by
    rw [← mk_mem_iff_lt_durfeeSize, above ha hb (le_refl i)]
    omega

theorem topRow {i : ℕ} (hi : i < r) :
    (diagram ha hb).rowLen i = i + a i + 1 :=
  eq_of_forall_lt_iff fun j => by
    rw [← mem_iff_lt_rowLen]
    constructor
    · intro hm
      by_cases h : i ≤ j
      · have p := ((above ha hb h).mp hm).2
        omega
      · omega
    · intro hj
      exact (rect_iff ha hb i j).mpr
        ⟨i, hi, Or.inl ⟨le_rfl, by omega⟩⟩

theorem tailRow {i : ℕ} (hi : r ≤ i) :
    (diagram ha hb).rowLen i = ((range r).filter fun j => i ≤ j + b j).card := by
  have E : range ((diagram ha hb).rowLen i) =
      (range r).filter (fun j => i ≤ j + b j) := by
    ext j
    rw [mem_range, ← mem_iff_lt_rowLen, mem_diagram, mem_filter, mem_range]
    omega
  simpa only [card_range] using congrArg Finset.card E

theorem transpose_diagram : (diagram ha hb).transpose = diagram hb ha := by
  ext ⟨i, j⟩
  simp only [mem_cells, mem_transpose, Prod.swap_prod_mk, mem_diagram] <;> tauto

theorem col_swap (j : ℕ) :
    (diagram ha hb).colLen j = (diagram hb ha).rowLen j :=
  eq_of_forall_lt_iff fun i => by
    rw [← mem_iff_lt_colLen, ← mem_iff_lt_rowLen, mem_diagram, mem_diagram]
    exact or_comm

theorem topCol {j : ℕ} (hj : j < r) :
    (diagram ha hb).colLen j = j + b j + 1 :=
  (col_swap ha hb j).trans (topRow hb ha hj)

theorem tailCol {j : ℕ} (hj : r ≤ j) :
    (diagram ha hb).colLen j = ((range r).filter fun i => j ≤ i + a i).card :=
  (col_swap ha hb j).trans (tailRow hb ha hj)

theorem arm_value {i : ℕ} (hi : i < r) :
    armLength (diagram ha hb) (i, i) = a i := by
  simp only [armLength_def, topRow ha hb hi] <;> omega

theorem leg_value {i : ℕ} (hi : i < r) :
    legLength (diagram ha hb) (i, i) = b i := by
  simp only [legLength_def, topCol ha hb hi] <;> omega

theorem size_eq : (diagram ha hb).card =
    r + (∑ i ∈ range r, a i) + ∑ i ∈ range r, b i := by
  have A : (∑ i ∈ range r, armLength (diagram ha hb) (i, i)) =
      ∑ i ∈ range r, a i :=
    sum_congr rfl fun i hi => arm_value ha hb (mem_range.mp hi)
  have B : (∑ i ∈ range r, legLength (diagram ha hb) (i, i)) =
      ∑ i ∈ range r, b i :=
    sum_congr rfl fun i hi => leg_value ha hb (mem_range.mp hi)
  rw [card_eq_durfeeSize_add_sum_armLength_add_sum_legLength, diagRank ha hb, A, B]

theorem coords : (diagram ha hb).frobeniusCoordinates =
    (List.range r).map (fun i => (a i, b i)) := by
  apply List.ext_getElem
  · simp [diagRank ha hb]
  · intro i h₁ h₂
    have hi : i < r := by simpa using h₂
    simp [arm_value ha hb hi, leg_value ha hb hi]

/- List interface. The default outside the list has no geometric meaning. -/

def entry (A : List ℕ) (i : ℕ) : ℕ :=
  if h : i < A.length then A[i] else 0

private theorem falls_entry {A : List ℕ} (s : A.SortedGT) :
    Falling A.length (entry A) := by
  intro k hk
  have hk' : k < A.length := by omega
  have H := List.sortedGT_iff_getElem_gt_getElem_of_lt.mp s
  simpa only [entry, dif_pos hk, dif_pos hk'] using
    (@H (k + 1) k hk hk' (by omega))

def inputPairs (A B : List ℕ) : List (ℕ × ℕ) :=
  (List.range A.length).map fun i => (entry A i, entry B i)

theorem input_fst (A B : List ℕ) : (inputPairs A B).map Prod.fst = A := by
  apply List.ext_getElem
  · simp [inputPairs]
  · intro i _ hi
    simp [inputPairs, entry, hi]

theorem input_snd (A B : List ℕ) (len : A.length = B.length) :
    (inputPairs A B).map Prod.snd = B := by
  apply List.ext_getElem
  · simp [inputPairs, len]
  · intro i _ hi
    simp [inputPairs, entry, hi]

def fromLists (A B : List ℕ) (len : A.length = B.length)
    (sA : A.SortedGT) (sB : B.SortedGT) : YoungDiagram :=
  diagram (r := A.length) (b := entry B) (falls_entry sA)
    (by rw [len]; exact falls_entry sB)

theorem fromLists_coords (A B : List ℕ) (len : A.length = B.length)
    (sA : A.SortedGT) (sB : B.SortedGT) :
    (fromLists A B len sA sB).frobeniusCoordinates = inputPairs A B := by
  unfold fromLists inputPairs
  apply coords

theorem existsUnique_diagram (A B : List ℕ) (len : A.length = B.length)
    (sA : A.SortedGT) (sB : B.SortedGT) :
    ∃! μ : YoungDiagram, μ.frobeniusCoordinates = inputPairs A B := by
  have h := fromLists_coords A B len sA sB
  exact ⟨fromLists A B len sA sB, h,
    fun μ hμ => frobeniusCoordinates_injective (hμ.trans h.symm)⟩

/-- All columns for the PR's own singleton-coordinate constructor. -/
theorem hook_colLen (x y j : ℕ) :
    (TauCeti.hookDiagram x y).colLen j =
      if j = 0 then y + 1 else if j ≤ x then 1 else 0 :=
  eq_of_forall_lt_iff fun i => by
    rw [← mem_iff_lt_colLen, TauCeti.mem_hookDiagram]
    split_ifs <;> omega

end TauCeti.FrobeniusReconstruction
```

### Independently enumerable checks

| \(a\) | \(b\) | Nonempty row lengths | Nonempty column lengths | Size |
|---|---|---|---|---:|
| `[]` | `[]` | `[]` | `[]` | 0 |
| `[0]` | `[0]` | `[1]` | `[1]` | 1 |
| `[4,3,0]` | `[4,2,1]` | `[5,5,3,3,1]` | `[5,4,4,2,2]` | 17 |

For the third line the hooks can be enumerated without using the row formula: row \(0\), columns \(0\ldots4\), plus column \(0\), rows \(1\ldots4\); row \(1\), columns \(1\ldots4\), plus column \(1\), rows \(2\ldots3\); and the two cells \((2,2),(3,2)\). Their counts are \(9+6+2\). This tests **equal successive endpoints** \(U_0=U_1=4\), which are allowed despite strict decrease of the arms. It also tests the first tail row \(i=r=3\): both \(V_1=3\) and \(V_2=3\) contribute there, and neither contributes at row \(4\). In contrast, equal successive **arms** in `a = [0,0]`, `b = [1,0]` give exactly \(\{(0,0),(1,0),(1,1)\}\), missing \((0,1)\).

The supplied review at `7926123` specifically contrasts `TauCeti.rowLen_hookDiagram` with the column-zero-only `TauCeti.colLen_zero_hookDiagram`; `hook_colLen` gives the all-column statement for that exact constructor. The separate review request about exporting the private Schur reindexing lemma in `Stable/Hook.lean` is unrelated to reconstruction and is not addressed here. The novelty claimed is the converse and its constructor **relative to the supplied diff**, not a new historical classification of partitions.