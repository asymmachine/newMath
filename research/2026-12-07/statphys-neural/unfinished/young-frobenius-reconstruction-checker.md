The inverse has a row formula with two branches. Use zero-based indices, let \(r\) be the common length of the two strictly decreasing sequences of naturals, and write
\[
A_k=k+a_k,\qquad B_k=k+b_k\qquad(0\le k<r).
\]
These are **inclusive** endpoints. The reconstructed row lengths, including trailing zero rows, are
\[
\boxed{\displaystyle
\lambda_i=
\begin{cases}
A_i+1,& i<r,\\[2mm]
\#\{k<r:B_k\ge i\},& i\ge r .
\end{cases}}
\]
In particular, the tail counts **leg endpoints**, not leg lengths.

**Relation to PR 55026.** In the supplied `FrobeniusCoordinates.lean`, `YoungDiagram.mk_mem_iff_of_le` and `YoungDiagram.mk_mem_iff_of_ge` give necessary membership tests starting from a diagram. `YoungDiagram.sortedGT_map_fst_frobeniusCoordinates` and `YoungDiagram.sortedGT_map_snd_frobeniusCoordinates` give necessary conditions on its coordinates. The construction below proves sufficiency. It does not use `YoungDiagram.frobeniusCoordinates_injective` for existence or `YoungDiagram.card_eq_durfeeSize_add_sum_armLength_add_sum_legLength` for its count.

### Construction and proof

For each \(k<r\), emit the following pairs:
\[
 (k,k+t)\quad(0\le t\le a_k),\qquad
 (k+t,k)\quad(1\le t\le b_k).
\]
Call the result \(D\). For **any** input arms and legs, decreasing or not, its exact membership test is
\[
 (i,j)\in D
 \quad\Longleftrightarrow\quad
 m=\min(i,j)<r,\quad j\le A_m,\quad i\le B_m. \tag{1}
\]
Here the endpoint tests on the right are made only if \(m<r\). Indeed, every emitted pair has minimum coordinate equal to its emitting index. If \(i\le j\), only the horizontal emission at \(i\) can give the pair, and the bound on \(i\) is automatic. If \(j<i\), only the strictly vertical emission at \(j\) can give it, and the bound on \(j\) is automatic.

**Downclosure.** Strict decrease over the naturals gives \(a_{k+1}+1\le a_k\) and \(b_{k+1}+1\le b_k\), so \(A,B\) are both weakly decreasing. Suppose \((i,j)\) passes (1) and \(x\le i,\ y\le j\). Put \(p=\min(x,y)\). Then \(p\le m<r\) and
\[
 y\le j\le A_m\le A_p,\qquad x\le i\le B_m\le B_p.
\]
Thus \((x,y)\) passes (1). This proves that the finite output is a Young diagram, without presupposing one. Weak decrease of the *input* would not suffice: \(a=(0,0), b=(1,0)\) emits \((1,1)\) but not \((0,1)\).

**Rows.** For \(i<r\), row \(i\) contains \((i,A_i)\), hence every column through \(A_i\) by downclosure. No larger column occurs, by (1) since \(A_i\ge i\). For \(i\ge r\), membership is exactly \(j<r\) and \(i\le B_j\): any qualifying column is strictly left of the diagonal. The qualifying columns form an initial segment because \(B\) is weakly decreasing. This proves the boxed formula. If \(r>0\), the last nonempty row is \(B_0=b_0\): column zero reaches it, all leg endpoints are at most \(B_0\), and \(r-1\le B_{r-1}\le B_0\). Thus a finite row-output algorithm emits the formula for \(i=0,\ldots,b_0\); for \(r=0\) it emits nothing.

**Recovery and size.** By (1), \((k,k)\in D\) iff \(k<r\). For each such \(k\), the cells strictly to its right have offsets exactly \(1,\ldots,a_k\), and those strictly below it have offsets exactly \(1,\ldots,b_k\). Hence the Durfee size, arms, and legs are correct. In the PR's list convention (`YoungDiagram.length_frobeniusCoordinates` and `YoungDiagram.getElem_frobeniusCoordinates`), the recovered list is the input list in its original order. Conversely, if the input was extracted from an existing diagram, (1) agrees cell by cell with the PR's two membership theorems, so reconstruction returns that diagram.

There are no duplicates in the emission: different indices have different minima, at the same index the horizontal and strictly vertical emissions are disjoint, and within either emission the offset is unique. Consequently the **output of the algorithm** has size
\[
 |D|=\sum_{k<r}\big((a_k+1)+b_k\big)
     =\sum_{k<r}(a_k+b_k+1),
\]
including the empty sum. This count is independent of the downclosure proof.

### Standalone Lean core

Below is a standalone file targeting Lean 4.33.1 with `Std` only. `reconstruct` takes a finite list of pairs. The proofs use functions on `Nat` restricted to the prefix of length `r`, so no proof of an index bound is needed to evaluate an entry. `rowLength` implements the tail count by finding the last qualifying index plus one; `cut_spec` proves exactly which columns that includes.

No compiler log is available here; I am not claiming a checked build. The Lean statements cover list membership, downclosure, diagonal and offset tests, the row membership theorem, and emitted length. The no-duplicates argument identifying that length with set cardinality is the proof above.

```lean
import Std

namespace FrobeniusInverse

def hookCells (k u v : Nat) : List (Nat × Nat) :=
  ((List.range (u + 1)).map (fun t => (k, k + t))) ++
  ((List.range v).map (fun t => (k + (t + 1), k)))

def cells (a b : Nat → Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | n + 1 => cells a b n ++ hookCells n (a n) (b n)

def reconstruct (xs : List (Nat × Nat)) : List (Nat × Nat) :=
  let p := fun i : Nat => (xs[i]?).getD (0, 0)
  cells (fun i => (p i).1) (fun i => (p i).2) xs.length

def Fits (r : Nat) (a b : Nat → Nat) (i j : Nat) : Prop :=
  min i j < r ∧
  j ≤ min i j + a (min i j) ∧
  i ≤ min i j + b (min i j)

private theorem mem_hook (k u v i j : Nat) :
    (i, j) ∈ hookCells k u v ↔
      (i = k ∧ k ≤ j ∧ j ≤ k + u) ∨
      (j = k ∧ k < i ∧ i ≤ k + v) := by
  simp only [hookCells, List.mem_append, List.mem_map, List.mem_range,
    Prod.mk.injEq]
  constructor
  · intro h
    rcases h with ⟨t, ht, hx, hy⟩ | ⟨t, ht, hx, hy⟩
    · exact Or.inl ⟨by omega, by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega, by omega⟩
  · intro h
    rcases h with ⟨hx, h₁, h₂⟩ | ⟨hy, h₁, h₂⟩
    · exact Or.inl ⟨j - k, by omega, by omega, by omega⟩
    · exact Or.inr ⟨i - k - 1, by omega, by omega, by omega⟩

private theorem hook_key (k u v i j : Nat) :
    (i, j) ∈ hookCells k u v ↔
      min i j = k ∧ j ≤ k + u ∧ i ≤ k + v := by
  rw [mem_hook]
  by_cases h : i ≤ j
  · rw [Nat.min_eq_left h]
    omega
  · rw [Nat.min_eq_right (show j ≤ i by omega)]
    omega

theorem mem_cells (a b : Nat → Nat) (r i j : Nat) :
    (i, j) ∈ cells a b r ↔ Fits r a b i j := by
  induction r with
  | zero => simp [cells, Fits]
  | succ n ih =>
    rw [cells, List.mem_append, ih, hook_key]
    simp only [Fits]
    by_cases e : min i j = n
    · rw [e]
      omega
    · omega

def DecOn (r : Nat) (f : Nat → Nat) : Prop :=
  ∀ k : Nat, k + 1 < r → f (k + 1) < f k

private theorem endAnti {r : Nat} {f : Nat → Nat} (d : DecOn r f)
    (p : Nat) : ∀ q : Nat, p ≤ q → q < r → q + f q ≤ p + f p := by
  intro q
  induction q with
  | zero =>
    intro hp _
    have e : p = 0 := by omega
    subst p
    exact Nat.le_refl _
  | succ q ih =>
    intro hp hq
    by_cases e : p = Nat.succ q
    · subst p
      exact Nat.le_refl _
    · have h₁ := ih (by omega) (by omega)
      have h₂ := d q hq
      omega

theorem downclosed {r i j x y : Nat} {a b : Nat → Nat}
    (da : DecOn r a) (db : DecOn r b)
    (hx : x ≤ i) (hy : y ≤ j) (h : (i, j) ∈ cells a b r) :
    (x, y) ∈ cells a b r := by
  rcases (mem_cells a b r i j).1 h with ⟨hk, hA, hB⟩
  have hm : min x y ≤ min i j := by
    by_cases hij : i ≤ j
    · rw [Nat.min_eq_left hij]
      exact Nat.le_trans (Nat.min_le_left x y) hx
    · rw [Nat.min_eq_right (show j ≤ i by omega)]
      exact Nat.le_trans (Nat.min_le_right x y) hy
  have eA := endAnti da (min x y) (min i j) hm hk
  have eB := endAnti db (min x y) (min i j) hm hk
  exact (mem_cells a b r x y).2
    ⟨Nat.lt_of_le_of_lt hm hk,
     Nat.le_trans hy (Nat.le_trans hA eA),
     Nat.le_trans hx (Nat.le_trans hB eB)⟩

theorem diagonal (a b : Nat → Nat) (r k : Nat) :
    (k, k) ∈ cells a b r ↔ k < r := by
  rw [mem_cells]
  simp only [Fits, Nat.min_eq_left (Nat.le_refl k)] <;> omega

theorem arm_test (a b : Nat → Nat) {r k : Nat} (hk : k < r) (t : Nat) :
    (k, k + t) ∈ cells a b r ↔ t ≤ a k := by
  rw [mem_cells]
  simp only [Fits, Nat.min_eq_left (show k ≤ k + t by omega)] <;> omega

theorem leg_test (a b : Nat → Nat) {r k : Nat} (hk : k < r) (t : Nat) :
    (k + t, k) ∈ cells a b r ↔ t ≤ b k := by
  rw [mem_cells]
  simp only [Fits, Nat.min_eq_right (show k ≤ k + t by omega)] <;> omega

-- Last qualifying column plus one, or zero if none qualifies.
def cut (b : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => if i ≤ n + b n then n + 1 else cut b i n

private theorem cut_spec {r : Nat} {b : Nat → Nat} (db : DecOn r b)
    (i j : Nat) : ∀ n : Nat, n ≤ r →
      (j < cut b i n ↔ j < n ∧ i ≤ j + b j) := by
  intro n
  induction n with
  | zero => simp [cut]
  | succ n ih =>
    intro hr
    by_cases h : i ≤ n + b n
    · rw [cut, if_pos h]
      constructor
      · intro hj
        exact ⟨hj, Nat.le_trans h (endAnti db j n (by omega) (by omega))⟩
      · intro hh
        exact hh.1
    · rw [cut, if_neg h, ih (by omega)]
      constructor
      · intro hh
        rcases hh with ⟨hj, hv⟩
        exact ⟨by omega, hv⟩
      · intro hh
        rcases hh with ⟨hj, hv⟩
        have hn : j ≠ n := by
          intro e
          exact h (by simpa only [e] using hv)
        exact ⟨by omega, hv⟩

def rowLength (r : Nat) (a b : Nat → Nat) (i : Nat) : Nat :=
  if i < r then i + a i + 1 else cut b i r

-- Leg decrease alone already suffices for each row to be a prefix.
theorem row_spec (r : Nat) (a b : Nat → Nat) (db : DecOn r b) (i j : Nat) :
    (i, j) ∈ cells a b r ↔ j < rowLength r a b i := by
  rw [mem_cells]
  unfold rowLength
  by_cases h : i < r
  · rw [if_pos h]
    by_cases g : i ≤ j
    · simp only [Fits, Nat.min_eq_left g] <;> omega
    · have g' : j ≤ i := by omega
      have he := endAnti db j i g' h
      simp only [Fits, Nat.min_eq_right g'] <;> omega
  · rw [if_neg h, cut_spec db i j r (Nat.le_refl r)]
    by_cases g : j ≤ i
    · simp only [Fits, Nat.min_eq_right g] <;> omega
    · have g' : i ≤ j := by omega
      simp only [Fits, Nat.min_eq_left g'] <;> omega

def mass (a b : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => mass a b n + (a n + b n + 1)

theorem emitted_length (a b : Nat → Nat) (r : Nat) :
    (cells a b r).length = mass a b r := by
  induction r with
  | zero => rfl
  | succ n ih =>
    simp only [cells, mass, hookCells, List.length_append, List.length_map,
      List.length_range, ih] <;> omega

end FrobeniusInverse
```

### Exact finite checks through size 12

This Python 3 check enumerates both sides independently. On the coordinate side the bounds are exhaustive: for weight \(n\), each entry is \(<n\) when \(r>0\), and the two minimal decreasing sequences of length \(r\) give weight \(2\binom r2+r=r^2\). The test compares actual sets of coordinate pairs, not just counts. Run without `-O` so assertions are active.

```python
from itertools import combinations
from math import isqrt

def partitions(n, cap):
    if n == 0:
        yield ()
        return
    for w in range(min(cap, n), 0, -1):
        for tail in partitions(n - w, w):
            yield (w,) + tail

def extract(rows):
    r = sum(w > i for i, w in enumerate(rows))
    return (tuple(rows[k] - k - 1 for k in range(r)),
            tuple(sum(w > k for w in rows[k+1:]) for k in range(r)))

def row_formula(a, b):
    r = len(a)
    if not r:
        return ()
    return (tuple(k + a[k] + 1 for k in range(r)) +
            tuple(sum(i <= k + b[k] for k in range(r))
                  for i in range(r, b[0] + 1)))

def coordinate_inputs(n):
    for r in range(isqrt(n) + 1):
        seqs = [s[::-1] for s in combinations(range(n), r)]
        for a in seqs:
            for b in seqs:
                if r + sum(a) + sum(b) == n:
                    yield a, b

def check(n):
    from_parts = {}
    for rows in partitions(n, n):
        c = extract(rows)
        assert c not in from_parts
        from_parts[c] = rows

    from_coords = set()
    for a, b in coordinate_inputs(n):
        c = (a, b)
        assert c not in from_coords
        from_coords.add(c)
        r = len(a)
        rows = row_formula(a, b)
        assert from_parts[c] == rows and extract(rows) == c

        emitted = ([(k, k+t) for k in range(r) for t in range(a[k]+1)] +
                   [(k+t, k) for k in range(r) for t in range(1, b[k]+1)])
        D = set(emitted)
        assert len(D) == len(emitted) == sum(x+y+1 for x, y in zip(a, b)) == n
        assert D == {(i, j) for i, w in enumerate(rows) for j in range(w)}
        for i, j in D:
            assert i == 0 or (i-1, j) in D
            assert j == 0 or (i, j-1) in D
        for i in range(n+1):
            for j in range(n+1):
                k = min(i, j)
                fits = k < r and j <= k+a[k] and i <= k+b[k]
                assert ((i, j) in D) == fits

    assert from_coords == set(from_parts)
    return len(from_coords)

counts = [check(n) for n in range(13)]
assert counts == [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77]
assert sum(counts) == 272
print(counts, sum(counts))
```

The expected total is **272**, counting the empty diagram once. The finite checks test the indexing and the implementation; the endpoint and minimum-coordinate arguments are what establish the inverse for unbounded size.