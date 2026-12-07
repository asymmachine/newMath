Let \(D=\texttt{poly.doublePoints ℝ (projAlong ℝ p₀ d)}\), \(M=2(D.\texttt{ncard}/2)\) with natural-number division, \(S=\texttt{poly.crossingTimes p₀ d}\), and \(\tau=\texttt{visitTime hs hπ}:\operatorname{Fin}M\to\mathbb R\). The finite-chain conclusion is
\[
 v_{s+k}=\left\langle (v_s.\mathrm{val}+k)\bmod M,\ \_\right\rangle .
\]
Moreover, **a closed chain of free gaps making one turn has exactly \(M\) links**, and its first \(M\) endpoints enumerate the visits bijectively, in cyclic order. The one-turn qualification matters: closure and gap-freeness alone allow multiple turns.

### From the source to the link hypotheses

The source here is the supplied hunk of `TauCeti/KnotTheory/GaussCode/Polygon/Basic.lean`; `pr55033-reviews.json` is `[]`. The relevant references, using the names as they occur in the hunk, are:

* `strictMono_visitTime`, `range_visitTime`, and `visitTime_mem_crossingTimes`: \(\tau\) is strictly increasing, has range \(S\), and every indexed time belongs to \(S\). In particular, every crossing **time** has a unique visit index.
* `visit_val_succ_eq_of_no_crossingTimes_between`: for \(\tau(a)<\tau(b)\), disjointness of `Ioo (τ a) (τ b)` from \(S\) gives \(a.\mathrm{val}+1=b.\mathrm{val}\).
* `visit_val_succ_eq_of_edgePath_no_doublePoints`: the latter index equality holds for actual endpoint times \(j+s_0,j+s_1\) on edge \(j\), with \(0\le s_0<s_1\le1\) and `poly.edgePath ℝ j s ∉ D` for \(s\in(s_0,s_1)\). Its proof uses `boundaryParam_natCast_add` and `mem_crossingTimes.mp`: a putative intervening crossing time \(t\) would give a forbidden edge parameter \(s=t-j\).

The edge theorem is **not** a last-to-first theorem. To use the cyclic order, define a **positive free gap** from visit \(a\) to visit \(b\) by either of the following certificates, in the actual time cut used by \(\tau\):

1. **Ordinary:** \(\tau(a)<\tau(b)\) and \(S\cap(\tau(a),\tau(b))=\varnothing\).
2. **Across the cut:** \(\tau(b)\le\tau(a)\) and
   \[
   S\cap\big((\tau(a),+\infty)\ \cup\ (-\infty,\tau(b))\big)=\varnothing.
   \]
   This denotes the positive arc into the next copy of the cut order. For equal times it denotes **one full turn**, not a stationary step.

One source-certified edge interval supplies an ordinary link directly. More generally, one can certify a gap by covering its open time set **restricted to the traversal** by finitely many free edge pieces and crossing-free internal junctions. Indeed, a member of \(S\) there would either be at a junction, contrary to its certificate, or in a piece, where the \(s=t-j\) argument above excludes it. For a cut link this check is needed on **both** the tail and the head. Checking only open edge interiors and silently discarding their junctions is not sufficient. Conversely, at a junction *designated as a visit endpoint* no exclusion is needed: it is the end of one link and the start of the next. Equality of its two actual visit times implies equality of the indices by strict monotonicity.

### Finite-chain theorem and proof

Suppose \(v_0,\ldots,v_L\in\operatorname{Fin}M\), with each of the \(L\) successive links certified as above. In particular \(M>0\). Write \(x_i=v_i.\mathrm{val}\).

For an ordinary link the source gives \(x_i+1=x_{i+1}\). For a cut link, if \(x_i+1<M\), the visit with that value has time strictly greater than \(\tau(v_i)\), in the forbidden tail. Hence \(x_i+1=M\). If \(x_{i+1}>0\), index zero has time strictly less than \(\tau(v_{i+1})\), in the forbidden head. Hence \(x_{i+1}=0\). This proves the precise dichotomy
\[
 x_i+1=x_{i+1}
 \quad\text{or}\quad
 (x_i+1=M\ \land\ x_{i+1}=0).
\]
The alternatives are exclusive since \(x_{i+1}<M\).

For \(s+k\le L\), let \(W\) be the number of cut links among the **\(k\) links** starting at \(s,\ldots,s+k-1\). In the dichotomy, each link satisfies
\[
 x_i+1=x_{i+1}+M\,\mathbf 1_{\rm cut}(i).
\]
Summing (also valid for \(k=0\)) gives the lifted equality
\[
 x_s+k=MW+x_{s+k}.
\]
Since \(0\le x_{s+k}<M\), the quotient is the exact wrap count \(W=\lfloor(x_s+k)/M\rfloor\) and the remainder is the asserted index. Thus the advanced visit time is **\(\tau(\langle(x_s+k)\bmod M,\_\rangle)\)**, not \(\tau(v_s)+k\). In particular, reaching \(x_s+k=M\) lands *at* visit zero, not one step before it. A chain consisting solely of ordinary edge links has \(W=0\); it cannot cross the cut without an additional certificate.

For exact enumeration, the map on offsets
\[
 i\longmapsto (x_0+i)\bmod M,\qquad 0\le i<M,
\]
is bijective: its inverse on values \(y\) is \(y\mapsto (y+(M-x_0))\bmod M\), since either composite adds \(M\) modulo \(M\). Thus a prefix of \(k<M\) links has \(k+1\) distinct endpoints, with no intervening visit skipped. Now suppose the positive arcs concatenate to **one whole traversal** ending at the initial visit, with total absence of crossings in the open gaps. In cut language this means closure and one cut transition (count arrival into the next copy, not departure from the initial endpoint). The lifted equality gives \(x_0+L=M+x_0\), hence \(L=M\). The endpoints \(v_0,\ldots,v_{L-1}\) are exactly the bijection above; \(v_L=v_0\) is **not** counted twice. Composing with \(\tau\) enumerates exactly \(S\) by `range_visitTime`. This counts visits, not distinct spatial double points.

Three boundary checks:

* A zero-length piece with equal endpoints is not a positive link. A *free full-turn* link with equal endpoints forces the same index to be both last and first, hence \(M=1\). This case makes sense in the combinatorial core but not for a nonempty \(M=2(D.\texttt{ncard}/2)\). If “total absence” means literally \(S=\varnothing\), then \(M=0\) by `visitTime_mem_crossingTimes` (otherwise apply it to index zero); the enumeration is empty and there is no starting visit.
* With time values \(0,1,2,3\), `Ioo 3 1` is empty but \(3\to1\) skips visit zero. This is why testing a reversed linear interval does not certify a wrap.
* On the same cycle, \(3,0,1,2,3,0,1,2,3\) is closed and every link is free. It has eight links, not four. More generally closure gives \(L=MW\), not \(L=M\) unless there is one turn.

### Standalone Lean core

The following is for Lean 4.33.1 with Mathlib, independent of TauCeti. The namespace and its declarations are new here. `Chain v L` only reads positions `0` through `L`; a finite endpoint array can be extended constantly at its last entry without changing any hypothesis or conclusion. `follow` handles arbitrary subchains, `turns_spec` proves the lifted count, and `closed_once` gives the half-open endpoint bijection. No compilation log is available; I am not claiming a checked build.

```lean
import Mathlib

namespace VisitChainCore

def adv {m : ℕ} (a : Fin m) (k : ℕ) : Fin m :=
  ⟨(a.val + k) % m, Nat.mod_lt _ (by have ha := a.isLt; omega)⟩

theorem adv_zero {m : ℕ} (a : Fin m) : adv a 0 = a := by
  apply Fin.ext
  change (a.val + 0) % m = a.val
  rw [Nat.add_zero, Nat.mod_eq_of_lt a.isLt]

private theorem reduce_left (x y m : ℕ) :
    (x % m + y) % m = (x + y) % m := by
  calc
    _ = (x % m + y % m) % m := by
      simpa only [Nat.mod_mod] using (Nat.add_mod (x % m) y m)
    _ = _ := (Nat.add_mod x y m).symm

theorem adv_add {m : ℕ} (a : Fin m) (r s : ℕ) :
    adv (adv a r) s = adv a (r + s) := by
  apply Fin.ext
  change ((a.val + r) % m + s) % m = (a.val + (r + s)) % m
  simpa only [Nat.add_assoc] using reduce_left (a.val + r) s m

theorem adv_period {m : ℕ} (a : Fin m) : adv a m = a := by
  apply Fin.ext
  change (a.val + m) % m = a.val
  calc
    _ = (a.val % m + m % m) % m := Nat.add_mod _ _ _
    _ = _ := by simp only [Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt a.isLt]

private theorem adv_swap {m : ℕ} (a b : Fin m) :
    adv a b.val = adv b a.val := by
  apply Fin.ext
  change (a.val + b.val) % m = (b.val + a.val) % m
  rw [Nat.add_comm a.val b.val]

def rotation {m : ℕ} (a : Fin m) : Fin m ≃ Fin m where
  toFun i := adv a i.val
  invFun b := adv b (m - a.val)
  left_inv := by
    intro i
    change adv (adv a i.val) (m - a.val) = i
    have e : a.val + (m - a.val) = m := by have ha := a.isLt; omega
    rw [adv_swap a i, adv_add, e, adv_period]
  right_inv := by
    intro b
    change adv a (adv b (m - a.val)).val = b
    have e : m - a.val + a.val = m := by have ha := a.isLt; omega
    rw [adv_swap a (adv b (m - a.val)), adv_add, e, adv_period]

-- Absence is expressed on indexed times. For the polygon, their range is S.
def Gap {m : ℕ} {T : Type*} [LinearOrder T]
    (t : Fin m → T) (a b : Fin m) : Prop :=
  (t a < t b ∧ ∀ i, ¬ (t a < t i ∧ t i < t b)) ∨
  (t b ≤ t a ∧ (∀ i, ¬ (t a < t i)) ∧ (∀ i, ¬ (t i < t b)))

def Link {m : ℕ} (a b : Fin m) : Prop :=
  a.val + 1 = b.val ∨ (a.val + 1 = m ∧ b.val = 0)

theorem link_of_gap {m : ℕ} {T : Type*} [LinearOrder T]
    {t : Fin m → T} (ht : StrictMono t) {a b : Fin m}
    (g : Gap t a b) : Link a b := by
  rcases g with ⟨hlt, hg⟩ | ⟨_, htail, hhead⟩
  · left
    have hab : a < b := ht.lt_iff_lt.mp hlt
    change a.val < b.val at hab
    by_contra hn
    have hb := b.isLt
    let j : Fin m := ⟨a.val + 1, by omega⟩
    have haj : a < j := Nat.lt_succ_self a.val
    have hjb : j < b := by change a.val + 1 < b.val; omega
    exact hg j ⟨ht haj, ht hjb⟩
  · right
    constructor
    · by_contra hn
      have ha := a.isLt
      let j : Fin m := ⟨a.val + 1, by omega⟩
      have haj : a < j := Nat.lt_succ_self a.val
      exact htail j (ht haj)
    · by_contra hn
      have hb := b.isLt
      let j : Fin m := ⟨0, by omega⟩
      have hjb : j < b := by change 0 < b.val; omega
      exact hhead j (ht hjb)

theorem step_of_link {m : ℕ} {a b : Fin m} (h : Link a b) :
    b = adv a 1 := by
  apply Fin.ext
  change b.val = (a.val + 1) % m
  rcases h with e | ⟨e, z⟩
  · rw [e, Nat.mod_eq_of_lt b.isLt]
  · rw [e, Nat.mod_self, z]

def Chain {m : ℕ} (v : ℕ → Fin m) (L : ℕ) : Prop :=
  ∀ r, r < L → Link (v r) (v (r+1))

theorem chain_of_gaps {m L : ℕ} {T : Type*} [LinearOrder T]
    {t : Fin m → T} (ht : StrictMono t) (v : ℕ → Fin m)
    (hg : ∀ r, r < L → Gap t (v r) (v (r+1))) : Chain v L :=
  fun r hr => link_of_gap ht (hg r hr)

theorem follow {m L : ℕ} {v : ℕ → Fin m} (h : Chain v L) (s : ℕ) :
    ∀ k, s + k ≤ L → v (s+k) = adv (v s) k := by
  intro k
  induction k with
  | zero =>
    intro _
    simpa only [Nat.add_zero] using (adv_zero (v s)).symm
  | succ k ih =>
    intro hk
    calc
      v (s+(k+1)) = adv (v (s+k)) 1 := step_of_link (h (s+k) (by omega))
      _ = adv (adv (v s) k) 1 := congrArg (fun x => adv x 1) (ih (by omega))
      _ = _ := adv_add (v s) k 1

def turns {m : ℕ} (v : ℕ → Fin m) : ℕ → ℕ
  | 0 => 0
  | k+1 => turns v k + (if (v k).val + 1 = m then 1 else 0)

theorem turns_spec {m L : ℕ} {v : ℕ → Fin m} (h : Chain v L) :
    ∀ k, k ≤ L → m * turns v k + (v k).val = (v 0).val + k := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [turns]
  | succ k ih =>
    intro hk
    have prev := ih (by omega)
    rcases h k (by omega) with e | ⟨e, z⟩
    · have hb := (v (k+1)).isLt
      have hn : (v k).val + 1 ≠ m := by omega
      simp only [turns, if_neg hn, Nat.add_zero]
      omega
    · simp only [turns, if_pos e, Nat.mul_add, Nat.mul_one, z, Nat.add_zero]
      omega

theorem closed_once {m L : ℕ} {v : ℕ → Fin m} (h : Chain v L)
    (hc : v L = v 0) (hw : turns v L = 1) :
    L = m ∧ Function.Bijective (fun i : Fin L => v i.val) := by
  have eqn := turns_spec h L (Nat.le_refl L)
  rw [hw, Nat.mul_one, hc] at eqn
  have len : L = m := by omega
  subst L
  refine ⟨rfl, ?_⟩
  have e : (fun i : Fin m => v i.val) =
      (fun i : Fin m => rotation (v 0) i) := by
    funext i
    change v i.val = adv (v 0) i.val
    simpa only [Nat.zero_add] using
      (follow h 0 i.val (by have hi := i.isLt; omega))
  rw [e]
  exact (rotation (v 0)).bijective

-- Small cycles: actual values, wrap vs. skip, full-turn equality, two laps.
example : ([0,1,2,3,4,5,6] : List ℕ).map (fun k => (adv (3 : Fin 4) k).val)
    = [3,0,1,2,3,0,1] := by decide

example : Gap (fun i : Fin 4 => i.val) 3 0 := by unfold Gap; decide
example : ¬ Gap (fun i : Fin 4 => i.val) 3 1 := by unfold Gap; decide
example : ¬ Gap (fun i : Fin 2 => i.val) 0 0 := by unfold Gap; decide
example : Gap (fun i : Fin 1 => i.val) 0 0 := by unfold Gap; decide
example : turns (fun k => adv (3 : Fin 4) k) 8 = 2 := by decide

end VisitChainCore
```