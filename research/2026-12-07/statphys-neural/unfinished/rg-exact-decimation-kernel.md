**Decimation is matrix multiplication without division.** Let \(R\) be a commutative ring with identity. Use a two-element **index set** \(S=\{+,-\}\), with \(\epsilon_+=1_R\) and \(\epsilon_-=-1_R\). Do not take \(S\) to be a subset of \(R\): in characteristic two the indices must still be counted separately. Define
\[
 B_t(x,y)=1+t\epsilon_x\epsilon_y,\qquad
 B_t=\begin{pmatrix}1+t&1-t\\1-t&1+t\end{pmatrix}.
\]
Then the exact one-spin elimination rule, including incoming scalar factors, is
\[
 \boxed{(c B_a)(d B_b)=2cd\,B_{ab}.}
\]
Indeed, the summand at hidden index \(h\), before including \(cd\), is
\[
 1+(a\epsilon_x+b\epsilon_y)\epsilon_h
   +ab\epsilon_x\epsilon_y\epsilon_h^2.
\]
The middle terms sum to zero, and \(\epsilon_h^2=1\) for both indices. This proves the rule even when \(2\) is zero or a zero divisor. It gives an effective parameter **by a forward identity**; it need not be possible to recover that parameter from the resulting matrix.

### Blocks, normalization, and the empty path

For an ordered list \(w=(a_1,\ldots,a_n)\) of bonds, let \(W(w)\) be the endpoint matrix after summing all internal spins. The exact formula is
\[
 W(w)=
 \begin{cases}
 I,& n=0,\\[2pt]
 2^{n-1}B_{\prod_{i=1}^n a_i},&n\ge 1 .
 \end{cases}                                                     \tag{1}
\]
For length zero the endpoints denote the *same vertex*, so the entry is \(\delta_{xy}\). For length one there is no internal sum and the entry is \(B_{a_1}(x,y)\). For length \(n+1\), \(n\ge1\), sum first inside the length-\(n\) subpath, then at its junction with the remaining bond. The one-spin rule contributes one more factor of \(2\) and multiplies the effective parameters. This proves (1).

More generally, \(W(u\,{+\!\!+}\,v)=W(u)W(v)\): for two nonempty paths the contracted index is precisely the spin at the junction; if either path is empty this is the identity law. Thus, for **any** subdivision into blocks \(w_j\), replace each nonempty block by \(B_{\prod w_j}\) and each empty block by \(I\). The single scalar outside the entire matrix product is
\[
 2^{H},\qquad H=\sum_{j:\,|w_j|>0}(|w_j|-1).
\]
In particular \(H=N-r\) for \(N\) bonds in \(r\) nonempty blocks. If the junction spins are retained rather than summed, the same scalar multiplies the product of the corresponding **entries**: the internal sums in different blocks then have disjoint indices. For periodic closure one takes the trace. In particular
\[
 \operatorname{tr} W(w)=2^n(1+\textstyle\prod w)
\]
also at \(n=0\), when both sides equal \(2\).

Write \(W_n(t)\) for a homogeneous path. A useful all-length identity is
\[
                 2W_n(t)=2^n B_{t^n}.
\]
At zero this says \(2I=B_1\), **not** \(I=B_1\). There is no universal unscaled-bond parametrization of the empty path, even allowing a prefactor in the ring: over \(\mathbb Z\), \(I=c B_t\) would give \(c(1+t)=1,\ c(1-t)=0\), hence \(2c=1\).

### Dyadic RG and exact checks

One dyadic step on \(cB_t\) is \((c,t)\mapsto(2c^2,t^2)\). After \(k\ge0\) steps its block length is \(L=2^k\), and the result is
\[
                    \boxed{c^L\,2^{L-1} B_{t^L}.}               \tag{2}
\]
Indeed squaring concatenates two identical paths, and there are \(L\) copies of the initial scalar and \(L-1\) summed spins. In particular step zero leaves the input unchanged; it is a length-*one* block, not a length-zero block.

Here are the entries for small lengths with initial scalar one:
    
| length | equal endpoints | unequal endpoints |
|---:|---:|---:|
| 0 | \(1\) | \(0\) |
| 1 | \(1+t\) | \(1-t\) |
| 2 | \(2(1+t^2)\) | \(2(1-t^2)\) |
| 3 | \(4(1+t^3)\) | \(4(1-t^3)\) |
| 4 | \(8(1+t^4)\) | \(8(1-t^4)\) |

For example at \(t=-1/2\), the entry pairs at lengths \(2,3,4\) are respectively \((5/2,3/2),(7/2,9/2),(17/2,15/2)\). An odd block preserves the negative sign of the homogeneous effective parameter; a dyadic step squares it. For unlike neighboring parameters \(t,-t\) the result is \(2B_{-t^2}\), not \(2B_{t^2}\).

**Check against the RG source.** The anchor in `dynamics-pool/source-notes.md` is the [Konstanz lecture notes, §1.8.4, p. 39](https://www.zilberberg.uni-konstanz.de/home/docs/CSP/CompStatPhysPartI_notes.pdf). One can check the quoted \(K'\) and the normalization independently in the real Boltzmann convention. A raw bond is \(E_K(x,y)=e^{K\epsilon_x\epsilon_y}=\cosh K\,B_{\tanh K}(x,y)\). The equal- and unequal-endpoint entries of \(E_K^2\) are \(2\cosh(2K)\) and \(2\), respectively. Equating these to \(A e^{K'}\) and \(A e^{-K'}\) gives
\[
 K'=\tfrac12\log\cosh(2K),\qquad A=2\sqrt{\cosh(2K)}.
\]
Thus \(\tanh K'=\tanh^2 K\), including for \(K<0\). The raw-bond scalar \(A\) and the \(B\)-bond scalar \(2\) are in **different conventions**. More generally, for a nonempty block of finite real \(K_i\), take \(\tanh K_{\rm eff}=\prod_i\tanh K_i\); (1) gives raw scalar \(2^{n-1}\prod_i\cosh K_i/\cosh K_{\rm eff}\). This comparison checks the formula identified by the supplied source note; it is not an attribution of the arbitrary-ring theorem to the lecture. The supplied diff's `TauCeti.Probability.tvBetweenStarts_twoStateChain` is a TV-distance theorem and is not used here.

### Standalone Lean file

The file targets Lean 4.33.1 using `Lean.Grind.CommRing`, with no Mathlib or Tau Ceti import. Matrices are functions on two `Bool` indices; `mm` writes out the whole contracted sum. `pw` is natural power defined by multiplication, so none of the normalization statements use field division. The principal results are `IsingRG.decimate`, `IsingRG.chain_nonempty`, `IsingRG.blocks`, `IsingRG.line_twice`, and `IsingRG.rg_closed_scaled`. No compilation log is available; I do not claim a checked build.

```lean
import Std
import Lean

namespace IsingRG

open Lean.Grind

universe u
abbrev Mat (R : Type u) := Bool → Bool → R

variable {R : Type u} [Lean.Grind.CommRing R]

-- false is the + index, true is the - index.
def spin : Bool → R
  | false => 1
  | true  => -1

def B (t : R) : Mat R := fun x y =>
  1 + t * spin (R := R) x * spin (R := R) y

def eye : Mat R := fun x y => if x = y then 1 else 0

def mm (A D : Mat R) : Mat R := fun x y =>
  A x false * D false y + A x true * D true y

def sc (c : R) (A : Mat R) : Mat R := fun x y => c * A x y

theorem eye_l (A : Mat R) : mm eye A = A := by
  funext x y
  cases x <;> simp [mm, eye] <;> grind

theorem eye_r (A : Mat R) : mm A eye = A := by
  funext x y
  cases y <;> simp [mm, eye] <;> grind

theorem mm_assoc (A D E : Mat R) :
    mm (mm A D) E = mm A (mm D E) := by
  funext x y
  simp only [mm] <;> grind

theorem sc_one (A : Mat R) : sc 1 A = A := by
  funext x y
  simp only [sc] <;> grind

theorem sc_sc (c d : R) (A : Mat R) :
    sc c (sc d A) = sc (c*d) A := by
  funext x y
  simp only [sc] <;> grind

theorem mm_scR (A : Mat R) (d : R) (D : Mat R) :
    mm A (sc d D) = sc d (mm A D) := by
  funext x y
  simp only [mm, sc] <;> grind

theorem mm_sc (c d : R) (A D : Mat R) :
    mm (sc c A) (sc d D) = sc (c*d) (mm A D) := by
  funext x y
  simp only [mm, sc] <;> grind

theorem decimate (a b : R) :
    mm (B a) (B b) = sc 2 (B (a*b)) := by
  funext x y
  cases x <;> cases y <;> simp only [mm, B, spin, sc] <;> grind

theorem scaled_decimate (c d a b : R) :
    mm (sc c (B a)) (sc d (B b)) = sc (c*d*2) (B (a*b)) := by
  rw [mm_sc, decimate, sc_sc]

theorem opposite (t : R) :
    mm (B t) (B (-t)) = sc 2 (B (-(t*t))) := by
  have h : t * (-t) = -(t*t) := by grind
  rw [decimate, h]

theorem double_eye : sc 2 (eye : Mat R) = B (1 : R) := by
  funext x y
  cases x <;> cases y <;> simp [sc, eye, B, spin] <;> grind

def pw (a : R) : Nat → R
  | 0   => 1
  | n+1 => pw a n * a

theorem pw_add (a : R) (m n : Nat) :
    pw a (m+n) = pw a m * pw a n := by
  induction n with
  | zero =>
    change pw a m = pw a m * 1
    grind
  | succ n ih =>
    change pw a (m+n) * a = pw a m * (pw a n * a)
    rw [ih] <;> grind

def prodR : List R → R
  | []      => 1
  | a :: as => a * prodR as

-- Summed path with two marked endpoints.
def chain : List R → Mat R
  | []      => eye
  | a :: as => mm (B a) (chain as)

theorem chain_append (xs ys : List R) :
    chain (xs ++ ys) = mm (chain xs) (chain ys) := by
  induction xs with
  | nil => exact (eye_l (chain ys)).symm
  | cons a xs ih =>
    change mm (B a) (chain (xs ++ ys)) =
      mm (mm (B a) (chain xs)) (chain ys)
    rw [ih, mm_assoc]

theorem chain_nonempty (a : R) (xs : List R) :
    chain (a :: xs) = sc (pw (2 : R) xs.length) (B (a * prodR xs)) := by
  induction xs generalizing a with
  | nil =>
    change mm (B a) eye = sc (1 : R) (B (a * 1))
    have h : a * 1 = a := by grind
    rw [eye_r, h, sc_one]
  | cons b bs ih =>
    change mm (B a) (chain (b :: bs)) =
      sc (pw (2 : R) bs.length * 2) (B (a * (b * prodR bs)))
    rw [ih b, mm_scR, decimate, sc_sc]

-- A subdivision may contain empty blocks. Only internal spins count.
def holes {α : Type u} : List α → Nat
  | []      => 0
  | _ :: xs => xs.length

def hidden {α : Type u} : List (List α) → Nat
  | []      => 0
  | b :: bs => holes b + hidden bs

def reduced : List R → Mat R
  | []      => eye
  | a :: as => B (a * prodR as)

def compose : List (Mat R) → Mat R
  | []      => eye
  | A :: As => mm A (compose As)

theorem chain_block (b : List R) :
    chain b = sc (pw (2 : R) (holes b)) (reduced b) := by
  cases b with
  | nil => exact (sc_one (eye : Mat R)).symm
  | cons a xs => exact chain_nonempty a xs

theorem blocks (bs : List (List R)) :
    chain bs.flatten =
      sc (pw (2 : R) (hidden bs)) (compose (bs.map reduced)) := by
  induction bs with
  | nil => exact (sc_one (eye : Mat R)).symm
  | cons b bs ih =>
    change chain (b ++ bs.flatten) =
      sc (pw (2 : R) (holes b + hidden bs))
        (mm (reduced b) (compose (bs.map reduced)))
    rw [chain_append, ih, chain_block b, mm_sc,
        pw_add (2 : R) (holes b) (hidden bs)]

def traceM (A : Mat R) : R := A false false + A true true

theorem trace_scB (c t : R) :
    traceM (sc c (B t)) = (c*2)*(1+t) := by
  simp only [traceM, sc, B, spin] <;> grind

theorem trace_chain (xs : List R) :
    traceM (chain xs) = pw (2 : R) xs.length * (1 + prodR xs) := by
  cases xs with
  | nil => simp [traceM, chain, eye, pw, prodR] <;> grind
  | cons a xs => rw [chain_nonempty, trace_scB]

def copies {α : Type u} (a : α) : Nat → List α
  | 0   => []
  | n+1 => a :: copies a n

def line (t : R) (n : Nat) : Mat R := chain (copies t n)

theorem line_zero (t : R) : line t 0 = eye := rfl

theorem line_add (t : R) (m n : Nat) :
    line t (m+n) = mm (line t m) (line t n) := by
  induction m with
  | zero =>
    rw [Nat.zero_add]
    exact (eye_l (line t n)).symm
  | succ m ih =>
    rw [Nat.succ_add]
    change mm (B t) (line t (m+n)) = mm (mm (B t) (line t m)) (line t n)
    rw [ih, mm_assoc]

theorem line_succ (t : R) (n : Nat) :
    line t (n+1) = sc (pw (2 : R) n) (B (pw t (n+1))) := by
  induction n with
  | zero =>
    change mm (B t) eye = sc (1 : R) (B (1*t))
    have h : 1*t = t := by grind
    rw [eye_r, h, sc_one]
  | succ n ih =>
    change mm (B t) (line t (n+1)) =
      sc (pw (2 : R) n * 2) (B (pw t (n+1) * t))
    have h : t * pw t (n+1) = pw t (n+1) * t := by grind
    rw [ih, mm_scR, decimate, sc_sc, h]

theorem line_pos (t : R) (n : Nat) (hn : 0 < n) :
    line t n = sc (pw (2 : R) (n-1)) (B (pw t n)) := by
  cases n with
  | zero => omega
  | succ m =>
    have h : m.succ - 1 = m := by omega
    rw [h]
    exact line_succ t m

theorem line_twice (t : R) (n : Nat) :
    sc 2 (line t n) = sc (pw (2 : R) n) (B (pw t n)) := by
  cases n with
  | zero =>
    change sc 2 (eye : Mat R) = sc (1 : R) (B (1 : R))
    rw [sc_one, double_eye]
  | succ m =>
    change sc 2 (line t (m+1)) =
      sc (pw (2 : R) m * 2) (B (pw t (m+1)))
    have h : (2 : R) * pw (2 : R) m = pw (2 : R) m * 2 := by grind
    rw [line_succ, sc_sc, h]

-- Iteration is defined on actual matrices, not on proposed parameters.
def rg (A : Mat R) : Nat → Mat R
  | 0   => A
  | k+1 => mm (rg A k) (rg A k)

theorem width_step (k : Nat) :
    (2 : Nat)^(k+1) = 2^k + 2^k := by
  rw [Nat.pow_succ] <;> omega

theorem width_pos (k : Nat) : 0 < (2 : Nat)^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [width_step k] <;> omega

theorem rg_length (t : R) (k : Nat) :
    rg (B t) k = line t ((2 : Nat)^k) := by
  induction k with
  | zero => exact (eye_r (B t)).symm
  | succ k ih =>
    calc
      rg (B t) (k+1) = mm (line t (2^k)) (line t (2^k)) := by
        change mm (rg (B t) k) (rg (B t) k) = _
        rw [ih]
      _ = line t (2^k + 2^k) := (line_add t _ _).symm
      _ = line t (2^(k+1)) := by rw [width_step k]

theorem rg_closed (t : R) (k : Nat) :
    rg (B t) k =
      sc (pw (2 : R) ((2 : Nat)^k - 1)) (B (pw t ((2 : Nat)^k))) := by
  rw [rg_length]
  exact line_pos t _ (width_pos k)

theorem rg_scale (c : R) (A : Mat R) (k : Nat) :
    rg (sc c A) k = sc (pw c ((2 : Nat)^k)) (rg A k) := by
  induction k with
  | zero =>
    change sc c A = sc (1*c) A
    have h : 1*c = c := by grind
    rw [h]
  | succ k ih =>
    change mm (rg (sc c A) k) (rg (sc c A) k) =
      sc (pw c ((2 : Nat)^(k+1))) (mm (rg A k) (rg A k))
    rw [ih, mm_sc, width_step k, pw_add c (2^k) (2^k)]

theorem rg_closed_scaled (c t : R) (k : Nat) :
    rg (sc c (B t)) k =
      sc (pw c ((2 : Nat)^k) * pw (2 : R) ((2 : Nat)^k - 1))
        (B (pw t ((2 : Nat)^k))) := by
  rw [rg_scale, rg_closed, sc_sc]

theorem line_two (t : R) : line t 2 = sc 2 (B (t*t)) := by
  change mm (B t) (mm (B t) eye) = _
  rw [eye_r, decimate]

theorem line_four (t : R) : line t 4 = sc 8 (B ((t*t)*(t*t))) := by
  have h : (2 : R)*2*2 = 8 := by grind
  calc
    line t 4 = mm (line t 2) (line t 2) := line_add t 2 2
    _ = _ := by rw [line_two, scaled_decimate, h]

end IsingRG
```