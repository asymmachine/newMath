For a periodic chain with \(N\ge 1\) **indexed bonds**, \(s_N=s_0\), and no field, the partition function in the high-temperature variables is
\[
\boxed{\quad
Z_N^B(t_0,\ldots,t_{N-1})
:=\sum_{s_0,\ldots,s_{N-1}=\pm1}
       \prod_{i=0}^{N-1}(1+t_i s_i s_{i+1})
=2^N\left(1+\prod_{i=0}^{N-1}t_i\right).
\quad}
\]
In particular the \(N=1\) bond is a self-bond, and \(N=2\) has two bonds, not one edge counted once. The identity is polynomial; the restriction \(|t_i|<1\) is needed for the interpretation \(t_i=\tanh K_i\) with finite real couplings, not for the algebra.

### Transfer proof and the zero-length convention

Take the first matrix index to be the incoming spin. Summing the intermediate spin gives
\[
(B_a B_b)(s,v)
=\sum_{u=\pm1}(1+asu)(1+buv)=2(1+absv).
\]
Here the terms linear in \(u\) vanish and \(u^2=1\). Induction, starting with **one** bond, therefore gives the full open-chain transfer matrix
\[
B_{t_0}\cdots B_{t_{N-1}}
=2^{N-1}B_{\prod_i t_i}\qquad(N\ge1).
\]
Taking the trace both identifies the outgoing spin with the incoming spin and sums that spin. Thus it counts each indexed periodic configuration exactly once, with no quotient by translations or global spin flip. Since \(\operatorname{tr}B_p=2(1+p)\), this proves the boxed formula. In particular,
\[
B_t^N=2^{N-1}B_{t^N},\qquad
\operatorname{tr}(B_t^N)=2^N(1+t^N)\qquad(N\ge1).
\]

**At \(N=0\)** the empty matrix product is \(I_2\), of trace \(2\): there are two choices of base spin for a closed walk of length zero. The scalar trace formula still evaluates to \(2^0(1+t^0)=2\), including at \(t=0\). In contrast, the spin sum on a graph with **no sites** is \(1\): there is one empty configuration of weight one. These are different definitions at zero length. One must not use the positive-length matrix formula with truncated natural-number subtraction at \(N=0\).

Restoring the Boltzmann weights uses \(e^{K_i su}=\cosh K_i\, B_{\tanh K_i}(s,u)\). Hence for \(N\ge1\),
\[
Z_N^{\rm phys}
=\left(\prod_i 2\cosh K_i\right)\left(1+\prod_i\tanh K_i\right),
\qquad
Z_N^{\rm phys}(K)=(2\cosh K)^N+(2\sinh K)^N .
\]

### Dyadic decimation, including the scalar

Write \(N=mq\), \(m\ge1\), \(q=2^r\), and keep the spins at sites \(0,q,\ldots,(m-1)q\). Let \(p_j=\prod_{\ell=0}^{q-1}t_{jq+\ell}\). **For each fixed assignment of kept spins** \(v_j\), summing the deleted spins gives
\[
2^{m(q-1)}\prod_{j=0}^{m-1}B_{p_j}(v_j,v_{j+1}),\qquad v_m=v_0 .
\]
Indeed, the interiors of the blocks are disjoint, and the fixed-endpoint matrix for each block is \(2^{q-1}B_{p_j}\). Summing the kept spins now gives
\[
Z_{mq}^B(\mathbf t)=2^{m(q-1)} Z_m^B(\mathbf p).
\]
In particular, one dyadic step on \(2m\) homogeneous bonds contributes \(2^m\), not \(2\), and the final \(m=1\) trace still sums a spin. These factors also follow by comparing the two arbitrary-chain partition formulas: their factors \(1+\prod_i t_i\) are identical, and their powers of two differ by \(m(q-1)\).

In physical variables the scalar **per block** is
\[
C_j=2^{q-1}\frac{\prod_{\ell=0}^{q-1}\cosh K_{jq+\ell}}{\cosh K'_j},
\qquad K'_j=\operatorname{atanh}p_j.
\]
For two equal bonds, the fixed-endpoint sums for equal and opposite endpoints are \(2\cosh(2K)\) and \(2\), respectively. Solving \(C e^{K'}=2\cosh(2K)\), \(C e^{-K'}=2\) gives
\[
K'=\tfrac12\log\cosh(2K),\qquad C=2\sqrt{\cosh(2K)}.
\]
This is the decimation convention in the supplied Zilberberg lecture-note anchor, §1.8.4, p. 39. The arbitrary-chain trace and its scalar above are derived here, not assumed from the binary decimation rule.

Two source distinctions matter. In PR54519, `TauCeti.inhomProd_succ` and `TauCeti.inhomProd_add` put the *later* kernel on the left of kernel composition; `ProbabilityTheory.Kernel.inhomProd_const` identifies the constant sequence with powers. With incoming spins indexing **rows**, chronological matrix multiplication instead writes the earlier matrix on the left. Also, the stochastic matrix for \(|t|\le1\) is \(B_t/2\), not \(B_t\). Its two switching probabilities are \(a=b=(1-t)/2\). PR48942's `TauCeti.Probability.tvBetweenStarts_twoStateChain` thus gives the distance \(|t|^N\); this is not the signed correction \(t^N\) in the partition function.

### Lean proof text

This is a standalone file targeting Lean 4.33.1 with matching Mathlib. No compilation log is available; I do not claim a checked build. `walks` is a recursive finite spin sum, `basedZ` closes it by summing the base spin, and `spinZ` uses the no-site convention. The block theorem works over a commutative ring without division by two.

```lean
import Mathlib

open scoped BigOperators

noncomputable section

namespace TauCeti.PeriodicIsing

abbrev M (R : Type*) := Matrix (Fin 2) (Fin 2) R

variable {R : Type*} [CommRing R]

def spin (S : Type*) [CommRing S] (i : Fin 2) : S :=
  if i = 0 then 1 else -1

def scaledBond (c t : R) : M R :=
  fun i j => c * (1 + t * spin R i * spin R j)

def bond (t : R) : M R := scaledBond 1 t

theorem scaledBond_as_smul (c t : R) :
    scaledBond c t = c • bond t := by
  funext i j
  change c * (1 + t * spin R i * spin R j) =
    c * (1 * (1 + t * spin R i * spin R j))
  simp

theorem scaledBond_mul (c t d u : R) :
    scaledBond c t * scaledBond d u = scaledBond (2 * c * d) (t * u) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, scaledBond, spin] <;> ring

theorem trace_scaledBond (c t : R) :
    Matrix.trace (scaledBond c t) = 2 * c * (1 + t) := by
  change (∑ i : Fin 2, scaledBond c t i i) = _
  norm_num [Fin.sum_univ_two, scaledBond, spin] <;> ring

theorem trace_id_two : Matrix.trace (1 : M R) = (2 : R) := by
  change (∑ i : Fin 2, (1 : M R) i i) = 2
  simp [Fin.sum_univ_two, Matrix.one_apply] <;> ring

theorem bond_pow_succ (t : R) (n : ℕ) :
    bond t ^ (n + 1) = scaledBond ((2 : R) ^ n) (t ^ (n + 1)) := by
  induction n with
  | zero => simp [bond]
  | succ n ih =>
    rw [pow_succ (bond t) (n + 1), ih]
    change scaledBond ((2 : R) ^ n) (t ^ (n + 1)) * scaledBond 1 t = _
    rw [scaledBond_mul, pow_succ t (n + 1), pow_succ (2 : R) n] <;>
      congr 1 <;> ring

theorem trace_bond_pow (t : R) (n : ℕ) :
    Matrix.trace (bond t ^ n) = (2 : R) ^ n * (1 + t ^ n) := by
  cases n with
  | zero => simp only [pow_zero, trace_id_two] <;> ring
  | succ n =>
    rw [bond_pow_succ, trace_scaledBond, pow_succ (2 : R) n] <;> ring

-- Ordered list of bonds, with the earliest on the left.
def transfer : List R → M R
  | [] => 1
  | t :: ts => bond t * transfer ts

theorem transfer_replicate (n : ℕ) (t : R) :
    transfer (List.replicate n t) = bond t ^ n := by
  induction n with
  | zero => simp [transfer]
  | succ n ih =>
    simp only [List.replicate_succ, transfer, ih, pow_succ']

theorem transfer_append (xs ys : List R) :
    transfer (xs ++ ys) = transfer xs * transfer ys := by
  induction xs with
  | nil => simp [transfer]
  | cons t ts ih =>
    change bond t * transfer (ts ++ ys) = (bond t * transfer ts) * transfer ys
    rw [ih, mul_assoc]

theorem transfer_nonempty (t : R) (ts : List R) :
    transfer (t :: ts) = scaledBond ((2 : R) ^ ts.length) (t * ts.prod) := by
  induction ts generalizing t with
  | nil => simp [transfer, bond]
  | cons u us ih =>
    change bond t * transfer (u :: us) =
      scaledBond ((2 : R) ^ (u :: us).length) (t * (u :: us).prod)
    rw [ih u, bond, scaledBond_mul]
    simp only [List.length_cons, List.prod_cons, pow_succ] <;>
      congr 1 <;> ring

theorem trace_transfer (ts : List R) :
    Matrix.trace (transfer ts) = (2 : R) ^ ts.length * (1 + ts.prod) := by
  cases ts with
  | nil =>
    change Matrix.trace (1 : M R) = (2 : R) ^ 0 * (1 + 1)
    rw [trace_id_two] <;> ring
  | cons t ts =>
    rw [transfer_nonempty, trace_scaledBond]
    simp only [List.length_cons, List.prod_cons, pow_succ] <;> ring

-- With no remaining bonds, impose equality with the prescribed endpoint.
def walks : List R → Fin 2 → Fin 2 → R
  | [], i, j => (1 : M R) i j
  | t :: ts, i, j => ∑ k : Fin 2, bond t i k * walks ts k j

theorem walks_transfer (ts : List R) (i j : Fin 2) :
    walks ts i j = transfer ts i j := by
  induction ts generalizing i j with
  | nil => rfl
  | cons t ts ih => simp only [walks, transfer, Matrix.mul_apply, ih]

def basedZ (ts : List R) : R := ∑ i : Fin 2, walks ts i i

theorem basedZ_eq_trace (ts : List R) :
    basedZ ts = Matrix.trace (transfer ts) := by
  change (∑ i : Fin 2, walks ts i i) = ∑ i : Fin 2, transfer ts i i
  simp only [walks_transfer]

theorem basedZ_formula (ts : List R) :
    basedZ ts = (2 : R) ^ ts.length * (1 + ts.prod) :=
  (basedZ_eq_trace ts).trans (trace_transfer ts)

def spinZ : List R → R
  | [] => 1
  | t :: ts => basedZ (t :: ts)

theorem spinZ_nil : spinZ ([] : List R) = 1 := rfl

theorem spinZ_cons (t : R) (ts : List R) :
    spinZ (t :: ts) = (2 : R) ^ (ts.length + 1) * (1 + t * ts.prod) := by
  change basedZ (t :: ts) = _
  simpa only [List.length_cons, List.prod_cons] using basedZ_formula (t :: ts)

-- Each pair is a nonempty block: first coupling and remaining couplings.
def fineList : List (R × List R) → List R
  | [] => []
  | (t, ts) :: ps => (t :: ts) ++ fineList ps

def coarseList : List (R × List R) → List R
  | [] => []
  | (t, ts) :: ps => (t * ts.prod) :: coarseList ps

private theorem scale_mul_scale (a b : R) (X Y : M R) :
    (a • X) * (b • Y) = (a * b) • (X * Y) := by
  funext i j
  change (∑ k : Fin 2, (a * X i k) * (b * Y k j)) =
    (a * b) * (∑ k : Fin 2, X i k * Y k j)
  simp only [Fin.sum_univ_two] <;> ring

private theorem trace_scale (a : R) (X : M R) :
    Matrix.trace (a • X) = a * Matrix.trace X := by
  change (∑ i : Fin 2, a * X i i) = a * (∑ i : Fin 2, X i i)
  simp only [Fin.sum_univ_two] <;> ring

-- k interior spins per block. No homogeneity hypothesis on the bonds.
theorem group_matrix (k : ℕ) (ps : List (R × List R))
    (h : ∀ p ∈ ps, p.2.length = k) :
    transfer (fineList ps) =
      ((2 : R) ^ (ps.length * k)) • transfer (coarseList ps) := by
  revert h
  induction ps with
  | nil =>
    intro h
    simp [fineList, coarseList]
  | cons p ps ih =>
    rcases p with ⟨t, ts⟩
    intro h
    have h₁ : ts.length = k := h (t, ts) (by simp)
    have h₂ : ∀ p ∈ ps, p.2.length = k := by
      intro p hp
      exact h p (by simp [hp])
    change transfer ((t :: ts) ++ fineList ps) =
      ((2 : R) ^ ((ps.length + 1) * k)) •
        (bond (t * ts.prod) * transfer (coarseList ps))
    rw [transfer_append, transfer_nonempty, scaledBond_as_smul, h₁, ih h₂,
      scale_mul_scale, Nat.add_mul, Nat.one_mul, pow_add,
      mul_comm ((2 : R) ^ k) ((2 : R) ^ (ps.length * k))]

theorem dyadic_partition (r : ℕ) (ps : List (R × List R))
    (h : ∀ p ∈ ps, p.2.length + 1 = 2 ^ r) :
    basedZ (fineList ps) =
      (2 : R) ^ (ps.length * (2 ^ r - 1)) * basedZ (coarseList ps) := by
  have hk : ∀ p ∈ ps, p.2.length = 2 ^ r - 1 := by
    intro p hp
    have he := h p hp
    omega
  simp only [basedZ_eq_trace]
  rw [group_matrix (2 ^ r - 1) ps hk, trace_scale]

-- Enumerate the spin sums, without rewriting by the partition formula.
example : basedZ ([-1/2, -1/2, -1/2] : List ℚ) = 7 := by
  norm_num [basedZ, walks, Fin.sum_univ_two, bond, scaledBond, spin,
    Matrix.one_apply]

example : basedZ ([1/2, -1/3, 1/4, 2/5] : List ℚ) = 236/15 := by
  norm_num [basedZ, walks, Fin.sum_univ_two, bond, scaledBond, spin,
    Matrix.one_apply]

end TauCeti.PeriodicIsing
```

### Exact enumeration checks

A second way to enumerate is by the set of walls \(D=\{i:s_i\ne s_{i+1}\}\). For \(N\ge1\), each even subset occurs **twice**: the initial spin and \(D\) reconstruct the configuration, and even parity is exactly the closing condition. In a homogeneous ring the contribution for \(d\) even is consequently \(2\binom Nd(1-t)^d(1+t)^{N-d}\).

| \(N\) | \(t\) | Contributions in increasing even wall count | \(Z_N^B\) |
|---:|---:|---|---:|
| 1 | \(1/2\) | \(3\) | \(3\) |
| 2 | \(1/2\) | \(9/2,\ 1/2\) | \(5\) |
| 3 | \(-1/2\) | \(1/4,\ 27/4\) | \(7\) |
| 4 | \(1/2\) | \(81/8,\ 27/4,\ 1/8\) | \(17\) |

For the inhomogeneous list \((1/2,-1/3,1/4,2/5)\), use denominator \(120\). For one choice of initial spin the weight numerators, ordered as no walls, the six lexicographically ordered wall pairs, then all walls, are
\[
210;\quad 140,\ 42,\ 30,\ 252,\ 180,\ 54;\quad 36.
\]
Thus the direct spin sum is \(2(944)/120=236/15\). Pair decimation gives \((-1/6,1/10)\); its two-spin sum is
\[
2(5/6)(11/10)+2(7/6)(9/10)=59/15 .
\]
The missing factor to recover the original is precisely \(2^2\). A further decimation gives the self-bond \(-1/60\), with spin sum \(2(1-1/60)=59/30\) and cumulative factor \(2^3\).

### What analyticity does and does not show

At finite \(N\), \(Z_N^B\) is polynomial, and the physical partition function is positive at finite real couplings, so its real logarithm is analytic there. This alone decides **neither** presence nor absence of a thermodynamic singularity. For a counterexample to inference of absence, \(Z_N(h)=e^{Nh}+e^{-Nh}\) is positive and real analytic for every \(N\), yet
\[
0\le N^{-1}\log Z_N(h)-|h|\le N^{-1}\log 2 .
\]
Even uniform convergence on the real axis here leaves a cusp in the limiting pressure.

For the homogeneous Ising ring there is instead a **limit calculation**. At finite real \(K\), \(|\tanh K|<1\), and
\[
\frac1N\log Z_N^{\rm phys}(K)
=\log(2\cosh K)+\frac1N\log(1+\tanh^N K)
\longrightarrow \log(2\cosh K).
\]
It is the identified limit that is analytic in \(K\). If the question concerns a cusp in the **field**, analyticity along \(h=0\) alone would not test that either. With dimensionless field \(h\), the transfer matrix \(e^{Ksu+h(s+u)/2}\) has diagonal entries \(e^{K\pm h}\) and off-diagonal entry \(e^{-K}\). Its quadratic characteristic equation gives
\[
\lambda_\pm=e^K\cosh h\ \pm\sqrt{e^{2K}\sinh^2 h+e^{-2K}} .
\]
Both the center and the square root are strictly positive for finite real \(K,h\), hence \(|\lambda_-|<\lambda_+\). Taking the periodic trace and then the pressure limit gives \(\log\lambda_+\), real analytic also across \(h=0\). Thus the absence of a finite-real-parameter pressure singularity in this chain follows from control of the thermodynamic limit, not from assigning a phase-transition verdict to any finite model.