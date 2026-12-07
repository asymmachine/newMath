There are two different diagonal statements here. **From iterated limits alone, one increasing integer sequence \(k\) suffices if cutoff uses \(k_n\) and smoothing uses \(k_{n+1}\).** Using \(k_n\) for *both* is false in that generality. **For the operators in the supplied diff, the same integer can be used for both**, and there is a quantitative bound valid on the entire rectangle of larger scales, not just on the selected diagonal.

The distinction matters for support: one can require the smoothing radius to be small enough for the *particular cutoff already chosen*, without having any uniform support margin.

### 1. Selection theorem

Let \(a_i(r)\to0\) as \(r\to\infty\), and, for each fixed \(i,r\), let \(b_i(r,s)\to0\) as \(s\to\infty\). All indices are natural numbers. Given arbitrary positive tolerances \(t_{ni}\), put
\[
e_{ni}=\min(t_{ni},2^{-(n+1)}).
\]
There is a strictly increasing \(k:\mathbb N\to\mathbb N\) such that, for \(i\le n\),
\[
\begin{aligned}
r\ge k_n &\implies a_i(r)<e_{ni}/2,\\
r\le k_n,\ s\ge k_{n+1} &\implies b_i(r,s)<e_{ni}/2.
\end{aligned}
\]
In particular \(a_i(k_n)+b_i(k_n,s)<e_{ni}\) for **every** \(s\ge k_{n+1}\). Thus any error bounded by that sum meets the prescribed tolerance. If instead the two errors are independent, \(a_i(r)\) and \(b_i(s)\), there is a single threshold \(K_n\) such that the sum is \(<e_{ni}\) for **all** \(r,s\ge K_n\).

**Mechanism.** Let \(u_n\) be the maximum of the first \(n+1\) cutoff tail thresholds at the indicated half-tolerances. Let \(v_n(d)\) be the maximum of the smoothing tail thresholds for \(i\le n,\ r\le d\), again at the stage-\(n\) half-tolerances. Take
\[
k_0=u_0,\qquad
k_{n+1}=\max\{k_n+1,\ u_{n+1},\ v_n(k_n)\}.
\]
The inequalities follow directly from the three terms in the maximum. For independent errors take \(K_n=k_{n+1}\): the first bound applies at every \(r\ge K_n\), and the second can be read at dummy row \(0\) for every \(s\ge K_n\). There is no supremum over infinitely many rows. Given tail moduli the recursion uses only finite maxima; from qualitative convergence alone the least valid tail thresholds need not be computable.

Here is a standalone Lean file targeting Lean 4.33.1 with Mathlib. The predicate theorem is useful independently of seminorms: for example, its inner predicate can conjoin an error test with a support condition. No compilation log is supplied, and I do not claim a build.

```lean
import Mathlib

open Filter
open scoped Topology

namespace RegularizationDiagonal

def prefixBound (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => a 0
  | n + 1 => max (prefixBound a n) (a (n + 1))

theorem prefixBound_ge (a : ℕ → ℕ) (n : ℕ) :
    ∀ i, i ≤ n → a i ≤ prefixBound a n := by
  induction n with
  | zero =>
      intro i hi
      have h : i = 0 := by omega
      subst i
      exact le_rfl
  | succ n ih =>
      intro i hi
      by_cases h : i ≤ n
      · exact (ih i h).trans (le_max_left _ _)
      · have he : i = n + 1 := by omega
        subst i
        exact le_max_right _ _

/-- `u n` bounds the outer thresholds; `v n d` bounds the inner
thresholds at stage `n` for rows through `d`. -/
def ladder (u : ℕ → ℕ) (v : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => u 0
  | n + 1 =>
      let d := ladder u v n
      max (d + 1) (max (u (n + 1)) (v n d))

theorem ladder_spec (u : ℕ → ℕ) (v : ℕ → ℕ → ℕ) :
    StrictMono (ladder u v) ∧
    (∀ n, u n ≤ ladder u v n) ∧
    (∀ n, v n (ladder u v n) ≤ ladder u v (n + 1)) := by
  refine ⟨strictMono_nat_of_lt_succ ?_, ?_, ?_⟩
  · intro n
    exact (Nat.lt_succ_self (ladder u v n)).trans_le (le_max_left _ _)
  · intro n
    cases n with
    | zero => exact le_rfl
    | succ n =>
        exact (le_max_left (u (n + 1)) (v n (ladder u v n))).trans
          (le_max_right _ _)
  · intro n
    exact (le_max_right (u (n + 1)) (v n (ladder u v n))).trans
      (le_max_right _ _)

/-- Finite-prefix selection for iterated tails, not product-filter tails. -/
theorem staircase
    (A : ℕ → ℕ → ℕ → Prop) (B : ℕ → ℕ → ℕ → ℕ → Prop)
    (hA : ∀ n i, ∃ d : ℕ, ∀ r ≥ d, A n i r)
    (hB : ∀ n i r, ∃ d : ℕ, ∀ s ≥ d, B n i r s) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      (∀ n i, i ≤ n → ∀ r ≥ k n, A n i r) ∧
      (∀ n i, i ≤ n → ∀ r ≤ k n, ∀ s ≥ k (n + 1), B n i r s) := by
  classical
  let a : ℕ → ℕ → ℕ := fun n i => Nat.find (hA n i)
  let b : ℕ → ℕ → ℕ → ℕ := fun n i r => Nat.find (hB n i r)
  let u : ℕ → ℕ := fun n => prefixBound (a n) n
  let v : ℕ → ℕ → ℕ := fun n d =>
    prefixBound (fun r => prefixBound (fun i => b n i r) n) d
  obtain ⟨hm, hu, hv⟩ := ladder_spec u v
  refine ⟨ladder u v, hm, ?_, ?_⟩
  · intro n i hi r hr
    have h₁ : a n i ≤ u n := prefixBound_ge (a n) n i hi
    have H : ∀ m ≥ a n i, A n i m := Nat.find_spec (hA n i)
    exact H r (h₁.trans ((hu n).trans hr))
  · intro n i hi r hr s hs
    have h₁ : b n i r ≤ prefixBound (fun j => b n j r) n :=
      prefixBound_ge _ n i hi
    have h₂ : prefixBound (fun j => b n j r) n ≤ v n (ladder u v n) :=
      prefixBound_ge (fun t => prefixBound (fun j => b n j t) n)
        (ladder u v n) r hr
    have H : ∀ m ≥ b n i r, B n i r m := Nat.find_spec (hB n i r)
    exact H s (h₁.trans (h₂.trans ((hv n).trans hs)))

def eps (t : ℕ → ℕ → ℝ) (n i : ℕ) : ℝ :=
  min (t n i) (1 / (2 : ℝ) ^ (n + 1))

private theorem realTail {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    {e : ℝ} (he : 0 < e) : ∃ d : ℕ, ∀ m ≥ d, f m < e := by
  have h : ∀ᶠ m in atTop, f m < e := hf.eventually (gt_mem_nhds he)
  exact eventually_atTop.1 h

theorem halfScales
    (a : ℕ → ℕ → ℝ) (b : ℕ → ℕ → ℕ → ℝ) (t : ℕ → ℕ → ℝ)
    (ha : ∀ i, Tendsto (a i) atTop (𝓝 0))
    (hb : ∀ i r, Tendsto (b i r) atTop (𝓝 0))
    (ht : ∀ n i, 0 < t n i) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      (∀ n i, i ≤ n → ∀ r ≥ k n, a i r < eps t n i / 2) ∧
      (∀ n i, i ≤ n → ∀ r ≤ k n, ∀ s ≥ k (n + 1),
        b i r s < eps t n i / 2) := by
  have he (n i : ℕ) : 0 < eps t n i / 2 := by
    have h : 0 < eps t n i := by
      unfold eps
      exact lt_min (ht n i) (by positivity)
    exact div_pos h (by norm_num)
  exact staircase
    (fun n i r => a i r < eps t n i / 2)
    (fun n i r s => b i r s < eps t n i / 2)
    (fun n i => realTail (ha i) (he n i))
    (fun n i r => realTail (hb i r) (he n i))

theorem lagged
    (a : ℕ → ℕ → ℝ) (b : ℕ → ℕ → ℕ → ℝ) (t : ℕ → ℕ → ℝ)
    (ha : ∀ i, Tendsto (a i) atTop (𝓝 0))
    (hb : ∀ i r, Tendsto (b i r) atTop (𝓝 0))
    (ht : ∀ n i, 0 < t n i) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ n i, i ≤ n → ∀ s ≥ k (n + 1),
        a i (k n) + b i (k n) s < eps t n i := by
  obtain ⟨k, hm, hA, hB⟩ := halfScales a b t ha hb ht
  refine ⟨k, hm, ?_⟩
  intro n i hi s hs
  have h₁ := hA n i hi (k n) le_rfl
  have h₂ := hB n i hi (k n) le_rfl s hs
  linarith only [h₁, h₂]

/-- Independent one-parameter majorants give a whole rectangle,
in particular the literal same-index diagonal. -/
theorem commonTail
    (a b t : ℕ → ℕ → ℝ)
    (ha : ∀ i, Tendsto (a i) atTop (𝓝 0))
    (hb : ∀ i, Tendsto (b i) atTop (𝓝 0))
    (ht : ∀ n i, 0 < t n i) :
    ∃ K : ℕ → ℕ, StrictMono K ∧
      ∀ n i, i ≤ n → ∀ r ≥ K n, ∀ s ≥ K n,
        a i r + b i s < eps t n i := by
  obtain ⟨k, hm, hA, hB⟩ :=
    halfScales a (fun i _ s => b i s) t ha (fun i _ => hb i) ht
  refine ⟨fun n => k (n + 1), ?_, ?_⟩
  · intro x y hxy
    exact hm (Nat.succ_lt_succ hxy)
  · intro n i hi r hr s hs
    have h₁ := hA n i hi r ((hm.monotone (Nat.le_succ n)).trans hr)
    have h₂ : b i s < eps t n i / 2 := hB n i hi 0 (Nat.zero_le _) s hs
    linarith only [h₁, h₂]

end RegularizationDiagonal
```

Two obstructions explain the hypotheses. With \(a=0\) and \(b(r,s)=\mathbf 1_{s\le r}\), every fixed row is eventually zero but \(b(k_n,k_n)=1\) for every \(k\). And with \(a_i(r)=\mathbf 1_{r\le i}\), every individual cutoff error is eventually zero but no stage can enforce tolerance \(1/2\) for *all* \(i\). Neither changing to a subsequence on the literal diagonal in the first example nor taking an infinite maximum in the second is valid.

### 2. A rectangular rate for the actual PR operators

Use the Euclidean Fourier setting of `TemperedDistribution/Regularization.lean`. On the scalar Schwartz test space write
\[
 C_R^\eta h(x)=\eta(x/R)h(x),\qquad
 M_S^\chi=\mathcal F^{-1}C_S^\chi\mathcal F,\qquad
 T_{R,S}=M_S^\chi C_R^\eta.
\]
The source's `SchwartzMap.tendsto_fourierMultiplierCLM_comp_inv_smul_smulLeftCLM` uses the same scale in the two slots. Its proof uses `SchwartzMap.tendsto_smulLeftCLM_comp_inv_smul_of_tendsto` on the Fourier side. For a rate, the useful starting point is the **inequality** `SchwartzMap.seminorm_sub_smulLeftCLM_comp_inv_smul_le`, not a subsequence of the source's final `exists_seq` theorem. This also avoids repeating the temperate-growth construction discussed in the supplied proof-quality review.

**Claim.** For every continuous Schwartz seminorm \(p\) there are continuous seminorms \(A_p,B_p,D_p\) such that, for every \(R,S\ge1\) and every test \(h\),
\[
 p(T_{R,S}h-h)
 \ \le\ \frac{A_p(h)}R+\frac{B_p(h)}S+\frac{D_p(h)}{RS}.                 \tag{1}
\]
Here \(\eta,\chi\) satisfy the smoothness, bounded-derivative and equal-to-one-near-zero hypotheses in `SchwartzSpace/Cutoff.lean`.

**Proof.** For either cutoff \(\theta\), choose \(r_\theta>0\) on whose open ball it equals one and nonnegative bounds \(L_j^\theta\) for its derivative norms. For the defining seminorm \(p_{k,m}\) the cited source inequality gives
\[
 p_{k,m}((C_R^\theta-I)h)\le R^{-1}H^\theta_{k,m}(h),\qquad
 H^\theta_{k,m}=\frac1{r_\theta}\sum_{j=0}^m
 {m\choose j}(1+L_j^\theta)p_{k+1,m-j}.
\]
For any continuous seminorm \(q\), choose a finite positive combination of defining seminorms dominating \(q\). Such a combination exists: continuity gives a finite basic neighborhood \(\{\max_\ell c_\ell p_\ell<1\}\) on which \(q<1\); rescaling gives domination by \(2\max_\ell c_\ell p_\ell\), including on its kernel by arbitrary rescaling. Applying the same dominating combination to the \(H^\theta_{k,m}\) gives a continuous seminorm \(H^\theta_q\) with
\[
 q((C_R^\theta-I)h)\le H^\theta_q(h)/R.
\]
Set
\[
 A_p=H^\eta_p,\qquad
 B_p=H^\chi_{p\circ\mathcal F^{-1}}\circ\mathcal F,\qquad
 D_p=H^\eta_{B_p}.
\]
By Fourier conjugation, \(p((M_S^\chi-I)g)\le B_p(g)/S\). Apply this with \(g=C_R^\eta h\) and use
\[
 B_p(C_R^\eta h)\le B_p(h)+D_p(h)/R.
\]
Adding the spatial cutoff error proves (1). In particular the needed uniformity in the *other scale* has been proved, not assumed. ∎

**Explicit common integer.** Each constraint \(i\) may now specify a continuous seminorm \(p_i\) and an entire bounded set \(V_i\) of Schwartz tests, not just one test. Put
\[
 H_i=\sup_{h\in V_i}(A_{p_i}+B_{p_i}+D_{p_i})(h)
\]
with zero for an empty set. Each \(H_i\) is finite by boundedness; there is no bound required on \(i\mapsto H_i\). Start with previous scale zero and take
\[
 K_n=\max\!\left\{\text{previous scale}+1,\
      \max_{i\le n}\left(1+\left\lfloor H_i/e_{ni}\right\rfloor\right)\right\}.
\]
For \(R,S\ge K_n\), (1) is bounded on \(V_i\) by \(H_i/K_n<e_{ni}\) for \(i\le n\). This is a direct numerical instance of the independent-majorant case: at integer parameters \(R=r+1,\ S=s+1\), one can absorb the mixed term into the \(1/R\) term. In particular **one integer \(K_n\) used in both slots works**, and increasing either physical scale cannot invalidate the guarantee. This last assertion concerns the bound, not monotonicity of the actual error.

For the distribution application take smooth compactly supported cutoffs as in the diff, \(X\) complex Banach, \(u\in\mathcal S'(E,X)\), and
\[
 g_S(x)=\big[\mathcal F^{-1}(\chi(\cdot/S))\big](-x),\qquad
 f_{R,S}(x)=\eta(x/R)(g_S*u)(x).
\]
The reflection is needed: `TemperedDistribution.integral_smul_schwartzConvolution` and `SchwartzMap.fourierMultiplierCLM_eq_convolution` give, exactly as in the last pairing calculation in the diff but with distinct scales,
\[
 \int \phi(x) f_{R,S}(x)\,dx=u(T_{R,S}\phi).
\]
This is the bilinear test pairing, without a conjugate on \(\phi\). Use \(p(h)=\|u(h)\|\) in (1). The result is one sequence \(f_{K_n,K_n}\in C_c^\infty(E,X)\) with the specified error **uniformly on each listed bounded test set** \(V_i\) from stage \(i\) on. For an unlisted bounded set, (1) still gives convergence uniformly on it, without its prescribed stage rate. Thus convergence on all tests does not come from treating a countable list as if it exhausted Schwartz space. This bounded-set estimate and its finite-max scale rule are stronger conclusions than the statement of `TemperedDistribution.exists_seq_contDiff_hasCompactSupport_tendsto_integral_smul` in the supplied diff.

### 3. What the selection preserves

* **Reality.** Suppose \(X\) has a conjugation \(J\) and \(u(\bar\phi)=J u(\phi)\). A real spatial cutoff and a real physical kernel give \(J f_{R,S}=f_{R,S}\), by applying reality to the real test \(g_S(x-\cdot)\). For the Fourier construction, Hermitian symmetry \(\chi(-\xi)=\overline{\chi(\xi)}\) gives a real kernel by conjugating the Fourier inversion integral. A real **even** bump suffices; real-valuedness of the frequency symbol alone does not.
* **Symmetry.** If \(H\le O(E)\) fixes both cutoffs and \(u(\phi\circ h^{-1})=\rho(h)u(\phi)\) for \(h\in H\), then \(f_{R,S}(hx)=\rho(h)f_{R,S}(x)\), for a linear action \(\rho\) on \(X\). Indeed orthogonal change of variables fixes the inverse Fourier kernel, so the kernel test at \(hx\) is the kernel test at \(x\) composed with \(h^{-1}\). Multiplication by the invariant spatial cutoff preserves the identity. These are termwise properties, so neither scale selection loses them.
* **Support.** In the PR construction the unconditional inclusion is \(\operatorname{supp} f_{R,S}\subset R\,\operatorname{supp}\eta\). The Fourier kernel is Schwartz, not in general compactly supported in physical space. Exact preservation of \(\operatorname{supp}u\) is impossible in general: a continuous function on \(\mathbb R\) supported on \(\{0\}\) is zero, so such smooth functions cannot approximate \(\delta_0\).

There is a useful **open-support variant** where the lagged rather than the common-scale theorem applies directly. If \(U\) is open and contains \(F=\operatorname{supp}u\), replace the Fourier kernel by a real radial mass-one \(C_c^\infty\) physical mollifier supported in the unit ball, dilated to radius \(1/S\). Then
\[
 \operatorname{supp}f_{R,S}
 \subset (R\,\operatorname{supp}\eta)\cap(F+\overline B(0,1/S)).
\]
Indeed outside the thickening the kernel test misses \(F\), and outside the spatial cutoff the product vanishes. For each fixed \(R\), the compact set \((R\,\operatorname{supp}\eta)\setminus U\), if nonempty, has positive distance from the closed set \(F\) when \(F\ne\varnothing\). Hence \(\operatorname{supp}f_{R,S}\subset U\) is an **inner tail predicate** at that \(R\); the empty cases are immediate. No global distance between \(F\) and \(U^c\) is necessary.

Concretely, list test/seminorm pairs \((\phi_i,p_i)\), use physical scales \(R=r+1,\ S=s+1\), and take \(a_i(r)=p_i(C_R^\eta\phi_i-\phi_i)\). Take \(b_i(r,s)\) to be the \(p_i\)-error of mollifying the fixed test \(C_R^\eta\phi_i\). The first limit is `SchwartzMap.tendsto_smulLeftCLM_comp_inv_smul_atTop`. The second follows because mollification averages translations by vectors of norm at most \(1/S\), and translation of a fixed Schwartz test is continuous in Schwartz space (the source cites `SchwartzMap.continuous_compSubConstCLM`). Conjoin the support predicate with the inner half-error predicate in `staircase`. The two tails intersect by taking the larger threshold. The resulting \(R=k_n+1,\ S=k_{n+1}+1\) meet all stage tolerances **and have compact support inside \(U\) at every stage**.

They still converge against every unlisted test: translations by \(\|y\|\le1\) are equicontinuous on Schwartz space, since \(\|x\|^k\le 2^k(1+\|x-y\|^k)\) bounds each translated defining seminorm by a fixed sum of two seminorms. Thus averaging the translated cutoff error sends it to zero as \(R\to\infty\), while averaging translations of the fixed uncut test tends to that test as \(S\to\infty\). The pairing identity then gives the assertion. This variant preserves an open support neighborhood, not the closed support itself; it is exactly the situation where requiring a uniform smoothing threshold before choosing the cutoff would be unwarranted.