**Verdict: Woomou’s fixed-window coalescence theorem and density-zero reduction are correct as stated.** I find no false inequality in (1), (2), (3), the fiber bound, or the bound on \(D_{b,k}\). The reduction concerns the density of **possible states at a specified modulus**, not the density of moduli at which a trajectory hits zero.

There is also a strict additive-combinatorial improvement to (2) at the **same window lengths**. For example, at every multiple \(M\) of \(2048\), the last eleven binary steps leave at most \(7M/64\) states, improving \(M/8\). The improvement extends to every base and every \(h\ge3\).

### 1. Audit of the proposed proof

**One step and the block bound.** Two inputs \(x,x'\) have the same image exactly when \(m+1\mid b(x-x')\), equivalently \((m+1)/\gcd(b,m+1)\mid x-x'\). Thus the nonempty classes are exactly the fibers. A fiber of size \(c\) contributes \(c-1\) to cardinal descent and \(\binom c2\) to the pair count. Both formulas are correct, including for an empty incoming set.

At step \(i\), the input is less than \(m+i-1\), so its quotient \(d_i\) is in \([b]=\{0,\ldots,b-1\}\). Iteration gives the stated identity with a **minus** sign. Modulo \(b^t\), the signed coefficient has order
\[
\frac{b^t}{\gcd(b^t,(m+i)b^{t-i})}
=\frac{b^i}{\gcd(b^i,m+i)}.
\]
The multiples indexed by \([b]\) therefore give exactly the minimum of \(b\) and this order as a *formal digit set*. The size of the sum of the digit sets is at most the product of their sizes. This requires neither independence nor realizability of digit words. Each resulting residue has at most \(\lceil(m+t)/b^t\rceil\) representatives, proving (1).

**Forced coalescence and window placement.** The indices \(r_j\) strictly increase, and every increment from \(r_j\) onward is divisible by \(b^{r_j}\). For \(m=M-r_h\), both \(M\) and \(r_h-r_j\) are divisible by \(b^{r_j}\); hence so is \(m+r_j\). These are \(h\) distinct factors equal to one in (1). The representative count is exact here because \(b^{r_h}\mid M\). This proves (2). In the binary three-step example, the middle **signed** coefficient is \(-2(M-1)\equiv2\pmod8\); the listed residues \(0,2\) are correct.

For the chosen \(M\), the precise rounding inequality is
\[
0\le M-(n+r)\le Q-1.
\]
Thus the entire favorable block lies between levels \(n\) and \(n+W_h\), proving (3) by monotonicity of image cardinality. For \(n\ge W_h\), one indeed has \(n+W_h\le2n\). For the fiber claim, the \(n\) starts map into at most \(M/b^h\) endpoints at level \(M\), so some fiber has size at least \(\lceil nb^h/M\rceil\); those starts remain together thereafter.

**Sparse embedding and termination reduction.** In a block ending at \(b^k\), the change of index \(u=k-i\) gives the signed coefficient
\[
-(b^k-u)b^u\equiv u b^u\pmod{b^k}.
\]
Since the endpoint itself lies in \([b^k]\), this proves membership in \(D_{b,k}\), not just a congruence with an unspecified representative. At \(k=r_h\) the zero coefficients are at \(u=k-r_j\). For \(\ell\le k\) one actually has the equality
\[
D_{b,k}\bmod b^\ell=D_{b,\ell}:
\]
higher terms vanish and every shorter formal word extends by zeros. The density inequality follows because each lower residue has \(b^{k-\ell}\) lifts. Taking \(\ell=r_h\) proves vanishing relative cardinality.

The exact quantifier in the reduction is: **there is an unbounded set of \(k\) such that, for each of those \(k\), every seed in \(D_{b,k}\) terminates**. Given any one trajectory, choose a tested \(k\) with \(b^k-k\ge n+1\). Even an initially unnormalized trajectory is normalized by that level, so its tail is covered. Nothing in this argument implies that the last positive state merges with zero.

### 2. Sharpening at the same special windows

Put \(K=r_h\), \(P=h-2\), and \(C=b^2-b+1\). For \(h\ge2\),
\[
\boxed{\displaystyle
\frac{|D_{b,K}|}{b^K}
\le \frac1{b^h}
       \left(\frac{C}{b^2}\right)^P
       \left(1+\frac{P(b-1)}{bC}\right).}
\tag{4}
\]
The same right side bounds \(|S_M|/M\) in (2): at any multiple \(M\) of \(b^K\), the formal endpoint residues of the last \(K\) steps are precisely \(D_{b,K}\). By projection, (4) also bounds \(|D_{b,k}|/b^k\) for every \(k\ge K\).

**Proof.** Write \(a_u=u b^u\) in \(\mathbb Z/b^K\mathbb Z\). The useful feature beyond the \(h\) zeros is that several *disjoint pairs of digits have the same difference* \(\Delta=b^{K-b}\).

First, the digit at \(u=K-b\) has coefficient \(\Delta\), since \(K\equiv b+1\pmod{b^b}\). Next, for each \(2\le j<h\), set \(c=K-r_j\) and use the two positions \(c-b,c-b+1\). Direct subtraction gives
\[
a_{c-b+1}-(b-1)a_{c-b}=c\,b^{c-b}\equiv\Delta\pmod{b^K}.
\]
Indeed, \(c=b^{r_j}+\sum_{j<\ell<h}b^{r_\ell}\), and \(r_{j+1}-r_j\ge b\), so \(c/b^{r_j}\equiv1\pmod{b^b}\). The two positions lie strictly between \(K-r_{j+1}\) and \(K-r_j\). Thus all \(P\) pairs are disjoint, avoid the zero positions, and avoid the distinguished digit \(K-b\).

For each pair, group the following two digit assignments together, for \(0\le e<b-1\):
\[
(b-1,e),\qquad (0,e+1).
\]
Their sums differ by \(\Delta\). This partitions the \(b^2\) assignments into \(C=b^2-(b-1)\) groups, of which \(b-1\) have two members. Fix a group for every pair. If \(s\) selected groups have two members, their choices, **together with the distinguished digit**, contribute at most \(b+s\) sums: up to translation they lie in \(\{0,\Delta,\ldots,(b-1+s)\Delta\}\). This is where addition improves on multiplication of the individual bounds.

Summing \(b+s\) over group selections gives
\[
C^P\left(b+\frac{P(b-1)}{C}\right).
\]
The \(h\) zero digits contribute nothing, and there are \(K-h-2P-1\) other free digits. Multiplication by \(b^{K-h-2P-1}\) proves (4). For \(P>0\) the extra factor in (4) is strictly less than one, since
\[
\left(\frac{b^2}{C}\right)^P
=\left(1+\frac{b-1}{C}\right)^P
>1+\frac{P(b-1)}{bC}.
\]

For the binary \(K=11\) example, the identity is particularly transparent:
\[
a_7-a_6=896-384=512\equiv a_9\pmod{2048}.
\]
Those three binary digits have at most seven sums instead of eight. This gives \(|D_{2,11}|\le224\), hence the cap \(7M/64\). This is an upper bound, not a claim that all 224 residues occur.

### 3. How sharp is the formal sumset method for an arbitrary block?

There is a useful answer to the realizability question. Let \(Q=b^t\), \(M=m+t\), and let \(R\subseteq[Q]\) be the **exact sumset** of the signed coefficient sets in (1). Write \(M=qQ+a\), \(0\le a<Q\). Then the residue-count upper bound is
\[
U=q|R|+|R\cap[a]|.
\]
For the full incoming set \([m]\), it is sharp up to an additive constant independent of \(m\):
\[
\boxed{\displaystyle U-(b+b^2+\cdots+b^t)\ \le\ |S_M|\ \le\ U.}
\tag{5}
\]

To prove the lower bound, take an allowed endpoint \(y\in[M]\) and a formal word witnessing \(y\bmod Q\in R\). Run the word backward by \(x_t=y\), \(x_{i-1}=(x_i+(m+i)d_i)/b\). The witnessing congruence modulo \(b^t\) makes every backward division integral, and all values are nonnegative. For the upper normalization constraint, put \(\delta_i=m+i-x_i\). Then
\[
\delta_{i-1}=\frac{\delta_i+(b-1-d_i)(m+i)}{b}-1
\ \ge\ \frac{\delta_i}{b}-1.
\]
If \(\delta_t>b+\cdots+b^t\), induction gives \(\delta_i>0\) all the way to \(i=0\). The backward states are therefore normalized and the word is an actual forward trajectory. Only the last \(b+\cdots+b^t\) positions of \([M]\) can be exceptions. In particular, for fixed \(b,t,m\bmod b^t\), the exact sumset density \(|R|/b^t\) is the true limiting full-image density as \(m\) grows in that class.

### 4. Exact exhaustive Python checks

The first test covers all \(2\le b\le8,\ 1\le m\le64,\ 1\le t\le4\), including **every incoming subset** for \(m\le9\). The second enumerates **every formal word and every normalized input** for \(2\le b\le8,\ b^k\le4096\), and checks the sparse embedding and all lower projections. At the special indices it also checks three successive multiples of the block modulus. This is runnable checker code; I have not executed it here.

```python
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, prod


def walk(b, m, t, x):
    for i in range(1, t + 1):
        x = (b * x) % (m + i)
    return x


def formal_R(b, m, t):
    Q = b**t
    R = {0}
    for i in range(1, t + 1):
        w = -(m + i) * b**(t - i)
        R = {(s + d*w) % Q for s in R for d in range(b)}
    return R


def check_blocks():
    for b in range(2, 9):
        for m in range(1, 65):
            for t in range(1, 5):
                M, Q = m + t, b**t
                R = formal_R(b, m, t)
                p = prod(min(b, b**i // gcd(b**i, m+i))
                         for i in range(1, t+1))
                cap1 = ((M + Q - 1) // Q) * p
                q, a = divmod(M, Q)
                U = q*len(R) + sum(s < a for s in R)
                allowed = {y for y in range(M) if y % Q in R}

                f = [walk(b, m, t, x) for x in range(m)]
                image = set(f)
                assert len(R) <= p and len(allowed) == U <= cap1
                assert image <= allowed
                assert len(image) <= min(m, cap1)

                L = sum(b**i for i in range(1, t+1))
                assert {y for y in allowed if M-y > L} <= image

                if m <= 9:
                    for mask in range(1 << m):
                        I = [x for x in range(m) if (mask >> x) & 1]
                        v = [f[x] for x in I]
                        assert len(set(v)) <= min(len(I), U, cap1)
                        if t == 1:
                            period = M // gcd(b, M)
                            c = Counter(x % period for x in I)
                            assert len(I) - len(set(v)) == sum(
                                n-1 for n in c.values())
                            assert sum(n*(n-1)//2 for n in c.values()) == sum(
                                v[i] == v[j]
                                for i in range(len(v)) for j in range(i))


def word_D(b, k):
    # Independent of walk() and of the iterative sumset algorithm.
    Q = b**k
    w = [u*b**u for u in range(k)]
    return {sum(x*y for x, y in zip(w, digits)) % Q
            for digits in product(range(b), repeat=k)}


def density_cap(b, h):
    if h == 1:
        return Fraction(1, b)
    P, C = h-2, b*b-b+1
    return (Fraction(1, b**h) * Fraction(C, b*b)**P
            * (1 + Fraction(P*(b-1), b*C)))


def check_sparse():
    for b in range(2, 9):
        old = {}
        k, Q = 1, b
        while Q <= 4096:
            D = word_D(b, k)
            m = Q-k
            assert m >= 1
            assert D == formal_R(b, m, k)
            assert {walk(b, m, k, x) for x in range(m)} <= D

            for ell, E in old.items():
                assert {y % (b**ell) for y in D} == E
            old[k] = D

            r, h = 1, 1
            while r <= k:
                cap = density_cap(b, h)
                assert len(D) <= Q*cap <= Fraction(Q, b**h)
                if r == k:
                    for multiple in range(1, 4):
                        M = multiple*Q
                        Y = {walk(b, M-k, k, x) for x in range(M-k)}
                        assert all(y % Q in D for y in Y)
                        assert len(Y) <= M*cap
                    W = k+Q-1
                    for n in range(1, 2*Q+1):
                        M = Q*((n+k+Q-1)//Q)
                        assert n <= M-k and M <= n+W
                r, h = r + b**r, h+1
            k, Q = k+1, Q*b

    assert word_D(2, 3) == {0, 2}
    assert len(word_D(2, 11)) <= 224


if __name__ == "__main__":
    check_blocks()
    check_sparse()
    print("All finite exhaustive checks passed.")
```

The proofs, not the finite checks, establish the bounds. They strengthen the coalescence and sparse-start results but do not prove universal termination, certify the Lean target, or establish publication priority.