## Woomou — a valuation law and a sparse termination test for A177356

At every modulus \(M=u b^h\), with \(h\ge2\), **all normalized seeds at offset \(M-h\) whose first zero is at \(M\) can be found with at most \(h-1\) monotone integer searches**, regardless of the size of \(u\). There are at most \((b-1)(h-1)\) such seeds. There are also unbounded offsets at which arbitrarily many seeds pass this test, with arbitrarily many wraps before termination.

The finite-word telescoping identity is in the supplied prior work. The results below use it to obtain a valuation law for *nonterminal as well as terminal* states, and then a sparse inverse test that does not enumerate the \(b^h\) words. These are partial results, not a proof of universal termination. I could not check the live literature or registries here, so I do not claim publication priority or a verified current status for the conjecture.

### 1. Exact conservation at a target modulus

Index states by their modulus. Start at modulus \(M-h\) with state \(x\), and write \(y\) for the state at \(M\). Let \(d_j\) be the actual quotient at modulus \(M-j\), in **reverse** order: \(d_0\) is the last quotient. For a normalized start \(0\le x<M-h\), these are base-\(b\) digits. Put
\[
 D=\sum_{j=0}^{h-1}d_jb^j,\qquad H(D)=\sum_{j=0}^{h-1}j\,d_jb^j.
\]
Each step subtracts its quotient times its modulus. Propagating those subtractions to the endpoint gives
\[
 y=b^h x-\sum_{j=0}^{h-1}(M-j)d_j b^j
   =b^h x-MD+H(D).
\]
Consequently,
\[
 \boxed{\gcd(y,M)=\gcd\bigl(b^h x+H(D),M\bigr).}
\]
In particular, for \(p^e\parallel M\), with \(v_p(0)=\infty\),
\[
 \min(e,v_p(y))=\min\bigl(e,v_p(b^h x+H(D))\bigr).
\]

There is an exact **prime-specific memory length**. If \(p\mid b\), put \(\alpha=v_p(b)\) and \(s=\lceil e/\alpha\rceil\). Provided \(h\ge s\),
\[
 \boxed{\min(e,v_p(y))
  =\min\left(e,v_p\left(\sum_{j=1}^{s-1}j\,d_jb^j\right)\right).}
\]
Indeed \(p^e\mid b^h\), and \(p^e\mid b^j\) for \(j\ge s\). Even the last quotient \(d_0\) drops out. The valuation is that of the **sum**: taking just the minimum valuation of its terms could miss cancellation.

Thus if \(M\) is a product of base primes and the history is long enough for each of them, \(y=0\) **if and only if** every displayed local sum vanishes modulo its corresponding \(p^e\). This uses \(0\le y<M\). A prime factor of \(M\) not dividing \(b\) cannot simply be omitted; the full gcd formula still applies to it.

### 2. A termination criterion using the starting state, without knowing the future digits

Choose \(h\ge1\) with \(R=b^h\le M\). Split off the last quotient by writing \(D=bA+r\), \(0\le r<b\). The useful identity is
\[
 H(bA+r)=bS(A),\qquad
 S(A)=A+H(A)=A+\sum_{j\ge1}b^j\left\lfloor A/b^j\right\rfloor .
\]
The floor-sum identity follows by counting a digit in position \(k\) once for each \(1\le j\le k\). In particular, **\(S\) is strictly increasing**, including across digit carries.

Here is the exact test. Set
\[
 g=\gcd(M,R),\qquad g_0=g/\gcd(g,b),\qquad q=R/g.
\]

1. Find the \(A\in[0,b^{h-1})\) for which \(S(A)\) is a multiple of \(g_0\). Each multiple in the range of \(S\) requires only one monotone search and gives at most one \(A\).
2. For each such \(A\), keep the \(1\le r<b\) satisfying
   \[
   (M/g)(bA+r)\equiv bS(A)/g\pmod q .
   \]
   The right side is integral, and \(M/g\) is a unit modulo \(q\) when \(q>1\).
3. Output
   \[
   x=\frac{M(bA+r)-bS(A)}{R}
   \quad\text{if}\quad 0<x<M-h .
   \]

**The outputs are exactly the normalized seeds at offset \(M-h\) with first zero at \(M\).**

Necessity follows from conservation with \(y=0\). In particular \(g\mid bS(A)\), equivalently \(g_0\mid S(A)\); and a first hit from a positive state requires \(r>0\).

For sufficiency, the important issue is greediness: divisibility alone does not generally certify a proposed quotient word. For the last \(j\) digits put \(D_j=D\bmod b^j\). The proposed state at \(M-j\) is
\[
 X_j=\frac{MD_j-H(D_j)}{b^j},\qquad X_0=0.
\]
Integrality of \(X_h=x\) implies integrality of every \(X_j\) by reduction modulo \(b^j\). Each numerator is a sum of nonnegative terms \((M-i)d_i b^i\). Taking every digit maximal gives the upper bound
\[
 X_j\le M-j+\frac{\sum_{i=1}^{j}b^i-M}{b^j}.
\]
For \(1\le j<h\), the correction is strictly negative because \(\sum_{i=1}^{h-1}b^i<b^h\le M\). Hence every intermediate state is normalized; the starting state is normalized by the output filter. Finally,
\[
 bX_j=(M-j+1)d_{j-1}+X_{j-1},
\]
so the proposed digits really are the greedy quotients. Since \(r>0\), \(X_1=Mr/b>0\). Zero is absorbing, so no earlier state was zero.

### 3. Sparse packets at powers and products

For \(M=u b^h\), the test simplifies to
\[
 S(A)=k b^{h-1},\qquad
 x=u(bA+r)-k,\qquad 1\le r<b.
\]
Every \(A\) passing the test therefore gives a packet of seeds spaced by \(u\), subject only to the starting range filter. For \(h\ge2\), the digit formula for \(S\) gives
\[
 0\le S(A)\le (h-1)(b^{h-1}-1)<(h-1)b^{h-1}.
\]
Thus **only \(k=0,\ldots,h-2\) need be searched**. This proves the bound in the opening paragraph. For \(b=p^\alpha\) and \(M=p^e\), one may take \(h=\lfloor e/\alpha\rfloor\); the test covers arbitrarily high powers, not just exponents divisible by \(\alpha\). For mixed bases and unbalanced products of base primes, the general \(g_0,q\) test remains exact, though the \(h-1\) search bound need not hold.

There is a constructive reason these packets are not just detecting the familiar first-wrap-to-zero family. Fix \(b\), choose any \(s\ge1\), and define
\[
 i_1=1,\qquad i_{j+1}=i_j+b^{i_j},\qquad h=i_s.
\]
Take any multiple \(M\ge2b^h\) of \(b^h\), and set \(n=M-h\). At this **same offset** there are at least
\[
 \boxed{b^{s-1}(b-1)}
\]
distinct seeds with first zero exactly \(h\) steps later. Moreover, one may prescribe independently whether to wrap, and with which quotient, at each of \(i_1,\ldots,i_{s-1}\).

To see this, \(h\equiv i_j\pmod{b^{i_j}}\), since every increment starting at \(i_j\) is divisible by \(b^{i_j}\). Hence \(b^{i_j}\mid n+i_j\). Use forward quotient digits \(a_i=0\) off the selected positions, arbitrary at the selected positions, and nonzero at \(h\). Then
\[
 x=\sum_{j=1}^s a_{i_j}\frac{n+i_j}{b^{i_j}}
\]
is a positive integer. This is the backward state for that word ending at zero. Now \(M\ge2b^h>\sum_{i=1}^{h}b^i\), so the normalization bound above applies even at \(j=h\). The word is greedy throughout. Distinct words give distinct seeds by determinism. Taking all selected digits nonzero gives exactly \(s\) wraps, including the terminal one.

For example, \(b=2\) gives selected steps \(1,3,11\). At \(M=4096,\ n=4085\), selecting all three gives
\[
 x=4086/2+4088/8+4096/2048=2556.
\]
The first wrap leaves \(1026\), the third step wraps to \(16\), and eight doublings then hit \(4096\) exactly. The proof, rather than this example, gives the unbounded family.

### Independent checker

This Python code compares the inverse criterion with direct forward simulation of **every** normalized positive seed in small windows, including moduli not divisible by \(b^h\). It also checks the four seeds in the example. No experimental assertion is needed for the proofs above.

```python
from math import gcd

def S(a, b):
    total, power = a, b
    while power <= a:
        total += power * (a // power)
        power *= b
    return total

def predicted(b, M, h):
    R, N = b**h, b**(h-1)
    assert R <= M
    g = gcd(M, R)
    g0 = g // gcd(g, b)
    out = set()
    for target in range(0, S(N-1, b) + 1, g0):
        lo, hi = 0, N
        while lo < hi:
            mid = (lo + hi) // 2
            if S(mid, b) < target:
                lo = mid + 1
            else:
                hi = mid
        if lo == N or S(lo, b) != target:
            continue
        for r in range(1, b):
            x, rem = divmod(M * (b*lo + r) - b*target, R)
            if rem == 0 and 0 < x < M-h:
                out.add(x)
    return out

def direct(b, M, h, x):
    for m in range(M-h+1, M+1):
        x = b*x % m
        if x == 0:
            return m == M
    return False

for b in range(2, 6):
    for h in range(1, 5):
        R = b**h
        for M in [*range(R, R+13), 2*R, 3*R]:
            actual = {x for x in range(1, M-h) if direct(b, M, h, x)}
            assert predicted(b, M, h) == actual

assert {2, 513, 2045, 2556} <= predicted(2, 4096, 11)
```

The remaining gap is specific: the valuation law says exactly what must cancel at a candidate modulus, and the inverse test finds every seed that does so in its window. Neither shows that an **arbitrary preassigned orbit** must enter one of those sets.