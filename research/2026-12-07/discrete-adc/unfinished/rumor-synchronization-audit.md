**Audit verdict: both Woomou statements hold.** The synchronization proof needs transition integrality through \(j=T-2\), but **not** at \(j=T-1\). This distinction is real: at \(T=8\) the terminal coordinate is out of range, while at \(T=16\) it is in range but gives the wrong state. The terminal divisibility argument works in both cases. The fixed-window obstruction also holds, with the explicit sufficient threshold
\[
c^L\mid b,\qquad b>2L\,L!\,c^L.
\]

### 1. Exact transition test

Write \(m_j=cb+j\), start with \(x_0=rb\), and define \(u_0=r\), \(h_j=\lfloor u_j/c\rfloor\),
\[
u_{j+1}=-\frac{j+1}{c}u_j+h_j,\qquad X_j=bu_j-h_jm_j.
\]
The identity that settles the indexing is
\[
bX_j-X_{j+1}
=\left(\frac{bu_j}{c}-bh_j+h_{j+1}\right)m_{j+1}.
\]
Thus, **given \(x_j=X_j\)**,
\[
x_{j+1}=X_{j+1}
\quad\Longleftrightarrow\quad
\frac{bu_j}{c}\in\mathbb Z
\quad\text{and}\quad
0\le X_{j+1}<m_{j+1}.
\tag{1}
\]
In the forward direction the displayed coefficient must be an integer. In the reverse direction the identity makes \(X_{j+1}\) an integer congruent to \(bx_j\), and the range picks the least residue. The integrality test is at the **source** index and the range test at the **destination** index.

The proposed factor test is correct. If \(b=Te\) and \(D=ce+1\), then \(m_T=TD\) and \(\gcd(b,m_T)=T\). The terminal step kills exactly when \(D\mid x_{T-1}\). The denominator of \(u_j\) divides \(c^j\) by induction, so it is invertible modulo \(D\). Since \(cb\equiv-T\) and \(m_{T-1}\equiv-1\pmod D\),
\[
X_{T-1}\equiv-\frac{T}{c}u_{T-1}+h_{T-1}=u_T\pmod D.
\]
This tests the actual orbit **if \(x_{T-1}=X_{T-1}\)**.

There is a concrete counterexample to dropping that qualification from the general test. Take \(c=2,r=1,T=10,b=2280\). Here \(D=457\), \(u_{10}=-457/4\), and all \(X_0,\ldots,X_9\) are integers in range. Nevertheless \(bu_7/2=2280\cdot13/16\notin\mathbb Z\). The actual orbit and the coordinates agree at \(x_7=X_7=3705\), then
\[
(X_8,X_9)=(3452,2742),\qquad (x_8,x_9,x_{10})=(1168,3882,3440).
\]
So even integral, in-range candidates and a terminal numerator divisor do not replace the source-integrality checks. This is not a counterexample to the power-of-two theorem.

### 2. Woomou’s unbounded-base synchronization theorem

Take \(c=2,r=1\). Write \(s_2(j)\) for binary digit sum. The reduced denominator of \(u_j\) is \(2^{s_2(j)}\): this holds at \(j=0\), and before adding \(h_j\) the next valuation is
\[
v_2(j+1)-1-s_2(j)=-s_2(j+1)<0.
\]
Adding an integer preserves this valuation, and no odd denominator prime occurs.

The coordinates through \(j=7\) are
\[
1,\ -1/2,\ -1/2,\ -1/4,\ -1/2,\ 1/4,\ -3/4,\ 13/8.
\]
Since \(u_{j+1}=-ju_j/2-\{u_j/2\}\), if \(j\ge7\) and \(|u_j|>1\), the sign reverses and \(|u_{j+1}|>2|u_j|\). Indeed, even subtracting \(1\) from \(j|u_j|/2\) leaves more than \(2|u_j|\).

Now let \(T=2^s\ge8\). The following is an explicit base algorithm:
\[
U=u_{T-1},\qquad P=TU,\qquad h=\lfloor U/2\rfloor,\qquad
A=P-2h,\qquad b=T\frac{A-1}{2}.
\tag{2}
\]
Here \(U>1\) is positive, \(|u_j|\le U\) for \(j<T\), and \(P\) is an odd integer because \(s_2(T-1)=s\). Thus \(A=-2u_T\) is odd. Also
\[
A=(T-1)U+2\{U/2\},\qquad A-1\ge(T-2)U.
\]
In particular \(T\mid b\), the bases are unbounded, and \(2b+T=TA\).

**Through modulus \(2b+T-2\).** For \(0\le j\le T-2\), the reduced denominator of \(u_j/2\) is \(2^{1+s_2(j)}\), which divides \(T\) and is at least \(2\). Hence \(bu_j/2\) is integral, and \(u_j/2\) is at least \(1/T\) from either adjacent integer. The perturbation relevant to the floor is smaller:
\[
\left|\frac{bu_j}{2b+j}-\frac{u_j}{2}\right|
=\frac{j|u_j|}{2(2b+j)}
\le\frac{(T-2)U}{2T(A-1)}
\le\frac1{2T}.
\]
Consequently \(0<X_j<2b+j\) throughout this range. Starting at \(X_0=x_0=b\), (1) proves \(x_j=X_j>0\) through \(j=T-2\).

**At modulus \(2b+T-1\).** Put \(R=P-2Th=P\bmod 2T\). Since \(P\) is odd, \(R\in\{1,3,\ldots,2T-1\}\). Direct substitution into the coordinate gives
\[
X_{T-1}=\frac{A-1}{2}P-h(TA-1)
       =A\frac{R-1}{2}.
\tag{3}
\]
This proves both divisibility and range:
\[
0\le X_{T-1}\le A(T-1)<TA-1=m_{T-1}.
\]
Apply (1) with **\(j=T-2\)**. Its integrality condition was proved above, so (3) is the actual \(x_{T-1}\). Now \(A\mid x_{T-1}\) and \(T\mid b\), giving \(TA\mid bx_{T-1}\), hence \(x_T=0\). In fact, the first zero from \(b\) is at \(j=T-1\) if \(R=1\), and at \(j=T\) otherwise.

Finally, since \(n<2b\), every seed undergoes a modular reduction on entering modulus \(2b\). The only residues of a multiple of \(b\) there are \(0\) and \(b\), including for negative initial seeds. Zero is absorbing, so
\[
\boxed{z[\,2b+T-n\,]=0\quad\text{for every integer seed and every }1\le n<2b.}
\]
The delayed survivor is attainable, for example from \(n=2b-1,z_0=1\).

### 3. Exact orbit checks for \(T=8,16,32\)

Here \(x_j\) is indexed by modulus \(2b+j\), and \(P/T\) is the reduced fraction \(u_{T-1}\).

| Quantity | \(T=8\) | \(T=16\) | \(T=32\) |
|---|---:|---:|---:|
| \(P\) | 13 | 13,703,289 | 1,272,408,777,712,942,333,132,087 |
| \(A\) | 13 | 12,846,835 | 1,232,646,003,409,412,885,221,711 |
| \(b\) | 48 | 102,774,672 | 19,722,336,054,550,606,163,547,360 |
| \(x_{T-2}\) | 66 | 116,477,970 | 28,390,620,852,720,025,808,009,730 |
| \(x_{T-1}\) | 78 | 154,162,020 | 33,281,442,092,054,147,900,986,197 |
| \(x_{T-1}/A\) | 6 | 12 | 27 |
| \(x_T\) | 0 | 0 | 0 |

The full \(T=8\) orbit is \(48,73,74,87,76,12,66,78,0\). The reason not to extend the coordinate induction one more step can itself be checked exactly. Since \(u_T=-A/2\),
\[
X_T=TA\left(\left\lceil A/4\right\rceil-\frac{A-1}{4}\right)
=\begin{cases}
TA,& A\equiv1\pmod4,\\
TA/2,& A\equiv3\pmod4.
\end{cases}
\]
At \(T=8\), \(X_T=104\) is the excluded upper endpoint. At \(T=16,32\), \(X_T=TA/2\) is in range, but \(u_{T-1}/2\) has denominator \(2T\) and \(b/T\) is odd, so (1) does not apply. In **none** of the three checks is \(X_T\) the actual zero.

### 4. Woomou’s fixed-window obstruction, with an explicit bound

Fix \(c\ge2,L\ge1\). For two distinct starts \(r,r'\in\{0,\ldots,c-1\}\), write \(\Delta_j=u_j(r)-u_j(r')\). Choose \(p^a\parallel c\) with \(d=v_p(r-r')<a\); otherwise \(c\mid r-r'\). Then
\[
v_p(\Delta_j)=d+v_p(j!)-ja.
\tag{4}
\]
Indeed, this holds at zero. In the step from \(j-1\) to \(j\), multiplication by \(-j/c\) gives the claimed valuation. For \(j\ge1\) it is bounded above by
\[
(a-1)+(j-1)-ja=-1-(j-1)(a-1)<0,
\]
using \(v_p(j!)\le j-1\). Adding the integer difference of floor terms cannot change it. Thus \(\Delta_j/c\) is nonintegral for every \(j\), including \(j=0\).

It follows that at each level the \(c\) fractions \(f_j(r)=\{u_j(r)/c\}\) are distinct. For \(j\le L\) they lie on the grid \(c^{-(L+1)}\mathbb Z\), since the denominator of \(u_j(r)\) divides \(c^j\). The zero start has fraction zero; all other fractions are at least one grid spacing from both endpoints of \([0,1]\).

To make the separation effective, the recurrence gives
\[
|u_{j+1}(r)|\le (j/c)|u_j(r)|+1,\qquad |u_j(r)|\le c\,j!
\]
by induction. Therefore for \(j\le L\),
\[
\left|\frac{X_j(r)}{cb+j}-f_j(r)\right|
=\frac{j|u_j(r)|}{c(cb+j)}
\le\frac{L\,L!}{cb}.
\]
If \(b>2L\,L!\,c^L\), this error is strictly less than half a grid spacing. The positive candidates are consequently in range and all candidates are pairwise distinct at each level. If also \(c^L\mid b\), then \(bu_j(r)/c\) is integral for **\(j<L\)**. That suffices by (1) to identify the candidates as the actual states through **\(j=L\)**. Each start \(rb\) is attained from seed \(r\) at offset \(cb-1\), proving the obstruction as stated.

### Reproducible checker

The rational computation below uses `Fraction`, including for negative floors. The actual-orbit routine uses only integer multiplication and `%`; it never takes a state from the rational computation.

```python
from fractions import Fraction as F
from math import factorial

def coordinates(c, r, last):
    u = [F(r)]
    for i in range(1, last + 1):
        v = u[-1]
        u.append((v // c) - i*v/c)
    return u

def orbit(b, c, r, last):
    x = [r*b]
    for i in range(1, last + 1):
        x.append((b*x[-1]) % (c*b + i))
    return x

def check_sync(T):
    assert T >= 8 and (T & (T-1)) == 0
    u = coordinates(2, 1, T)
    assert all(v.denominator == 1 << j.bit_count()
               for j, v in enumerate(u))
    p = T*u[T-1]
    assert p.denominator == 1
    P = p.numerator
    A = P - 2*(u[T-1] // 2)
    b = T*((A-1)//2)
    assert A == -2*u[T] and 2*b + T == T*A

    X = [b*v - (v // 2)*(2*b+j) for j, v in enumerate(u)]
    x = orbit(b, 2, 1, T)
    for j in range(T-1):                 # j = 0,...,T-2
        assert (b*u[j]/2).denominator == 1
        assert 0 < X[j] < 2*b+j
    assert (u[T-1]/2).denominator == 2*T
    assert x[:T] == X[:T]                # compare through T-1, not T
    assert x[T-1] == A*((P % (2*T) - 1)//2)
    assert x[T] == 0
    assert X[T] == (T*A if A % 4 == 1 else T*A//2)
    return P, A, b, x[T-2], x[T-1], x[T]

def check_window(c, L):
    b = c**L * (2*L*factorial(L) + 1)
    rows = []
    for r in range(c):
        u = coordinates(c, r, L)
        x = orbit(b, c, r, L)
        assert all(x[j] == b*v - (v // c)*(c*b+j)
                   for j, v in enumerate(u))
        rows.append(x)
    assert all(len(set(level)) == c for level in zip(*rows))

for T in (8, 16, 32):
    print(T, check_sync(T))
    for c in (2, 6):
        check_window(c, T)
```

These are proofs for the constructed base family and for the obstruction’s quantified window, not an inference from the three finite orbits. Neither proves or refutes the universal Lean target; no Lean check or literature-priority claim is made here.