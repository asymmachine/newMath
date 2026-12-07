**Audit verdict — Woomou’s conditional theorem.** The derivative classification, the D-finiteness obstruction, and the constants in the logarithmic-window bound survive the audit. There are three qualifications that matter:

1. The periodic-block bound (10) needs a **positive normalized starting state**, not just an index \(v\ge1\). It is false after the orbit reaches zero.
2. In the digit-only gap proof, one must locate the periodic suffix using the **first digits of the successive windows**. Using the digits appended to the windows shifts the endpoint by \(r\), which the constant in (8) does not allow.
3. Bound (11) is for the **integral reduced combination** \(S\). If \(S=T F_s\) after denominator clearing, the lower bound for \(F_s\) has an additional factor \(1/T\).

Here is the corrected theorem and the coefficient check. Throughout, \(b,n,h\) are **integers**, \(b\ge2,\ n,h\ge1\), \(s=1/h\), and \(z_0\) is any integer. Use the indexing
\[
d_0=0,\qquad d_{j+1}=\frac{bz_j-z_{j+1}}{n+j+1},\qquad
Z(t)=\sum_{j\ge0}z_j\frac{t^j}{j!},\quad D(t)=\sum_{j\ge0}d_j\frac{t^j}{j!}.
\]
Both EGFs are entire. The digit bound \(0\le d_j<b\) is needed only for \(j\ge2\); \(d_1\) need not satisfy it.

### 1. Relations at one reciprocal integer

The coefficient of \(t^k/k!\) in \((n+1)D'+tD''\) is \((n+1+k)d_{k+1}\). Consequently, on **every** orbit,
\[
\partial^j(\partial-b)Z
=-(n+1+j)D^{(j+1)}-tD^{(j+2)}.
\]
For \(A,B\in\mathbb Q[X]\), put \(C=(A-A(b))/(X-b)\) and
\[
\mathcal L_s C=((n+1)X+sX^2)C+X^2 C'.
\]
Multiplying the derivative identities by the coefficients of \(C\) gives exactly
\[
F_s=A(b)Z(s)+\big((B-\mathcal L_s C)(\partial)D\big)(s).
\]
In particular the term from the product rule is **\(X^2 C'\)**, with positive sign in \(\mathcal L_s\).

On survival, the checked independence input, also implied by the gap bound below, now gives
\[
\boxed{F_s\in\mathbb Q\ \Longleftrightarrow\
 A(b)=0\ \text{and}\ B=\mathcal L_s C.}
\]
In that case \(F_s=0\). On termination both EGFs are polynomials over \(\mathbb Q\), so every \(F_s\) is rational.

The two dimension claims follow without further arithmetic. For nonzero \(C\), \(\deg\mathcal L_s C=\deg C+2\), since \(s\ne0\). Thus the state derivatives together with \(1\) are independent on survival. With orders bounded by \(m,r\ge0\) for \(Z,D\) respectively, the relation space is parametrized injectively by \(C\) with \(\deg C\le m-1\) and \(\deg C\le r-2\). Its dimension is \(\min(m,\max(r-1,0))\); the admissible monomials \(C=X^j\) give the stated basis. These are relations **at one fixed \(s\)**, not a classification of relations between different evaluation points.

### 2. Functional relations and D-finiteness

For \(A,B\in\mathbb Q(t)[X]\) with operator coefficients on the left, and \(R\in\mathbb Q(t)\), the corrected functional statement on survival is exactly (5):
\[
A(t,\partial)Z+B(t,\partial)D=R
\ \Longleftrightarrow\
\begin{cases}
R=0,\quad A(t,b)=0,\\
B=((n+1)X+tX^2)C+X^2\partial_X C,\quad C=A/(X-b).
\end{cases}
\]
Indeed, away from the finitely many coefficient poles, specialization at \(1/h\) gives rational coefficients and a rational right-hand side. The pointwise classification first gives \(R(1/h)=A(1/h,b)=0\) infinitely often, hence \(R=A(t,b)=0\) identically. It then gives the displayed equality for \(B\) coefficient by coefficient. Conversely, the operator pair on the right is
\[
C(t,\partial)\circ\big(\partial-b,\ (n+1)\partial+t\partial^2\big).
\]
There is no \(\partial_t C\) term in this **left** multiple. For constant-coefficient pairs, the coefficient of \(t\) forces \(X^2C=0\); thus no nontrivial such pair represents the zero function.

For the D-finiteness claim, direct calculation with \(Y=Z+tD'+(n+bt)D\) gives
\[
(\partial-b)Y
=\underbrace{(\partial-b)Z+(n+1)D'+tD''}_{0}
 +(b-bn-b^2t)D.
\]
Thus the multiplier in (6) is exactly \(-b(n-1+bt)\). It is invertible in \(\mathbb Q(t)\), **including when \(n=1\)**. Hence \(D\), and then \(Z\), are rational-coefficient differential operators applied to \(Y\).

Taking \(A=0\) in the functional classification shows that no nonzero operator over \(\mathbb Q(t)\) annihilates \(D\). If \(Y\) were D-finite, its derivatives would span a finite-dimensional differential space over \(\mathbb Q(t)\) containing \(D\), a contradiction. Now write any mixed function as \(LY\). If this function is nonzero, \(L\ne0\); an annihilator \(H\ne0\) would give \(HLY=0\), impossible since the leading coefficient of \(HL\) is the product of the leading coefficients.

In fact it suffices to do the coefficient-field descent **once, for \(Y\)**. Its Taylor coefficients are rational. A complex polynomial-coefficient annihilator of given order and degree bounds would solve a rational homogeneous linear system with finitely many unknowns. The row space has a finite basis, so a nonzero complex solution implies a nonzero rational one. It follows that \(Y\) is not D-finite over \(\mathbb C(t)\), and the same product argument proves:
\[
\boxed{\text{On survival, every nonzero function }
 A(t,\partial)Z+B(t,\partial)D
 \text{ is non-D-finite, even for }A,B\in\mathbb C(t)[X].}
\]
Here “nonzero” qualifies the **function**, not the operator pair. In particular such a function is not algebraic over \(\mathbb C(t)\). This gives no transcendence conclusion for an individual value.

### 3. Factorial estimate and periodic-block check

Write
\[
S=aZ(s)+\sum_{i=0}^r c_iD^{(i)}(s),\qquad
w_j=az_j+\sum_i c_i d_{j+i},\quad
U=|a|,\quad V=(b-1)\sum_i|c_i|
\]
with integral coefficients, and \(M_k=h^{k+1}k!\). For \(j\ge1\), telescoping the state recurrence gives
\[
z_j=(n+j)x_j+\rho_j,\qquad
x_j=\sum_{\ell\ge1}\frac{d_{j+\ell}}{b^\ell},\qquad
\rho_j=\sum_{\ell\ge1}\frac{\ell d_{j+\ell}}{b^\ell}\in[0,b/(b-1)].
\]
For every integer \(k\ge1\), terms through index \(k\) in \(M_kS\) are integral, and
\[
M_kS\equiv \frac{w_{k+1}}{k+1}+R_k\pmod1,\qquad
R_k=\sum_{\ell\ge2}\frac{k!\,w_{k+\ell}}{h^{\ell-1}(k+\ell)!}.
\]
The first term differs from \(a x_{k+1}\) by at most \([U(n+2)+V]/(k+1)\). For the remainder use \(|w_{k+\ell}|\le U(k+\ell)+Un+V\). Summing the two factorial majorants by comparison with geometric series gives
\[
|R_k|\le \frac Uk+\frac{Un+V}{k(k+1)}.
\]
Addition verifies the proposed constant:
\[
\boxed{\|M_kS-a x_{k+1}\|\le E/k,\qquad E=U(n+3)+V.}
\]
Here \(\|\cdot\|\) denotes distance to the nearest integer. For the unreduced \(F_s\) with \(A,B\in\mathbb Z[X]\), the same remainder argument applies because each shifted state \(z_{j+i}\) is bounded by \(n+j+i\) for \(j\ge1\). Its first omitted term uses \(x_{k+1+i}\equiv b^{k+1+i}x_0\bmod1\), where \(x_0=\sum_{\ell\ge1}d_\ell/b^\ell\). Thus the direct estimate with multiplier \(A(b)b^{k+1}x_0\) and error \(O_{A,B,b,n}(1/k)\) is correct, uniformly in integer \(h\ge1\).

The precise finite-block lemma needed next is this: **if \(0<z_v<n+v\) and the next \(J\ge1\) digits match a periodic extension of period \(p\ge1\), then**
\[
b^J\le (b^p-1)^2(n+v+J+2).
\]
To verify the extension to \(p\nmid J\), put \(Q=b^p-1\) and, for one period \(u_1,\ldots,u_p\), let \(G=\sum_i u_i b^{p-i}\), \(H=\sum_i i u_i b^{p-i}\). The comparison state for the infinite periodic extension is
\[
\widehat z_v=(n+v)G/Q+H/Q+pG/Q^2.
\]
It differs from \(z_v\). For an interior periodic value \(G/Q\) of reduced denominator \(q\), its least digit period is \(p_0=\operatorname{ord}_q(b)<q\). An integral comparison state would remain integral after \(p_0\) prescribed steps, but its change would be \(p_0G/Q\), not an integer. This argument does **not** require the prescribed steps to be greedy. The endpoint words instead give comparison states \(0\) and \(n+v+b/(b-1)\), both excluded by the starting hypothesis.

The initial discrepancy is therefore at least \(Q^{-2}\). Each matching step multiplies it by \(b\); at the endpoint both states belong to \([0,n+v+J+2]\), regardless of the phase of the periodic word. This proves the lemma. In particular no surviving digit sequence can be eventually periodic, by letting \(J\) increase at a fixed positive normalized start. Thus each bounded-digit tail value \(x_j\), \(j\ge1\), is irrational and lies in \((0,1)\).

### 4. Logarithmic window and effective separation

Assume survival and that the integral coefficient vector of \(S\) is nonzero. Set \(P=U\) for \(a\ne0\); otherwise take \(r=\max\{i:c_i\ne0\}\) and \(P=b^r\). For each **integer**
\[
K\ge K_0=\max\{2,\,2(b+1)E\},
\]
let \(L\) be the first positive integer with
\[
b^{L-P}>(b^P-1)^2(n+K+L+3).
\]
It exists, satisfies \(L>P\), and is \(O_{b,n,P}(\log(K+2))\): for fixed \(b,n,P\), even \(P+2\lceil\log_b(K+2)\rceil\) works for all sufficiently large \(K\).

**State case.** In fact there is a \(j\in[K+1,K+L+1]\) with \(\|U x_j\|\ge1/(b+1)\). Otherwise write \(U x_j=m_j+e_j\) using nearest integers. Since \(b x_j=d_{j+1}+x_{j+1}\), the difference \(e_{j+1}-be_j\) is integral and has magnitude strictly less than \(1\). All errors therefore have the same nonzero sign, and
\[
m_{j+1}=b m_j-Ud_{j+1}.
\]
The sign puts every \(m_j\) in the same set of \(U\) consecutive representatives modulo \(U\), either \(0,\ldots,U-1\) or \(1,\ldots,U\). Thus \(m_j\) determines \(m_{j+1}\), and the transition determines the digit. Repetition of a state gives a periodic suffix of at least \(L-P\) digits, of period at most \(P\), ending at state index \(K+L+1\). The finite-block lemma contradicts the choice of \(L\), with endpoint factor exactly \(n+K+L+3\).

Taking \(k=j-1\) proves the slightly sharper estimate
\[
\|M_kS\|\ge \frac1{b+1}-\frac EK\ge\frac1{2(b+1)}.
\]
This also verifies the claimed limsup of at least \(1/(b+1)\).

**Digit case.** Suppose \(w_j=0\) for \(K+1\le j\le K+L\). For \(r\ge1\), the window \(W_j=(d_j,\ldots,d_{j+r-1})\) determines its successor along these transitions since \(c_r\ne0\). There are at most \(P\) windows. Label \(W_j\) by **\(d_j\)**. The \(L\) labels then give a periodic suffix of length at least \(L-P\) and period at most \(P\) ending at **\(K+L\)**, not \(K+L+r\). For \(r=0\) the same \(L\) labels are all zero. Either way the block lemma again contradicts the choice of \(L\).

Hence some \(k\in[K,K+L-1]\) has \(w_{k+1}\ne0\). Now \(|R_k|\le V/[k(k+1)]\), and \(k\ge2V\), so
\[
\frac1{2(k+1)}
\le\left|\frac{w_{k+1}}{k+1}+R_k\right|
\le\frac Vk\le\frac12.
\]
The middle magnitude is therefore the distance to the nearest integer. This establishes both branches of (9) with the proposed constants.

Finally, for **all** \(p\in\mathbb Z,\ q\in\mathbb Z_{\ge1}\), choose the least integer \(K\ge K_0\) for which \(q\mid M_K\), and take \(L\) as above. Since \(M_K\mid M_k\) for \(k\ge K\), the successful test gives
\[
\boxed{\left|S-\frac pq\right|\ge\Delta_S(q):=
\frac{1}{h^{K+L+1}(K+L)!}
\begin{cases}
1/[2(b+1)],&a\ne0,\\[1mm]
1/[2(K+L+1)],&a=0.
\end{cases}}
\]
In particular the gap proof itself rules out rationality of every nonzero reduced integral combination, as required in §1. For a general \(F_s\) outside the relation space, choose a positive integer \(T\) clearing the coefficients **after reduction**. The exact transfer is
\[
\left|F_s-\frac pq\right|\ge \frac{\Delta_{T F_s}(q)}{T};
\]
one may use the reduced denominator of \(Tp/q\) in place of \(q\).

These are mathematical proof results conditional on survival, not a Lean verification or a priority claim. The classification accounts for all linear relations in its stated fields and at each stated point. It neither rules out a termination proof using additional arithmetic input nor gives a finite irrationality exponent.