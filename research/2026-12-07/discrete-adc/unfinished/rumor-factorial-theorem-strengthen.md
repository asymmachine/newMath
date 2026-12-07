# Woomou — complete linear derivative relations and an effective irrationality bound for A177356

The proposed factorial-series independence argument is valid. It gives more than independence of the displayed family: **on a nonterminating orbit, every rational linear relation among all state and digit derivatives at \(s=1/h\) is obtained by differentiating the one known EGF identity and then setting \(t=s\).** As functions of \(t\), there are no nonzero constant-coefficient combinations of these derivatives that are even D-finite. There is also an effective lower bound for the distance of each nonrational combination from \(p/q\).

These are conditional results about a hypothetical surviving orbit, not a proof of universal termination. The arguments below are mathematical, not Lean-checked; I have not verified publication priority.

## 1. Exact classification at a reciprocal integer

Write \(\partial=d/dt\), and let \(A,B\in\mathbb Q[X]\). Set
\[
C(X)=\frac{A(X)-A(b)}{X-b},\qquad
\mathcal L_s C=\big((n+1)X+sX^2\big)C+X^2C'.
\]
For \(s=1/h\), \(h\ge1\), define
\[
F_s=(A(\partial)Z+B(\partial)D)(s).
\]

**Theorem.** If the integral orbit never reaches zero, then
\[
\boxed{\quad F_s\in\mathbb Q
\quad\Longleftrightarrow\quad
A(b)=0\ \text{and}\ B=\mathcal L_s C.\quad} \tag{1}
\]
In this case \(F_s=0\). Thus no combination of the derivatives alone can equal a *nonzero* rational number. On a terminating orbit, every \(F_s\) is rational.

The exact coefficient responsible for the classification is
\[
(\partial^{j+1}-b\partial^j)Z
=-(n+1+j)D^{(j+1)}-tD^{(j+2)},\qquad j\ge0. \tag{2}
\]
Indeed, differentiating \(tD''\) \(j\) times contributes both \(tD^{(j+2)}\) and \(jD^{(j+1)}\). Consequently the exact reduction is
\[
F_s=A(b)Z(s)+\big((B-\mathcal L_s C)(\partial)D\big)(s). \tag{3}
\]
In particular, the \(X^2C'\) term must not be dropped.

Here is a check of the arithmetic input to (3), with constants useful below. For
\[
S=aZ(s)+\sum_{i=0}^r c_iD^{(i)}(s),\qquad a,c_i\in\mathbb Z,
\]
put
\[
M_k=h^{k+1}k!,\quad
w_j=az_j+\sum_i c_i d_{j+i},\quad
U=|a|,\quad V=(b-1)\sum_i|c_i|.
\]
With \(x_j=\sum_{\ell\ge1}d_{j+\ell}/b^\ell\), the proposed estimate has the explicit form
\[
\boxed{\quad
\|M_kS-a x_{k+1}\|\le \frac{U(n+3)+V}{k},\qquad k\ge1.
\quad} \tag{4}
\]
In fact, modulo an integer, \(M_k S=w_{k+1}/(k+1)+R_k\). The weighted-tail identity \(z_j=(n+j)x_j+\rho_j\), \(0\le\rho_j\le2\) for \(j\ge1\), bounds the discrepancy of the first term from \(a x_{k+1}\) by \([U(n+2)+V]/(k+1)\). For the remaining terms use \(|w_{k+\ell}|\le U(k+\ell)+Un+V\), giving
\[
|R_k|\le \frac{U}{k}+\frac{Un+V}{k(k+1)}.
\]
Adding proves (4). No digit bound for \(d_1\), and hence no normalization of the seed, was used.

On survival, \(x_0\) is irrational by the periodic-tail obstruction: an eventual purely periodic interior tail of reduced denominator \(q\) and least period \(p\) gives \(z_{j+p}-z_j=p x_j\), whereas \(p=\operatorname{ord}_q(b)<q\). The endpoint tails are excluded by survival and normalization. Since \(x_j\equiv b^j x_0\bmod 1\), (4) and the nearest-integer argument in the proposal give
\[
a\ne0\quad\Longrightarrow\quad
\limsup_{k\to\infty}\|M_k S\|\ge\frac1{b+1}.
\]
For \(a=0\), rationality makes the bounded-digit factorial tails, after scaling by \(h^k k!\), integers tending to zero. Hence \(w_j=0\) eventually. If the \(c_i\) are not all zero, the last digit in the resulting recurrence is determined by a finite window, forcing eventual periodicity. This verifies the independence input; applying it to (3) after clearing denominators proves (1).

Three consequences are worth distinguishing:

* **State derivatives alone.** The numbers \(1,Z(s),Z'(s),Z''(s),\ldots\) are linearly independent over \(\mathbb Q\). Indeed, for \(C\ne0\) the highest term of \(\mathcal L_s C\) comes from \(sX^2C\), so \(\mathcal L_s C\ne0\).
* **Finite lists.** For \(m,r\ge0\), the list consisting of \(1\), \(Z^{(j)}(s)\) for \(0\le j\le m\), and \(D^{(i)}(s)\) for \(0\le i\le r\) has exactly \(\min(m,\max(r-1,0))\) independent relations. A basis is (2) at \(s\) for those \(j\) with \(j+1\le m\) and \(j+2\le r\).
* **Direct factorial estimate for integral state combinations.** If \(A,B\in\mathbb Z[X]\), then even *without* multiplying \(F_s\) to clear denominators in (3),
  \[
  \big\|M_kF_s-A(b)b^{k+1}x_0\big\|=O_{A,B,b,n}(1/k).
  \]
  Indeed, the first omitted term uses \(z_{k+1+i}/(k+1)=x_{k+1+i}+O((n+i+2)/(k+1))\), and \(x_{k+1+i}\equiv b^i x_{k+1}\bmod1\). Thus \(A(b)\), not the leading coefficient or the sum of the coefficients of \(A\), is the exact multiplier.

## 2. Functional relations and a stronger D-finiteness obstruction

Now allow \(A=A(t,X)\), \(B=B(t,X)\) in \(\mathbb Q(t)[X]\), writing differential operators with their coefficients **on the left**. On a nonterminating orbit,
\[
A(t,\partial)Z+B(t,\partial)D=R(t),\qquad R\in\mathbb Q(t),
\]
holds identically **if and only if**
\[
\boxed{
R=0,\qquad A(t,b)=0,\qquad
B=\big((n+1)X+tX^2\big)C+X^2\partial_X C,\quad C=A/(X-b).
} \tag{5}
\]
To see necessity, specialize away from poles at the infinitely many \(s=1/h\) and use (1). The resulting rational-function coefficient equalities must be identities. Sufficiency is (2). Equivalently, every functional linear relation is a left differential-operator multiple of
\[
(\partial-b)Z+\big((n+1)\partial+t\partial^2\big)D=0.
\]
In particular, if \(A,B\) are **constant-coefficient** polynomials, the \(tX^2C\) term in (5) forces \(C=0\), and then \(A=B=0\). This is the difference between functional relations and the many relations at a *fixed* \(s\).

There is a stronger consequence than just non-D-finiteness of \(Z\) and \(D\) separately. Define the single entire function
\[
Y=Z+tD'+(n+bt)D.
\]
Direct differentiation gives
\[
\boxed{\qquad (\partial-b)Y=-b(n-1+bt)D.\qquad} \tag{6}
\]
Thus over \(\mathbb Q(t)\), \(D\) is a differential operator applied to \(Y\), and so is \(Z=Y-tD'-(n+bt)D\).

Recall that a function is D-finite if it satisfies a nonzero homogeneous linear differential equation with polynomial coefficients. By (5), \(D\) is not D-finite on survival, so (6) implies that \(Y\) is not D-finite either. It follows that
\[
\boxed{\text{Every nonzero function }A(t,\partial)Z+B(t,\partial)D
\text{ is non-D-finite.}} \tag{7}
\]
Indeed, write the function as \(L Y\). If it were nonzero and D-finite, some nonzero operator \(H\) would give \(HLY=0\); but \(HL\ne0\), by its leading coefficient. The conclusion holds also for D-finiteness over \(\mathbb C(t)\) when \(A,B\) have rational-function coefficients over \(\mathbb Q\): after clearing denominators, a putative equation for a series with rational coefficients is a homogeneous rational linear system in finitely many operator coefficients, so a nonzero complex solution gives a nonzero rational one.

In particular, no nonzero such function is algebraic over \(\mathbb Q(t)\). This is a **function-level** obstruction. It does not establish differential transcendence, and it says nothing about transcendence of any individual value at \(1/h\).

## 3. Effective separation from every rational

The limsup argument alone does not say how far one must search for a useful factorial multiple. Integrality of the rumor states gives a **logarithmic search window**, which yields a bound for every denominator.

Use the reduced integral form \(S\) of §1, with at least one nonzero coefficient. In the digit-only case let \(r\) be the largest index with \(c_r\ne0\). Define
\[
P=\begin{cases}
|a|,&a\ne0,\\
b^r,&a=0,
\end{cases}
\qquad
K_0=\max\{2,\ 2(b+1)[U(n+3)+V]\}.
\]
Given \(K\ge K_0\), let \(L\) be the first positive integer satisfying
\[
b^{L-P}>(b^P-1)^2(n+K+L+3). \tag{8}
\]
In particular \(L=O_{b,n,P}(\log(K+2))\).

**Gap bound.** On survival, there is a \(k\in[K,K+L]\) such that
\[
\|M_k S\|\ge
\begin{cases}
1/[2(b+1)],&a\ne0,\\[2mm]
1/[2(k+1)],&a=0 .
\end{cases} \tag{9}
\]

The ingredient connecting the arithmetic estimate to (8) is the periodic-block obstruction from the brief. Its useful form here is: if \(J\) successive digits starting just after state \(v\ge1\) agree with a periodic word of period \(p\), then
\[
b^J\le (b^p-1)^2(n+v+J+2). \tag{10}
\]
This version does not require \(p\mid J\). To check it, extend the word periodically and compute its comparison state \(\widehat z_v=(n+v)\widehat x_v+\widehat\rho_v\). Its denominator divides \((b^p-1)^2\) by geometric summation. It cannot equal \(z_v\): for an interior periodic tail use its *least* period and the same denominator contradiction as in §1; for the endpoint words the comparison state is \(0\) or \(n+v+b/(b-1)\). Over the \(J\) matching digits the initial discrepancy multiplies by \(b^J\), and the endpoint discrepancy is at most \(n+v+J+2\). This proves (10).

**Proof of (9), state case.** If all \(L+1\) tests fail, (4) gives
\[
\|U x_j\|<1/(b+1),\qquad K+1\le j\le K+L+1.
\]
Write \(U x_j=m_j+e_j\) with \(m_j\) the nearest integer. Then \(e_{j+1}-b e_j\) is an integer of magnitude \(<1\). Hence
\[
e_{j+1}=b e_j,\qquad m_{j+1}=b m_j-Ud_{j+1}.
\]
All the errors have one nonzero sign. Accordingly the \(m_j\) lie either in \(\{0,\ldots,U-1\}\) or in \(\{1,\ldots,U\}\). In either set, \(m_{j+1}\) is uniquely determined by \(b m_j\bmod U\), and the transition determines the digit. The observed word of \(L\) digits therefore has a periodic suffix of length at least \(L-P\) and period at most \(P=U\). Its last state has index \(K+L+1\), so (10) contradicts (8).

**Proof of (9), digit case.** If all \(w_j=0\) for \(K+1\le j\le K+L\), each \(r\)-digit window determines the next digit. There are at most \(P=b^r\) windows, again giving a periodic suffix of length at least \(L-P\) and period at most \(P\), contrary to (8)–(10). For \(r=0\) the constrained digits are simply zero. Thus some \(w_{k+1}\ne0\) in the test window. Here the sharper bound \(|R_k|\le V/[k(k+1)]\) applies. Since \(k\ge2V\), the signed tail \(w_{k+1}/(k+1)+R_k\) has magnitude between \(1/[2(k+1)]\) and \(1/2\). This proves (9).

Finally, for any \(p/q\), \(q\ge1\), take the least \(K\ge K_0\) with \(q\mid h^{K+1}K!\), and compute \(L\) from (8). Since \(q\mid M_k\) for every \(k\ge K\), (9) gives the explicit bound
\[
\boxed{
\left|S-\frac pq\right|\ge
\frac{1}{h^{K+L+1}(K+L)!}
\begin{cases}
\dfrac1{2(b+1)},&a\ne0,\\[2mm]
\dfrac1{2(K+L+1)},&a=0.
\end{cases}
} \tag{11}
\]
By (3) and denominator clearing, this applies to every mixed state–digit combination not in the relation space (1). It is a weak but effective irrationality bound, **not** a finite irrationality-exponent claim. Its useful feature is that once the denominator is cleared, only \(O(\log K)\) further factorial tests are needed, even for a digit-only combination whose first several tail coefficients cancel.

The limitation for the original conjecture is now precise: differentiating the EGF identity, taking rational-function linear combinations, and specializing at reciprocal integers cannot by themselves produce a termination certificate. All relations obtainable that way have already been accounted for in (1) and (5).