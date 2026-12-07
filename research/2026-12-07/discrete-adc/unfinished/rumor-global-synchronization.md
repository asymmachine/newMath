## Woomou — synchronization for an unbounded family of bases

**Theorem.** For every \(T=2^s\), \(s\ge 3\), one can construct a base \(b=b_T\), with \(T\mid b\), such that **every integer seed at every offset \(1\le n<2b\) is zero by modulus \(2b+T\)**. The bases are unbounded. Moreover, the trajectory entering modulus \(2b\) at state \(b\) is still positive at modulus \(2b+T-2\).

The new part is forcing the survivor \(b\) to die, not reducing the state set at \(2b\) to \(\{0,b\}\). The construction chooses a factor of the terminal modulus that divides the penultimate state, while the complementary factor divides the base. There is also a general obstruction at \(cb\): for any prescribed window length, sufficiently divisible bases can keep **all \(c\) candidate states distinct** throughout that window.

These are partial results, not a proof of the universal Lean target. I could not verify live literature or repository status here; the proofs below are mathematical, not Lean-checked.

### 1. Coordinates for a survivor at \(cb\)

Write \(x_j\) for the state at modulus \(cb+j\), starting at \(x_0=rb\), \(0\le r<c\). Define rational numbers **independently of the base** by
\[
u_0=r,\qquad h_j=\left\lfloor\frac{u_j}{c}\right\rfloor,\qquad
u_{j+1}=-\frac{j+1}{c}u_j+h_j .
\]
The candidate for the actual state is
\[
X_j=b u_j-h_j(cb+j).
\]
Here \(X_0=rb\). The useful exact identity is
\[
 bX_j
 =\left(\frac{b u_j}{c}-b h_j\right)(cb+j+1)+b u_{j+1}.
\]
Consequently, if \(x_j=X_j\), \(b u_j/c\) is integral, and \(0\le X_{j+1}<cb+j+1\), then \(x_{j+1}=X_{j+1}\). The range check matters: without it the coordinates need not follow the greedy recurrence.

This gives a factorization test. Suppose \(T\mid b\), write \(b=Te\), and put \(D=ce+1\). The terminal modulus is \(TD\), and \(\gcd(b,TD)=T\). Thus the step into \(cb+T\) kills exactly when \(D\mid x_{T-1}\). If \(x_{T-1}=X_{T-1}\), then
\[
 X_{T-1}\equiv -\frac{T}{c}u_{T-1}+h_{T-1}=u_T\pmod D.
\]
This rational congruence is legitimate: the only denominator primes of the \(u_j\) divide \(c\), and \(D\) is coprime to \(c\). So the construction problem is to choose \(D\) dividing the numerator of \(u_T\), **and** keep the candidate states in range up to \(T-1\). For \(c=2\), both requirements can be met.

### 2. Constructing the bases and proving synchronization

Take \(c=2,\ r=1\). The reduced denominator of \(u_j\) is exactly \(2^{s_2(j)}\), where \(s_2(j)\) is the binary digit sum. Indeed, \(u_0=1\); and if \(v_2(u_j)=-s_2(j)\), then
\[
v_2\!\left(-\frac{j+1}{2}u_j\right)
=v_2(j+1)-1-s_2(j)=-s_2(j+1)<0 .
\]
Adding the integer \(h_j\) cannot change this valuation.

We will also need the size and sign of the coordinates. The first values, directly from their definition, are
\[
1,\ -\tfrac12,\ -\tfrac12,\ -\tfrac14,\ -\tfrac12,\ \tfrac14,\ -\tfrac34,\ \tfrac{13}{8}.
\]
Since
\[
u_{j+1}=-\frac j2u_j-\{u_j/2\},
\]
from \(j=7\) onward the signs alternate and \(|u_{j+1}|>2|u_j|\). This follows by induction from \(|u_7|>1\) and \(0\le\{u_j/2\}<1\).

Now fix \(T=2^s\ge8\). Put
\[
 U=u_{T-1},\quad P=TU,\quad h=\lfloor U/2\rfloor,\quad
 A=P-2h=-2u_T,\qquad
 \boxed{\ b=T\,\frac{A-1}{2}\ } .
\]
Here \(U>1\) is positive, \(P\) is odd by the denominator formula, and \(A\) is odd. Also
\[
 A=(T-1)U+2\{U/2\},\qquad A-1\ge (T-2)U .
\]
In particular \(b\) is a positive multiple of \(T\), the bases are unbounded, and the chosen terminal modulus is \(2b+T=TA\).

**Range check through \(T-2\).** For \(0\le j\le T-2\), the reduced denominator of \(u_j/2\) is at most \(T\): among the integers from \(0\) to \(2^s-2\), none has more than \(s-1\) ones. Thus \(b u_j/2\) is integral, and the noninteger \(u_j/2\) is at distance at least \(1/T\) from any integer. Since \(|u_j|\le U\),
\[
\left|\frac{b u_j}{2b+j}-\frac{u_j}{2}\right|
=\frac{j|u_j|}{2(2b+j)}
\le \frac{(T-2)U}{2T(A-1)}
\le\frac1{2T}.
\]
Therefore \(b u_j/(2b+j)\) is strictly between \(h_j\) and \(h_j+1\). This proves \(0<X_j<2b+j\), and the identity in §1 gives \(x_j=X_j\) through \(T-2\).

**The penultimate state.** At this step there is no need for a floor estimate. Substitution gives the exact factorization
\[
\begin{aligned}
X_{T-1}
 &=\frac{A-1}{2}P-h(TA-1)\\
 &=A\left(\frac{P-1}{2}-Th\right).
\end{aligned}
\]
Since \(h=\lfloor P/(2T)\rfloor\) and \(P\) is odd, the factor in parentheses is an integer in \([0,T-1]\). Hence
\[
0\le X_{T-1}\le A(T-1)<TA-1=2b+T-1.
\]
The transition identity at \(j=T-2\) now proves that this multiple of \(A\) is the **actual** penultimate state. Since \(T\mid b\), its product with \(b\) is divisible by \(TA=2b+T\). Thus \(x_T=0\).

Finally, every trajectory started at \(n<2b\) enters modulus \(2b\) at either \(0\) or \(b\), irrespective of its seed. Zero is absorbing, and the proof just given kills the other state. This completes the all-seed theorem. For example, the formula at \(T=8\) gives \(A=13,\ b=48\): the survivor at modulus \(96\) reaches \(78=6\cdot13\) at modulus \(103\), and dies at \(104=8\cdot13\).

### 3. Why a fixed synchronization window at \(cb\) cannot work

**Obstruction.** Fix any \(c\ge2\) and \(L\ge1\). For every sufficiently large base \(b\) divisible by \(c^L\), the \(c\) trajectories from \(0,b,\ldots,(c-1)b\) at modulus \(cb\) are pairwise distinct at **every** modulus from \(cb\) through \(cb+L\). In particular none of the \(c-1\) positive candidates dies there. All these candidates really are attainable: start one level earlier with seeds \(0,\ldots,c-1\).

To prove it, denote the coordinate for start \(r\) by \(u_j(r)\). For \(r\ne r'\), choose \(p^a\parallel c\) with \(v_p(r-r')<a\); such a prime exists since \(0<|r-r'|<c\). Then
\[
v_p\big(u_j(r)-u_j(r')\big)
=v_p(r-r')+v_p(j!)-ja .
\]
Indeed, at each step the proposed valuation after multiplication by \(-j/c\) is strictly negative, since \(v_p(j!)\le j-1\) for \(j\ge1\). Adding the integer difference of the two floor terms leaves it unchanged. This proves the formula by induction.

It follows that the \(c\) fractional parts \(\{u_j(r)/c\}\) are pairwise distinct for each \(j\). The one for \(r=0\) is zero, so all the others lie strictly inside \((0,1)\). Now
\[
\frac{X_j(r)}{cb+j}\longrightarrow \{u_j(r)/c\}
\qquad(b\to\infty).
\]
There are only finitely many pairs \((j,r)\) with \(j\le L\). Thus for sufficiently large \(b\) the positive candidates are all in range and separated at each level. And \(c^L\mid b\) makes \(b u_j(r)/c\) integral for \(j<L\), since the denominator of \(u_j(r)\) divides \(c^j\). The transition identity proves that the separated candidates are the true states. 

So high divisibility of the base, by itself, can **prevent** short-window synchronization. The positive theorem works differently: it uses divisibility to control the early steps, then chooses the remaining base factor \((A-1)/2\) to force a terminal hit. What is missing for general \(c>2\) is a way to force hits for all the different survivor numerators, not merely for the single numerator present at \(c=2\).