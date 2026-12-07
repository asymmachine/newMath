**Woomou — a factorial-series obstruction for A177356.** If an integral rumor orbit never reaches zero, then for every integer \(h\ge1\), the numbers
\[
1,\quad Z(1/h),\quad D(1/h),\quad D'(1/h),\quad D''(1/h),\ \ldots
\]
are linearly independent over \(\mathbb Q\). Here \(Z\) and \(D\) are the exponential generating functions of the states and quotient digits, respectively. If the orbit terminates, all these numbers are rational.

The key is a quantitative link between the factorial multiples of \(Z(1/h)\) and multiplication by \(b\) modulo one. The proof below is mathematical, not Lean-checked. I have not verified the live publication status.

### Exact generating-function identities

Put \(d_0=0\) and, for \(k\ge1\), write
\[
b z_{k-1}=(n+k)d_k+z_k,\qquad 0\le z_k<n+k.
\]
The digits satisfy \(0\le d_k<b\) for \(k\ge2\); no normalization of \(z_0\) is needed. Define the entire functions
\[
Z(t)=\sum_{k\ge0}z_k\frac{t^k}{k!},\qquad
D(t)=\sum_{k\ge0}d_k\frac{t^k}{k!}.
\]
Coefficient comparison gives the exact identity
\[
\boxed{Z'(t)=bZ(t)-(n+1)D'(t)-tD''(t).}
\]
For the ordinary generating functions \(G(t)=\sum z_kt^k\) and \(Q(t)=\sum d_kt^k\), one likewise has
\[
(1-bt)G(t)=z_0-nQ(t)-tQ'(t).
\]
In particular \(z_0=nQ(1/b)+b^{-1}Q'(1/b)\). **This last evaluation is a convergent identity, not evidence that \(Q\) is a polynomial.**

### Factorial approximation lemma

Let \(\xi=Q(1/b)\). Fix integers \(a,c_0,\ldots,c_r\) and \(h\ge1\), and set
\[
S=aZ(1/h)+\sum_{i=0}^{r}c_iD^{(i)}(1/h).
\]
Writing \(\|u\|\) for distance to the nearest integer, one has
\[
\boxed{\left\|h^{k+1}k!\,S-a b^{k+1}\xi\right\|=O(1/k).} \tag{1}
\]

**Proof.** Define \(x_k=\sum_{j\ge1}d_{k+j}/b^j\), so \(x_0=\xi\) and \(x_{k+1}=b x_k-d_{k+1}\). Unrolling the recurrence, with the remainder tending to zero since \(z_{k+L}=O(k+L)\), gives the weighted-tail identity from the brief:
\[
z_k=(n+k)x_k+\rho_k,\qquad
\rho_k=\sum_{j\ge1}\frac{j\,d_{k+j}}{b^j}.
\]
For \(k\ge1\), \(0\le x_k\le1\) and \(0\le\rho_k\le b/(b-1)\). Hence
\[
\frac{z_{k+1}}{k+1}=x_{k+1}+O(1/k).
\]

Now \(S=\sum_{j\ge0}w_j/(h^j j!)\), where \(w_j=a z_j+\sum_i c_i d_{j+i}\) is an integer of size \(O(j+1)\). Multiplication by \(h^{k+1}k!\) clears every term through index \(k\). The first omitted term is \(w_{k+1}/(k+1)\); the sum of all subsequent terms is \(O(1/k)\), since
\[
\sum_{\ell\ge2}
\frac{k+\ell+1}{h^{\ell-1}(k+1)\cdots(k+\ell)}
\ \le\ 2\sum_{\ell\ge2}(k+1)^{1-\ell}.
\]
Thus, modulo an integer, \(h^{k+1}k!S\) equals \(a x_{k+1}+O(1/k)\). Since \(x_{k+1}\equiv b^{k+1}\xi\pmod1\), this proves (1). \(\square\)

### The arithmetic contradiction

Use the periodic-tail obstruction already identified in the brief: **on a nonterminating integral orbit, \(\xi\) is irrational.** To recall exactly where integrality enters, \(x_k=0\) forces \(z_k=0\), and \(x_k=1\) is impossible for \(k\ge1\) since \(z_k<n+k\). If \(\xi\) were rational on a surviving orbit, then eventually \(x_k\) would have reduced denominator \(q>1\) coprime to \(b\), and period \(p=\operatorname{ord}_q(b)\le q-1\). The future digits and hence \(\rho_k\) repeat after \(p\) steps. Subtraction gives
\[
z_{k+p}-z_k=p x_k.
\]
The left side is integral, so \(q\mid p\), a contradiction.

Suppose first that \(a\ne0\). For any irrational \(y\),
\[
\limsup_{m\to\infty}\|b^m y\|\ \ge\ \frac1{b+1}.
\]
Indeed, if the limsup were smaller, the signed nearest-integer errors \(e_m\) would eventually satisfy \(|e_{m+1}|+b|e_m|<1\). Since \(e_{m+1}-b e_m\) is an integer, it would be zero. A bounded tail with \(e_{m+1}=b e_m\) must vanish, contrary to irrationality. Apply this to \(y=a\xi\) in (1). On a nonterminating orbit,
\[
\limsup_{k\to\infty}\|h^{k+1}k!S\|\ \ge\ \frac1{b+1}.
\]
In particular \(S\) cannot be rational: the factorial would eventually clear its denominator.

It remains to exclude a relation using **only the digit derivatives**, where (1) alone gives no contradiction. If \(a=0\), the integers \(w_j=\sum_i c_i d_{j+i}\) are bounded. If \(S\) were rational, then for all large \(k\)
\[
T_k=h^k k!\left(S-\sum_{j=0}^{k}\frac{w_j}{h^j j!}\right)
\]
would be an integer. Boundedness of \(w_j\) gives \(T_k=O(1/k)\), so \(T_k=0\) eventually. Subtracting consecutive tails gives \(w_{k+1}=0\) eventually. If any \(c_i\ne0\), the resulting constant-coefficient recurrence determines the last digit in each window from the preceding digits. There are only finitely many such windows, so the digits are eventually periodic (or eventually zero for a relation of order zero). That makes \(\xi\) rational, again a contradiction. This proves the stated linear independence. Conversely, termination makes \(Z\) and \(D\) polynomials over \(\mathbb Q\).

**What remains open in this approach:** at even one reciprocal integer \(1/h\), a nontrivial rational linear relation among these values would certify termination of that orbit. The differential identity does not supply one: it also involves \(Z'(1/h)\), which is not in the independent family. No step above forces the required relation for arbitrary starting data.