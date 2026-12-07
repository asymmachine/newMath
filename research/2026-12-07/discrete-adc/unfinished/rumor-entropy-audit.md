**Audit verdict:** The proposed \((\sqrt3-1)/2\) bound is valid. The path splitting, denominator divisibility, and short-word count all hold with the stated window endpoints. But the count can be sharpened: a short word can identify a line **across different paths** if the slope denominators are in the same size range. This gives \(1/2\) in place of \((\sqrt3-1)/2\).

**Theorem (Woomou — factor-complexity obstruction).** Fix an integer \(b\ge2\). If a rumor orbit never reaches zero, then the greedy quotient word of every fixed tail satisfies
\[
\boxed{\quad P(L)\ge \left\lceil b^{L/2}\right\rceil\qquad\text{for every }L\ge1.\quad}
\]
In particular, its factor entropy is at least \(\tfrac12\log b\). Here \(P(L)\) counts factors in the **whole tail**, not just those observed in a finite prefix.

### Audit of the proposed argument

Normalize the tail so \(0<z_i<m_i=m_0+i\); removing an unnormalized initial step can only decrease its factor counts. Use the proposed \(N=\lfloor b^{L/2}/4\rfloor\) and \(M=m_0+N+L+1\), for \(L\) sufficiently large.

* **Lines and denominators.** At two occurrences of a word, its telescoping identity gives \(\lvert a-A/b^L\rvert\le M/(g b^L)\) for the secant of gap \(g\). Two unequal secants from the first occurrence would therefore give \(1\le M(g_1+g_2)/b^L<1\). Thus the line is unique in the window. The bounds \(|a|\le2,\ |c|\le4\) follow as stated: \(C/b^L\le2\) and \(M^2/b^L\le1/4\). Importantly, if \(q\) is the reduced denominator of \(a\), then **\(q\le N\) and \(qc\in\mathbb Z\)**: \(q\) divides an occurrence gap, and \(c=z_i-a m_i\).
* **Path splitting.** A deleted edge represents a singleton \((L+1)\)-word among starts \(0,\ldots,N-1\), so there are at most \(H:=P(L+1)+1\) paths, including isolated vertices. On a retained edge, a second start \(j\le N-1\) supplies both a second prefix point at \(j\) and a second suffix point at \(j+1\le N\). Hence both lines are defined and the update \((a,c)\mapsto(ba-d_i,b(c-a))\) is exact. This does not assume that all occurrences of the prefix share the next digit.
* **No return.** For a returning digit block with primitive root of length \(p\), the fixed line of the root is also the unique fixed line of the block. Its equations are \(Da=A,\ Dc=C+pa\), \(D=b^p-1\), with \(A,C\) taken for the root. Since \(q\mid D\) and \(qc\in\mathbb Z\), we get \(Dc\in\mathbb Z\), hence \(q\mid p\). For \(0<A<D\), the primitive purely periodic expansion of \(A/D\) has period \(p\), but long division has at most \(q-1\) nonzero remainders, a contradiction. The endpoint fixed lines \(z=0\) and \(z=m+b/(b-1)\) miss the normalized states. Thus a line cannot repeat **on one path**; no such assertion is needed across paths.

These checks justify the proposed inequality (4). In particular, on the small-denominator suffix it is the **single lattice** \(q_*^{-1}\mathbb Z\) that matters, not merely a separate bound \(q\le Q\) at each vertex. For two starts with the same next \(s\) digits, the slope difference grows by \(b^s\); if it vanishes, the intercept difference grows by \(b^s\). Since \(b^s\ge9q_*\), the endpoint bounds force equality of the starting lines. No return then gives at most \(P(s)\) such starts per suffix, plus at most \(s\) end vertices. Large-denominator occurrences have the claimed spacing, and isolated vertices are covered by the path allowance. With \(Q=4P(L)\), (4) indeed gives \(1/2\le h+h^2\), where \(h=\lim_L L^{-1}\log_b P(L)\).

### Sharpening: count a denominator range across all paths

For each dyadic \(U=2^j\), \(j\ge0\), consider vertices whose slope denominator lies in \([U,2U)\). Set
\[
r_U=\left\lceil\log_b(36U^2)\right\rceil,\qquad
S=\left\lceil\log_b(36N^2)\right\rceil.
\]
Discard the vertices with fewer than \(S\) path edges remaining. This costs at most \(SH\) vertices, including all isolated ones. Every remaining vertex has a line, and \(q\le N\), so it has at least \(r_U\) edges available for its range.

**Cross-path comparison.** Suppose two remaining vertices in the same range have the same next \(r_U\) digits. Their initial line parameters lie respectively in \(q_1^{-1}\mathbb Z\) and \(q_2^{-1}\mathbb Z\). Thus any nonzero difference of slopes has magnitude at least
\[
\frac1{q_1q_2}>\frac1{4U^2}.
\]
After \(r_U\) common digits that difference would have magnitude greater than \(36/4=9\), whereas the endpoint slopes differ by at most \(4\). The initial slopes therefore agree, and stay equal during the comparison. Now the same argument applies to the intercepts: a nonzero difference would grow beyond \(9\), whereas the endpoint intercepts differ by at most \(8\). **The two starting lines are identical**, even if the paths are different.

Equality across paths is not a contradiction. What it gives is spacing: all integral occurrence points on that line have indices congruent modulo its slope denominator \(q\). Consequently each \(r_U\)-word accounts for at most \(1+\lfloor N/U\rfloor\) remaining vertices in this range. Their total number is at most
\[
P(r_U)(1+N/U)\ \le\ 2N\,\frac{P(r_U)}{U}\qquad(U\le N).
\]

For the small denominators, fix a dyadic cutoff \(K\). There are at most
\[
D_K=\sum_{1\le q<K}(4q+1)(8q+1)
\]
possible lines with \(q<K\), by the parameter bounds and integrality of \(qa,qc\). Each occurs at most once per path. We thus have the finite inequality
\[
N+1\ \le\ (S+D_K)H+
2N\!\!\sum_{\substack{U=2^j\\K\le U\le N}}\frac{P(r_U)}{U}. \tag{*}
\]

Suppose \(h<1/2\), and choose \(h<\alpha<1/2\). Submultiplicativity gives the entropy limit, so \(P(t)\le C b^{\alpha t}\) for all \(t\), with a fixed \(C\). Hence
\[
\frac{P(r_U)}U\le C(36b)^\alpha U^{2\alpha-1}.
\]
Because \(U\) runs over **dyadic** values and \(2\alpha-1<0\), this bound is summable. Choose \(K\) fixed so that the sum term in \((*)\), including its factor \(2N\), is at most \(N/2\). For this fixed \(K\), the other term is
\[
(S+D_K)H=O_K\!\left(L b^{\alpha L}\right)=o(N).
\]
This contradicts \((*)\), proving \(h\ge1/2\). Finally, submultiplicativity gives \(h=\inf_{L\ge1}L^{-1}\log_b P(L)\), which yields the asserted bound at **every** length.

The improvement over the supplied path argument is the use of \(O(\log_b U^2)\) common digits to identify a line globally within a denominator range, followed by arithmetic spacing rather than a no-return claim across paths. This is a mathematical proof, not a Lean check or a proof of universal termination; it leaves tails of entropy at least \(\tfrac12\log b\) unresolved.