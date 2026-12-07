**Verdict: Woomou’s \(\tfrac12\log b\) factor-entropy obstruction is valid, including the bound at every length.** The cross-path identification works within a fixed window and denominator range. Two qualifications matter: end vertices are discarded **as comparison starts only**, and the intercepts are compared **after** the slopes have been proved equal. With those interpretations, the finite inequality \((*)\) holds.

### Window and path checks

Fix a tail and write \(m_i=m_0+i\). We may assume \(0<z_i<m_i\): dropping an unnormalized initial step only removes factors. Write \(d_i=\lfloor bz_i/(m_i+1)\rfloor\), and let \(P(t)\) count the length-\(t\) factors in this whole normalized tail.

For a word \(w=e_1\cdots e_t\), put \(A(w)=\sum_{s=1}^t e_s b^{t-s}\) and \(C(w)=\sum_{s=1}^t s e_s b^{t-s}\). At an occurrence starting at \(i\),
\[
z_{i+t}=b^t z_i-A(w)m_i-C(w).
\]
Take \(N=\lfloor b^{L/2}/4\rfloor\), \(M=m_0+N+L+1\). Since the tail is fixed, \(2MN<b^L\) and \(M^2/b^L\le 1/4\) for all sufficiently large \(L\).

If two starts of an \(L\)-word in \([0,N]\) have gap \(g\), their secant slope satisfies
\[
\left|a-\frac{A(w)}{b^L}\right|\le \frac{M}{g b^L}.
\]
Two distinct slopes from the first start, with gaps \(g_1,g_2\), would differ by at least \(1/(g_1g_2)\), forcing \(b^L\le M(g_1+g_2)\le 2MN\). Thus each repeated \(L\)-word defines one line \(z=am+c\) in the window. Since \(A(w)/b^L<1\) and \(C(w)/b^L\le (b-1)\sum_{s\ge1}s/b^s\le2\), the secant estimate and the telescoping identity give
\[
|a|\le2,\qquad |c|\le 2+M/b^L+M^2/b^L\le4.
\]
For the reduced denominator \(q\) of \(a\), we have \(q\mid g\), hence \(q\le N\), and \(qc=qz_i-(qa)m_i\in\mathbb Z\).

Delete the edge \(i\to i+1\) when its \((L+1)\)-word occurs only once among starts \(0,\ldots,N-1\). This leaves at most \(H=P(L+1)+1\) paths. On a retained edge, a second occurrence at \(j\) supplies distinct prefix points at \(i,j\) and distinct suffix points at \(i+1,j+1\), **both suffix starts still in \([0,N]\)**. Applying the recurrence to the two prefix points therefore transports the line exactly by
\[
T_{d_i}(a,c)=(ba-d_i,\ b(c-a)).
\]

For the small-denominator count we need no return **within** a path. If a nonempty block returns a line to itself, write the block as a power of its primitive root \(u\) of length \(p\). Every nonempty word \(w\) has a unique fixed line under its affine action: its equations are
\[
(b^{|w|}-1)a=A(w),\qquad (b^{|w|}-1)c=C(w)+|w|a.
\]
The fixed line for \(u\) is fixed by its power, so it is the returning line. Put \(D=b^p-1\). Then \(q\mid D\), so \(qc\in\mathbb Z\) gives \(Dc\in\mathbb Z\). The second equation now implies \(pa\in\mathbb Z\), or \(q\mid p\). If \(0<A(u)<D\), the base-\(b\) expansion of \(a=A(u)/D\) is \(0.\overline u\), of least period \(p\) by primitivity. But \(q>1\) is coprime to \(b\), so long division cycles through at most \(q-1\) nonzero remainders: \(p\le q-1\), a contradiction. The two endpoint cases give \(z=0\) and \(z=m+b/(b-1)\), neither containing a normalized positive state. This proves the required no-return statement.

### The cross-path identification

For dyadic \(U\le N\), put \(r=r_U=\lceil\log_b(36U^2)\rceil\), and put \(S=\lceil\log_b(36N^2)\rceil\). Exclude as starts the vertices with fewer than \(S\) retained edges ahead on their original path. There are at most \(SH\) such vertices. Their line labels, when present, remain available as **endpoints** of comparisons. This also explains why \(r\le L\) is not needed: what is needed is \(r\le S\) actual transport edges.

Take two eligible starts in the bin \(U\le q_1,q_2<2U\) with the same \(r\) digits beginning at the starts. Iterating the common updates gives the exact difference formula
\[
(\Delta a_r,\Delta c_r)
=b^r\bigl(\Delta a_0,\ \Delta c_0-r\Delta a_0\bigr).
\]
Both initial differences belong to \((q_1q_2)^{-1}\mathbb Z\). If \(\Delta a_0\ne0\), then
\[
|\Delta a_r|\ge \frac{b^r}{q_1q_2}>9,
\]
contrary to \(|\Delta a_r|\le4\). **Only now** can we use \(\Delta c_r=b^r\Delta c_0\): a nonzero initial intercept difference would likewise give \(|\Delta c_r|>9\), contrary to the bound \(8\). Hence the starting lines agree. No common path or common endpoint denominator was assumed.

For a fixed \(r_U\)-word in this bin, all eligible starts consequently lie on one line of reduced slope denominator \(q\ge U\). Any two such indices satisfy \(q\mid(i-j)\), since \(a(i-j)=z_i-z_j\) is integral. Thus the word accounts for at most \(1+\lfloor N/q\rfloor\le 2N/U\) starts. This is a spacing bound, not a claim that a line cannot recur across paths.

For a dyadic cutoff \(K\), the lines with \(q<K\) number at most \(D_K=\sum_{q<K}(4q+1)(8q+1)\), with \(q\ge1\). Each occurs at most once per path. Combining the excluded starts, small denominators, and remaining bins proves
\[
N+1\le (S+D_K)H+
2N\sum_{\substack{U=2^j\\K\le U\le N}}\frac{P(r_U)}{U}. \tag{*}
\]

### Direct check of the every-length conclusion

Suppose even **one** length \(t\ge1\) fails, so \(\alpha=t^{-1}\log_b P(t)<1/2\). Splitting any factor into blocks of length \(t\) and a remainder gives, with \(P(0)=1\),
\[
P(kt+v)\le P(t)^kP(v)\qquad(0\le v<t).
\]
Thus \(P(s)\le B b^{\alpha s}\) for every \(s\), for a constant \(B\) independent of the window length \(L\). In particular,
\[
\frac{P(r_U)}{U}\le B(36b)^\alpha U^{2\alpha-1}.
\]
The sum of this majorant over dyadic \(U\ge K\) tends to zero as \(K\to\infty\). Choose \(K\) **before sending \(L\) to infinity** so the sum term in \((*)\) is at most \(N/2\). For that fixed \(K\),
\[
(S+D_K)H=O_K(Lb^{\alpha L})=o(N).
\]
This contradicts \((*)\).

Hence no length fails: \(P(L)\ge\lceil b^{L/2}\rceil\) for every \(L\ge1\). Submultiplicativity gives existence of the factor-entropy limit, which is therefore at least \(\tfrac12\log b\). The result is conditional on nontermination; it is neither a proof of universal termination nor a Lean verification.