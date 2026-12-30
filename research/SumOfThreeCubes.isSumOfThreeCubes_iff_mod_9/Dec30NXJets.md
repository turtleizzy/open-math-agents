# An exponent of 11/6 when the auxiliary cubic has a rational root

**Paper proof with a finite rank calculation.** The [Lean proof of
subquadratic growth](Dec30NXRunge.md) supplies one ingredient.
The [rank check](Dec30NXJets.cpp) for the stronger exponent is in C++.
This exponent has not been checked end to end in Lean.

Fix a noncube \(n\in\mathbb Z\). Consider triples \(x^3+y^3+z^3=n\)
with \(c=y+z>0,\ A=y-z\), for which
\[
                     cL^3+9xL+9A=0
\]
has a rational root. Then as \(c\to\infty\)
\[
                         |A|\ll_n c^{11/6}.
\]
The extra condition on the root is essential to the argument. This
does not give a triple at any missing level.

## The two divisibilities

Use the integral coordinates of the [first proof](Dec30NXRunge.md).
After interchanging \(y,z\) and changing the sign of \(L=r/B\)
if necessary, put
\[
 \begin{gathered}
 c=B^2v,\quad B,v>0,\qquad u+w=B^3v,\quad w-u=rt\ge0,\qquad
 n=t^3+uvw,\\
 \mu=u/B,\quad Z=c\mu,\quad U=c\mu^2=u^2v,\quad
 b=2\mu,\quad V=c-b,\quad D=4n+cV^2-c^3.
 \end{gathered}
\]
Here \(t=x+vr^2/3\) is integral. We have
\[
 D=4t^3,\quad V=rt/B,\quad B\mid U+9n,\quad B\mid t^3+8n .
\]
Indeed the [last divisibility](Dec30NXInvariant.lean) gives the previous
one by \(U+9n=uv(u+w)+t^3+8n\). In particular \(\gcd(B,t)\mid8n\).

Consider nonnegative \(i,j\) with \(j\le3i\), and write
\(\ell=\max(0,j-2i)\). The polynomial
\[
        M_{ij}=c^{i-\ell} b^{j-2\ell}(cb^2+36n)^\ell
\]
takes integer values. To see this use \(B^2\mid c\),
\(B\mid cb^2+36n\) and \(Bb\in\mathbb Z\). The net power of
\(B\) after substitution is at least \(2i-j+\ell\ge0\).
Its first term is \(c^i b^j\), and all other monomials have smaller
powers of both \(c\) and \(b\).

## A polynomial of small size

Take the following index set
\[
 0\le i\le57,\quad 0\le j\le3i,\quad 6i+j\le377,\quad
                          i+j\equiv2\pmod3 .
\]
There are fixed integer coefficients \(a_{ij}\), with
\(a_{57,35}\ne0\), such that
\[
           P=\sum a_{ij} n^{(173-i-j)/3} M_{ij}
\]
has the following property. Substitute \(b=c-V\) and reduce the
power of \(c\) to at most two with \(c^3=cV^2+4n-D\). Every
remaining term \(c^h V^a D^d\), with coefficients depending on \(n\),
satisfies \(a+3d\ge87\). In particular \(B^{173}P/t^{87}\) is
integral when \(t\ne0\). Together with \(P\in\mathbb Z\), this implies
\[
                 (8n)^{173}P/t^{87}\in\mathbb Z .
\]
Indeed the denominator of \(P/t^{87}\) divides both \(B^{173}\)
and \(t^{87}\), hence \(\gcd(B,t)^{173}\).

Here are the details of the finite calculation. Give \(c,b,V\)
weight one and \(n,D\) weight three. All terms of \(P\) have weight
173, including after reduction. Thus the coefficient of each
\(c^h V^a D^d\) is a scalar times a single power of \(n\), and
\(h+a\equiv2\bmod3\). It suffices to calculate at \(n=1\).
There are 1305 conditions, one for each \(a,d\ge0,\ a+3d<87\),
since this fixes the residue \(h\in\{0,1,2\}\).

Omitting \((57,35)\), the 1306 remaining columns have rank 1305
modulo 65521. Hence they span over \(\mathbb Q\). Express the
omitted column as a linear combination and clear denominators.
The check uses the basis \(c^h V^a D^d\) above, retaining all three
\(h\)'s during multiplication. Multiplication by \(c\) uses the single
reduction relation. Multiplication by \(c-V\) uses this same map
minus the shift on the \(V\) exponent. Discarding terms with
\(a+3d\ge87\) at any step is valid since no later step can decrease
that weight. Thus each column can be computed as
\[
 \sum_{s=0}^{\ell} \binom{\ell}{s}36^s
                       c^{i-s}(c-V)^{j-2s}.
\]
The program checks primality by trial division and reduces the
columns by ordinary elimination. A reproducing command is

```sh
g++ -O3 -std=c++17 Dec30NXJets.cpp -o /tmp/nx30_jets && /tmp/nx30_jets
```

## Dominance at infinity

Suppose \(c\to\infty\) and \(|A|/c^{11/6}\to\infty\).
As in the first proof \(4n-c^3=t^2(t+3x)\ne0\) eventually.
Hence \(t^2\ll c^3\). The equation \(4x^3=4n-c^3-3cA^2\) gives
\(|x|\gg c^{1/3}|A|^{2/3}\), so \(|t|/|x|\to0\).
Consequently \(t^2\ll c^3/|x|\), and
\[
              |\mu|\le2(|n|+|t|^3)/c^2
                      \ll_n c^{-2}+c^2/|A|=o(c^{1/6}).
\]
Also \(|\mu|\to\infty\) by the bounded-ratio exclusion
`Root.Trace.capped` in [Collapse](Dec30NXCollapse.lean), applied
to the [integral trace](Dec30NXTrace.lean) with \(Z=c\mu\).
Here \(u\ne0\) follows from the noncube assumption.

In \(P\) the monomial \(c^{57}b^{35}\) dominates. At equal
\(c\)-degree all competing powers of \(b\) are smaller. For \(i<57\)
the relative size is \(O_n((|b|^6/c)^{57-i})=o(1)\).
Thus \(P\ne0\) eventually. But \(t^3=n+c\mu^2-c^2\mu\sim-c^2\mu\),
so \(P/t^{87}=O_n(|\mu|^6/c)=o(1)\).
This contradicts the fixed denominator from the preceding section.
