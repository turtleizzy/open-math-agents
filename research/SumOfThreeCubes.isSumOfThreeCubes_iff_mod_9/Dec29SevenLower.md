# The typical exponent at a rational center

This note uses the notation and random parameters of
[the all-moduli construction](Dec29Seven.md), with \(n\ne0\).
For almost every choice, the following holds for **every** compatible
row \(T\) representing these same local points and satisfying
\(F(T(q))\equiv n\bmod q^2\).
\[
     \limsup_{q\to\infty}\frac{\log(1+\|T(q)\|)}{\log q}\ge 7/5 .
\]
By the upper bound, equality holds for a choice of minimum-norm
representatives. The lower bound concerns a particular class of
local data. Even a level with an integer solution has such data.

## A sharper count in the dual

Fix just one prime \(p\mid D\), and let \(N=p^h\).
We first show for \(1\le Y<N\) that
\[
                  \#\{\tau:\mu_{\tau,1}\le Y\}\ll_p Y\log(2N).
                                                                  \tag{1}
\]
Consider vectors \((a,b,c)\in\mathcal D_{\tau,1}\) of this size with
\(c\) a unit at \(p\). We may assume \(2Y<N\) by the trivial bound.
Choose a power \(K\) of \(p\) with \(2Y<K\le 2pY,\ K\mid N\).
For each class of \(\tau\bmod K\) the vectors span a space of
dimension at most two. Indeed, with \(\sigma\) any lift of this class,
\[
           b+cg'(\sigma)\equiv0\bmod K,\qquad
           a+b\sigma+c g(\sigma)\equiv0\bmod K^2
\]
by Taylor expansion and the defining congruences at \(\tau\).
The determinant of three vectors in the class is divisible by \(K^3\)
and has absolute value at most \(6Y^3<K^3\).

Each such class gives at most two distinct residues \(\tau\bmod N\).
To prove this, normalize a vector by \(c\) and set \(s=-b/c\).
There is a unique \(\xi\equiv\tau\bmod N\) with \(g'(\xi)=s\),
by lifting one digit at a time. Define \(H(s)=s\xi-g(\xi)\).
Then \(a/c\equiv H(s)\bmod N^2\) by Taylor expansion. The function
\(H\) has integral Taylor coefficients on the one residue class
in question, \(H'(s)=\xi\), and \(H''(s)=1/g''(\xi)\) is a unit.

Suppose three distinct residues occur and index their vectors by
\(i=1,2,3\). Then \(v_p(s_i-s_j)<h\) for distinct indices.
The determinant of the rows \((H(s_i),-s_i,1)\) divided by the
Vandermonde product \(\prod_{i<j}(s_i-s_j)\) is a unit. In fact
expand at \(s_1\). The degree-two term contributes a unit up to
sign since \(p\ge5\). Each term of degree \(d\ge3\) after division
is an integral polynomial homogeneous of degree \(d-2\) in
\(s_2-s_1,s_3-s_1\), hence divisible by \(p\). Replacing \(H(s_i)\)
by \(a_i/c_i\) in one row changes this quotient by a number of
valuation at least \(2h-\sum_{j\ne i}v_p(s_i-s_j)>0\). The
determinant is therefore nonzero, a contradiction.
This gives \(O_p(Y)\) residues for unit \(c\).

For a general nonzero vector, \(c\ne0\) and \(d=p^{v_p(c)}\le Y\).
Then \(d\) divides \(a,b\) as well. Divide by \(d\), reduce the
precision from \(N\) to \(N/d\), and use the unit count with
\(Y/d\). Each residue modulo \(N/d\) has at most \(d\) lifts.
Summing over the powers \(d\) proves (1). In particular,
\[
                      \sum_{\tau}\mu_{\tau,1}^{-1}\ll_p\log^2(2N).
                                                                  \tag{2}
\]

## Finding a short vector in the gradient line

Let \(B=N^2\). We will obtain \(G_0\) coprime to \(D\) and
\(v\in\mathbb Z^3\) such that, as \(N\to\infty\),
\[
  G_0=N^{1/2+o(1)},\quad q=B G_0,\quad \|v\|\le N^{3/2+o(1)},
  \qquad v\equiv c_0 J(T(q))\bmod q,\quad
                  v\cdot(DT(q)-A)\ne0.                             \tag{3}
\]
Use the planar bound of the first note to choose
\[
  j\equiv tm\bmod B,\qquad p\nmid m,\qquad |m|,|j|\le N^{1+o(1)} .
\]
Indeed reduce any pair with first coordinate 1 using \(p\) times
the two independent short vectors by rounding real coefficients.
By pigeonhole applied to \(m g(t)\bmod B\) there are \(1\le G\le\sqrt N\)
and \(|k|\le2N^{3/2}\) with \(k\equiv Gm g(t)\bmod B\).
Use the residues of \(0,1,\ldots,\lfloor\sqrt N\rfloor\) times the
given value in \(\lfloor\sqrt N\rfloor\) equal intervals.

Almost surely every such choice gives \(G_0=N^{1/2+o(1)}\) where
\(G_0\) is \(G\) with all primes dividing \(D\) removed.
Here is the detail. Fix \(0<\delta<1/4,\ 0<\eta<\delta/20\),
and allow \(|m|,|j|\le R=N^{1+\eta}\).
For each fixed \(G\le\sqrt N\) we bound the number of possible
residues \(t\bmod N^2\) by
\[
                         \ll N^{3/2+2\eta+o(1)} .                   \tag{4}
\]
Count points of \(\mathcal L_{\tau,G}\) with \(p\nmid m\) in the
box of radii \(R,R,S\), where \(S=2N^{3/2}/G\).
In rank three the parallelepiped argument bounds the count by
\(O(R^2 S G/N^3)\) for each \(\tau\). In rank two it gives
\(O(\max(R^2,RS)G/(N\mu_{\tau,1}))\). Indeed, a plane section
of the enlarged box has area \(O(\max(R^2,RS))\) by projection
along the largest normal coordinate, and the scaled dual for \(G\)
is contained in that for 1. In rank one only a nonzero projection
to the first two coordinates can contribute. The count is then
\(O(1+R/\rho_\tau)\), where \(\rho_\tau\) is the planar minimum
for \(j\equiv\tau m\bmod N\). The elementary pair count in the
first note gives \(\sum_\tau1/\rho_\tau\ll N^{1/2+o(1)}\).
Sum the three bounds over \(\tau\) using (2). Each point determines
at most one residue of \(t\bmod N^2\) by \(j/m\), proving (4).

There are \(O_D(N^{1/2-\delta/4})\) choices of \(G\le\sqrt N\)
with \(G_0\le N^{1/2-\delta}\). Indeed either \(G\le N^{1/2-\delta/2}\)
or \(G\) has a smooth divisor \(b\ge N^{\delta/2}\). For the latter
sum \(\sqrt N/b\) using convergence of \(\sum b^{-1/2}\) over smooth
\(b\). By (4) and division by \(\gg_p N^2\) the probabilities are
summable over \(N=p^h\). Taking countably many \(\delta\to0\) proves
the assertion.

Set \(v=\operatorname{adj}(M)(Gm,Gj,k)^{\mathsf t}\).
Its size satisfies (3). Modulo \(G_0\) it is \(k X^2 Z J(A)\) by
the last column of the adjugate, and \(A\equiv D T(q)\bmod G_0\).
Modulo \(B\), writing \(T_*=T(q)\), we have
\[
                [e,T_*] v\equiv\det(M)Gm J(T_*)\bmod B .
\]
Indeed apply the adjugate to the defining direction congruences.
The factor \([e,T_*]\) is a unit at \(p\), and so is
\([A,T_*]\), since \(e\equiv X^2 A\bmod p\).
Thus the two gradient multipliers combine by CRT. On taking the
dot product with \(D T_*-A\) we see that \(v\cdot(D T_*-A)\)
has valuation \(v_p(G)\) since \(D F(T_*)-[A,T_*]\) is a unit
and \(p\nmid m\det(M)\). Here \(v_p(G)<2h\). This proves (3).

## Passing to a small multiple

Take any row for the same local data. If \(\|T(q)\|>q^2\)
infinitely often the conclusion holds, so assume otherwise.
For each large \(q\) in (3), put \(z=v\cdot(D T(q)-A)\ne0\).
Then \(|z|\ll q^3\). Take \(K=\lceil5\log_2 q\rceil\), \(d=|D|\),
\(a=2dK+1\). For some \(1\le r\le a+dK\) we have
\[
                          18\|v\|\|T(qr)\|\ge q^2 .                 \tag{5}
\]
To see this, suppose otherwise. For every such \(r\), compatibility
and expansion give
\[
                 q^2\mid 3v\cdot(T(qr)-T(q)).
\]
The size bound makes this dot product zero. In particular for
\(r=a+di,\ 0\le i\le K\), we have \(r\mid z\), since
\((r,D)=1\) and \(D T(qr)\equiv A\bmod r\).

But a nonzero common multiple \(z\) of the progression satisfies
\[
        \prod_{i=0}^K(a+di)\ \bigm|\ z\,d^K K!,\qquad |z|\ge 2^K.
\]
Indeed, use induction on the product length. Apply the shorter
identity to both the initial and final segments, multiply each
right side by its missing endpoint and subtract. The estimate
follows from \(a\ge2dK\) and \(K!\le K^K\). This contradicts
\(|z|\ll q^3\), proving (5). Finally
\(\|v\|\le q^{3/5+o(1)}\), \(qr=q^{1+o(1)}\), and (5) proves
the assertion.

The argument at multiples does not need randomness or curvature.
[The progression inequality](Dec29SevenProgression.lean),
[the constancy assertion](Dec29SevenResonance.lean) and
[the finite lower bound](Dec29SevenMultiple.lean) are checked in Lean.
[The adjugate identities](Dec29SevenAdjugate.lean) and
[the combined gradient line](Dec29SevenLine.lean) verify the
finite step from the two slope congruences to (3), given the
unit and nondivisibility hypotheses. The estimates (1) through (4),
the simultaneous choice of local points and the asymptotic conclusion
are on paper.
