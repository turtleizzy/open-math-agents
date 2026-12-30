# Simultaneous intervals near the exponent two thirds

Use the notation of the [mixed modulus recurrence](Dec30QCLeap.md).
In particular \(F(X)=\sum_iX_i^3\), \(J(X)=(X_i^2)_i\), and
\[
 \Lambda(q)=\{v\in\mathbb Z^3:\exists x\in\mathbb Z,\quad
                          v\equiv xJ(T(q))\pmod q\}.
\]
Let \(T(q)\) be compatible under divisibility, with
\(q^2\mid F(T(q))-n\) and \(\|T(q)\|_\infty^3\le Cq^4\) eventually.
An active prime \(p\) has no rational local limit, i.e. no \(P/E\)
with integral \(P,E,\ E\ne0\) and \(P\equiv ET(p^j)\pmod{p^j}\)
for every \(j\). Write \(S\) for any fixed finite set of active primes.

**[Theorem](Dec30QCSurgeRecurrence.lean).** If \(n\) has no integral
representation, then for every integer \(k\ge100\) there are arbitrarily
large integers \(b\) for which
\[
 \begin{gathered}
     2^{(3k+110)b}\le q\le2^{(3k+120)b},\quad
     q\text{ supported on }S,\quad 0\ne v\in\Lambda(q)\\
 \Longrightarrow\qquad
     \|v\|_\infty>2^{2kb},\qquad \|v\|_\infty^{3k+120}>q^{2k}.
 \end{gathered}
\]
The exponent \(2k/(3k+120)\) tends to \(2/3\), the scale suggested by
the index \(q^2\) for a primitive gradient. This strengthens the
previous interval result with limiting exponent \(1/2\). There is
no restriction on the number of primes in \(S\) or on factors of
\(3n\) in \(q\). All but at most two odd primes are active by the
[local criterion](Dec30QCLocal.md) and
[three-prime theorem](Dec30QCTunnel.md).

## A finite obstruction to a tangent line

Two innovations allow the improved exponent. The first is an
[independent obstruction](Dec30QCSurgeTangent.lean) to a tangent
line determined by a pair of short observations. Let \(b\ge100000\)
and \(b\le h\), with \(100h\le b^2\), \(b^{1400000}\le2^h\).
Assume the [window and joint rank hypotheses](Dec30QCPatch.md) at
parameter \(b^2\), both automatic for all sufficiently large \(b\)
under nonrepresentation. At moduli \(r,q\) take two observations
\(W,V\) in that window, i.e.
\[
 b^2<r\le2^{(b^2)^3},\quad W\in\Lambda(r),\quad
 b^{1400000}\|W\|^3\le r^2
\]
and similarly for \(V,q\). Put \(L=W\times V\), assume \(F(L)\ne0\)
and \(\|L\|\le2^h\). The affine line
\[
           W\cdot X=W\cdot T(r),\qquad V\cdot X=V\cdot T(q)
\]
has **no** point \(P/E\) with
\[
    E\ne0,\quad F(P)=nE^3,\quad L\cdot J(P)=0,\quad
    \max(\|P\|,|E|)\le2^h.
\]

Indeed, suppose such a point exists. Let \(H=b^{76000}\),
\(M=\operatorname{lcm}(1,\ldots,H^3)\), \(Y=ET(M)-P\).
The [observation estimates](Dec30QCSurgeScope.lean) at \(b^2\)
give both affine equations modulo each integer up to \(H^3\), and
thus at \(T(M)\) modulo \(M\). Choose a coordinate \(i\) with
\(z=L_i\ne0\). Then \(zY\equiv yL\bmod M\) with \(y=Y_i\).
Putting \(c=P\cdot J(L)\), \(f=F(L)\) gives
\[
                M\mid y^2(3zc+yf)
\]
by the [Taylor expansion](Dec30QCSurgeSplit.lean) at \(zP\).

If \(c\ne0\), let \(Q=\gcd(M,3zc+yf)\), and \(R=fP-3cL\).
Then
\[
             zR\equiv zfE\,T(M)\pmod Q,\qquad
             L\cdot J(zR)=3z^2fc^2\ne0 .
\]
Here \(\|zR\|\le2^{7h}\). If \(Q>2^{60h}\), choose a divisor \(d\)
of \(Q\) with \(2^{59h}\le d\le2^{60h}\), possible since every
prime of \(Q\) is at most \(H^3\le2^h\). The vector \(J(zR)\) is
an [observation in the window](Dec30QCSurgeTransverse.lean)
at \(d\) by compatibility and the height bound. Its determinant
against \(W,V\) is nonzero, contradicting joint rank.
Thus \(Q\le2^{60h}\) and \(M\mid Qy^2\).

In either case there is a nonzero \(x\) of absolute value at most
\(2^{60h}\) with \(M\mid xy^3\), taking \(x=Q\) when \(c\ne0\)
and \(x=f\) in the triple-root case. For every \(m\le H\) positive,
\(m^3\mid M\), hence \(m\mid xy\) by cubing. The relation \(zY\equiv yL\)
gives the [finite tests](Dec30QCSurgeClose.lean)
\[
                    m\mid |xz|(P-ET(m)).
\]
The [effective integrality theorem](Dec30QCPatchIntegral.lean)
at \(b\) applies because \(|xzE|\le2^{62h}\le2^{b^2}\).
This proves the obstruction.

## A sharper short vector in the projected lattice

The second innovation is the [projected estimate](Dec30QCSurgeProjected.lean).
Suppose \(p\) is prime, \(0\ne L\), \(\|L\|\le p^h,\ j\ge3h\),
and \(p^{j+h}\mid L\cdot J(U)\).
There is a nonzero integer vector \(v\) satisfying
\[
        v\times J(U)\equiv0\pmod{p^j},\qquad
        \|v\|\le p^{\lceil(j+h)/2\rceil+4}.
\]
The dependence on the height of the given normal has been reduced
to a square root.

Write \(L=mN\) with \(N\) primitive, \(m>0\), hence \(m\le p^h\).
Then \(p^j\mid N\cdot J(U)\). Choose \(i,d\) with
\(p^d\le |N_i|=\|N\|<p^{d+1}\), put \(a=\lceil(j-d)/2\rceil\ge d\).
On a [rectangular integer box](Dec30QCSurgePrism.lean) with
\(p^d\) consecutive entries in coordinate \(i\) and \(p^a+1\) in
each of the other coordinates, there are more than \(p^j\) points.
Pigeonhole their dot products with \(J(U)\bmod p^j\).
The nonzero difference \(Z\) has \(|Z_i|<|N_i|\), excluding every
nonzero integral multiple of \(N\). Thus \(v=N\times Z\ne0\)
by primitivity. The triple product identity gives the desired
congruence. If \(F(U)\equiv n\bmod p^j\), then \(nv\equiv
(v\cdot U)J(U)\bmod p^j\), including at primes of \(n\).

## The recurrence

Suppose every sufficiently late test interval in the theorem
contains a violation of \(\|v\|>2^{2kb}\).
Use the [rank-one strip](Dec30QCBandSparse.lean) at a large
parameter \(a\). The tests at \(a^2,a^4\) belong to this strip
and supply a common primitive normal \(N\). Taking \(W=nN\),
its [last supported modulus](Dec30QCRimLast.lean) \(r\) with
\(W\in\Lambda(r)\) satisfies
\[
       r\ge2^{(k+100)a^4},\qquad \|W\|\le2^{a+2ka^2}.
\]
[Round](Dec30QCSurgeOutside.lean) to \(b\ge a^4\) such that
\(2^{(k+100)b}\le r\le2^{(k+101)b}\). Thus
\(120000(a+2ka^2)\le b\). Choose violations \(V\) at \(q\)
for \(b\) and \(U\) for \(b^2\). Because \(q>r\|V\|\),
the content bound forces \(L=W\times V\ne0\).
The [plane bound](Dec30QCRimAvoid.lean) ensures that \(W\) has
pairwise distinct entries, so \(F(L)\ne0\) by Fermat's cubic theorem.

The observations \(W,V,U\) fit the strip at \(b\), and \(W,V\)
also fit the larger parameter \(b^2\). Hence \(L\cdot U=0\).
As in the [previous argument](Dec30QCLeap.md), the late
observation supplies [a prime](Dec30QCSurgePrime.lean) \(p\in S\)
with \(L\cdot J(T(p^j))\equiv0\bmod p^j\) through depth \(2J\),
where \(x\) is minimal with \(p^x\ge2^b\), \(I=kx\),
\(J=10^{10}(I+100x)\). The first charge transfers to depth
\(j_*=2I+50x\), since \(p^{j_*}\le2^{(2k+51)b}\).

Now \(\|L\|\le p^{x+2I+1}\). Apply the sharper projected estimate
from \(j_0=6I+40x\) through \(J\), using the relation at \(2J\)
before transfer down to depth \(j\). It gives
[observations](Dec30QCSurgeRoute.lean) at \(p^j\) of height
at most \(p^{I+3x+\lceil j/2\rceil+2}\), the very same budget as
in the earlier argument with the smaller second coefficient.
All fit the strip at \(b\) and are independent of \(W\) by maximality.

Take the first observation parallel to the terminal one. A
[late switch](Dec30QCSurgeLate.lean) recovers a tangent point by
the multiple-root formula. In the [early case](Dec30QCSurgeEarly.lean)
recover the point from the primitive direction of the first such
observation. The first plane follows from transfer at \(j_*\) if
the first index is \(j_0\), or from the two independent charges
at the switch. Cramer's rule supplies the second plane.
Both computations retain the height bound \(p^J\).

Finally take \(h=(\prod_{p\in S}p)10^{10}(k+100)b\), so
\(p^J,\|L\|\le2^h\). Since \(k,S\) are fixed, all the required
scale inequalities hold for large \(b\). The recovered point
[contradicts](Dec30QCSurgeJoin.lean) the first obstruction,
completing the proof.

## Verification and scope

The 20 modules with prefix Dec30QCSurge form one chain from
Dec30QCLeapRecurrence to Dec30QCSurgeRecurrence. Lean 4.33.1
checked these results in ThreeCubesResearch.QC.Surge. Printed
dependencies are confined to propext, Classical.choice and Quot.sound.
The existence of critical compatible rows for all admissible
targets and the sum-of-three-cubes conjecture remain open.
