# Matching lower and upper bounds for multiple quadratic rows

**[Lean theorem](Dec30HASharp.lean).** Fix \(n\ne0\) with
\(n\not\equiv4,5\bmod9\) and \(m\ge2\). There are \(m\) fixed
[compatible rows](Dec30HA.md) \(T_i\) for which
\[
              \min_{i<m}\|T_i(q)\|_\infty \ll q^{1+1/(2m)}
                    \qquad(q\ge1).
\]
There is a constant \(H\) such that every sufficiently large \(r\)
has some integer \(q\in[r,Hr]\) with
\[
 \min_{i<m}\ \min_{\substack{X\in\mathbb Z^3,\ X\equiv T_i(q)\bmod q\\
                  q^2\mid F(X)-n}}\|X\|_\infty
                    \gg q^{1+1/(2m)},\qquad F(X)=\sum_j X_j^3.
\]
Both constants may depend on the chosen rows. This gives an exact
power lower bound for specially constructed systems, even allowing
arbitrary changes of representatives. The earlier
[logarithmic argument](Dec30BAAnchorSharp.md) works with fewer
hypotheses on the denominator supports and a different local lift.
No lower bound for unrestricted rows follows. For a represented
integer there is always a bounded constant row.

## Many denominator primes

We use the [quadratic lift](Dec29QuadLift.md) at rational anchors
\(A_i/D_i\) with pairwise coprime denominators, each having at least
\(2^m\) distinct prime divisors. The [new selection theorem](Dec30HARich.lean)
allows any prescribed positive number of prime factors at each index,
and simultaneous avoidance of a fixed finite set.

Here is the extra argument in the [construction](Dec30HASeed.lean).
The interpolation of [UniformSeedCenter](UniformSeedCenter.lean) and
[normalization by fixed content](Dec30HASupported.lean) produce
a nonconstant integer polynomial \(P\) giving the denominator before
division by some fixed \(a\ne0\). An entire progression of parameters
\(u+vs\), with \(s\ne0\), works for the normalization, including
the unit conditions. Suppose \(P(u+vs)=h\ne0\). Change the argument
by a multiple of \(ah^2s\), excluding polynomial values \(0,h,-h\).
The new value has the form \(h(1+ahz)\), and the second factor has
a prime divisor outside \(ah\). Iteration [gives as many as desired](Dec30HAValues.lean).
No theorem on prime values of binary cubics is needed.

## Two inequalities at one anchor

Suppress the index. Write \(q=gB\), where \(B\) is the part supported
on the prime divisors of \(D\), and put \(P(V,X)=\sum_j V_j X_j^2\).
In addition to the rational anchor \(A/D\), the lift uses a point
\(R(t)/E(t)\) obtained by intersecting a tangent line through \(A/D\)
with the cubic. Its parameter satisfies \(t\equiv1\bmod D\) and
\(t^2\equiv\delta\bmod B\), where \(\delta=1-D^2<0\).
Every [hit](Dec30HAGrid.md) \(X\) has the
[local congruences](Dec30HALocal.lean)
\[
               DX\equiv A\pmod g,\qquad
               E(t)X\equiv R(t)\pmod B .
\]

**[Separation](Dec30HASeparation.lean).** Two distinct hits \(X,Y\)
at the same \(q\) satisfy
\[
      q^2\min(g^2,B)\ll(\|X\|+\|Y\|)^2.                         \tag{1}
\]
Write \(Y-X=qV\) with \(V\ne0\). Taylor expansion gives
\(q\mid3P(V,X)\). Thus \(g\mid3P(V,A)\) and \(B\mid P(V,R(t))\),
using \(3\nmid D\). If \(P(V,A)\ne0\), then \(g\ll\|V\|\).

Otherwise take the two independent short vectors from
[Good.bounded](Dec29QuadLiftBasis.lean), choosing one, say \(U\),
independent of \(V\). It satisfies
\[
   P(U,A)=0,\qquad B\mid P(U,R(t)),\qquad \|U\|\ll\sqrt B.
\]
Put \(e=A_0^2 A-(nD^3,0,0)\) and \(b=(A_1^2,-A_0^2,0)\).
These vectors span the tangent plane of directions at \(A\).
The scalar \(P(e,R(t))\) is a unit modulo \(B\) by the choice
of \(t\bmod D\). The determinant of \(V,U,e\) vanishes. Consequently
\[
   (V\times U)P(e,R(t))
   =(e\times U)P(V,R(t))+(V\times e)P(U,R(t)).
\]
The nonzero cross product \(V\times U\) is divisible by \(B\),
[giving](Dec30HAPlane.lean) \(B\ll\|V\|\sqrt B\) and hence (1).

**[Common hit](Dec30HANormHeight.lean).** If \(X\) works at coprime
\(q=gB\) and \(r=aB'\), then
\[
                     qg\,ra\ll (1+\|X\|)^2.                     \tag{2}
\]
This estimate includes hits with \(F(X)=n\). Set \(U=DX-A\ne0\).
The [chord formula](Dec30HADirection.lean) gives
\[
    DR(t)-E(t)A=w(t)(Dt\,b-e),\qquad (w(t),B)=1 .
\]
Taking the cross product with \(U\) modulo \(B\) shows that
\(e\times U\equiv Dt(b\times U)\bmod B\). For each coordinate \(j\)
define
\[
 Q_j(U)=(e\times U)_j^2-\delta D^2(b\times U)_j^2 .
\]
It is divisible by \(B\). Since \(g\mid U\) it is divisible by \(g^2\),
so \(qg\mid Q_j(U)\). Also \(ra\mid Q_j(U)\). The two divisors are
coprime and [at least one coordinate gives a positive value](Dec30HANorm.lean)
because \(e,b\) are independent and \(\delta<0\).
Now \(Q_j(U)\ll\|U\|^2\ll(1+\|X\|)^2\), proving (2).

## Using the grid

Use the [finite grid](Dec30HAGrid.md) with a different denominator
prime of row \(i\) at each corner in block \(i\). At each cell or
touching pair, [the block for \(i\)](Dec30HAPoleGrid.lean) is exactly
the supported part for row \(i\). Uniformly in \(K=2^L\), one has
\[
                     q\asymp K^m,\quad B\asymp K,\quad g\asymp K^{m-1}.
\]
Hence (1) forces two distinct hits at an edge to have combined size
\(\gg K^{m+1/2}\). By (2) a common hit at coprime cell moduli has
\(1+\|X\|\gg K^{2m-1}\). Both estimates
[apply uniformly](Dec30HAGridScale.lean) to the finite collection of
rows. Thus for sufficiently small fixed \(c>0\), hits satisfying
\(1+\|X\|<cK^{m+1/2}\) are [unique at each edge for each row](Dec30HAGridCollision.lean),
and cannot collide across two coprime cells for one row.
The crossing theorem forces a cell with no such hit in any row.
[Choosing the least \(L\)](Dec30HAGridSharp.lean) with \(K^m\ge Wr\)
gives \(r\le q\le 2^mWr\) and the asserted lower bound.

All linked new Lean proofs were checked using only propext,
Classical.choice and Quot.sound.
