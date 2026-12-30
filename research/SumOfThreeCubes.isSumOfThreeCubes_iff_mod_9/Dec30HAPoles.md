# Exact height obstructions for the quadratic lift

Use the [quadratic lift](Dec29QuadLift.md) of a rational anchor
\(A/D\) at nonzero level \(n\), with the hypotheses of that construction.
Write \(M(q)\) for the smallest maximum norm of any
[hit](Dec30HAGrid.md) at \(q\). In particular these results allow every
change of representatives preserving the congruences. Constants may
depend on the anchors.

**One row.** At every prime \(p\mid D\), and for each positive \(e\),
there exists
\[
             e\le j\le\lceil 3e/2\rceil,\qquad
             M(p^j)\gg p^{3j/2}.
\]
This is [Anchor.power_sharp](Dec30HAPower.lean). If \(D\) has two
distinct prime divisors, [Anchor.poles_sharp](Dec30HAPoleSharp.lean)
gives \(H\) such that for every integer \(r\ge2\) there is a
\(q\in[r,Hr]\), supported on the denominator primes, with
\(M(q)\gg q^{3/2}\). These bounds match the upper bound on this
support.

**Several rows.** Suppose \(m\ge2\) and the first \(m\) anchors in
a sequence with pairwise coprime denominators each have two distinct
denominator primes available. Then for all sufficiently large \(r\)
there is a \(q\in[r,Hr]\) with
\[
                 \min_{i<m} M_i(q)\gg q^{1+1/(2m)}.
\]
This is [two_poles](Dec30HATwinSharp.lean). The
[previous grid construction](Dec30HASharp.md) used \(2^m\) primes
at each anchor. A different use of the same grid makes two sufficient.

These are restrictions on this particular choice of local points.
They do not exclude an integral triple or a critical row built from
other local data.

## One row and the two conjugate evaluations

Put \(P(X,Y)=\sum X_iY_i^2,\ F(X)=P(X,X)\). Write \(R(t)/E(t)\)
for the moving chord point in the original lift, and put
\(\delta=1-D^2<0\). The [two affine forms](Dec30HAProbe.lean)
\(u(X),v(X)\) are obtained by reducing
\[
     P(X,R(t))-nE(t)^2\equiv u(X)+t v(X)\pmod{t^2-\delta}.
\]
Call their pair \(Z(X)\) and put \(N(u,v)=u^2-\delta v^2\).
Write \(q=gB\), where \(B\) is the part supported on the primes of \(D\).
For every hit \(X\),
\[
         B^2\mid N(Z(X)),\qquad
         B>1\ \Longrightarrow\ 0<N(Z(X))\ll (1+\|X\|)^2.           \tag{1}
\]

For [divisibility](Dec30HAProbeDiv.lean), choose the parameter from the
lift at \(q^2\), so \(B^2\mid t^2-\delta\) and \(D\mid t-1\).
Compatibility gives \(E(t)X\equiv R(t)\bmod B\).
Both triples solve the same cubic congruence modulo \(B^2\), hence
\(B^2\mid3E(t)(P(X,R(t))-nE(t)^2)\) by first-order expansion.
Since \(3E(t)\) is a unit, multiply the resulting congruence by
\(u(X)-t v(X)\) to obtain the norm divisibility.

For [nonvanishing](Dec30HAProbeUnit.lean), choose a prime \(p\mid B\).
Then \(p\mid D\) and \(E(1)X\equiv R(1)\bmod p\). If \(Z(X)=0\),
the two evaluations at \(1,-1\) give
\[
              P(R(1),R(\pm1))\equiv n E(1)E(\pm1)^2\bmod p .
\]
But the difference between the two residuals is
\[
                   -36 n A_0^6 M^3\bmod D ,
       \qquad M=P(A,(A_1^2,-A_0^2,0)),
\]
a unit by [diff_unit](Dec30HAConjugate.lean). This is impossible.
The [upper bound](Dec30HAProbeSize.lean) follows from linearity.

If \(X,Y\) are hits at the same \(q\), write \(Y-X=qV\).
Then \(q\mid3P(V,X)\), so \(B\mid P(V,R(t))\).
The norm of the linear part of \(Z\) applied to \(V\) is
divisible by \(B\). It is positive when \(Z(X)\ne Z(Y)\), hence
\[
            Z(X)\ne Z(Y)\quad\Longrightarrow\quad
                 q^2 B\ll(\|X\|+\|Y\|)^2.                       \tag{2}
\]
This [projected separation](Dec30HAProbeGap.lean) works for arbitrary
ambient hits. In particular it still applies when \(g=1\).

Suppose every power \(p^j\) in the stated range has a hit of size
less than \(c p^{3j/2}\) for sufficiently small \(c\).
The hits at successive powers agree in their two readings by (2)
and descent. Their common norm is divisible by \(p^{2\lceil3e/2\rceil}\).
The first hit makes the norm too small by (1). Here the additive
constant in (1) can be absorbed since \(p\nmid n\) excludes the
zero triple.

With two pole primes one can instead
[move between the two powers](Dec30HAPoleBlock.lean) at the ends
of a one-dimensional grid with scale \(K=2^L\).
Every modulus and neighboring common divisor has size \(\asymp K\).
If all moduli have hits of size \(<c K^{3/2}\), their readings are
again constant by (2). The endpoint moduli are coprime, giving a
positive common norm \(\gg K^4\), contradicting (1).

## Several rows and variation in another block

Use the [grid](Dec30HAGrid.md) with a
[cyclic assignment](Dec30HATwin.lean) of coordinates to blocks.
For row \(j\), take one of its two primes at corners containing
\(j-1\bmod m\), the other at all remaining corners. The basic
size bounds for each block and each edge persist. Opposite faces
in coordinate \(i\) now give coprime values of the block for
\(j=i+1\bmod m\). That block is coprime to the denominator of
row \(i\).

For small hits the usual [separation bound](Dec30HASeparation.lean)
at each edge forces equality of the whole triples in each color,
since \(q\asymp K^m,\ B\asymp K,\ g\asymp K^{m-1}\).
The [crossing lemma](Dec30HAGridCover.lean) supplies a common hit
of some row \(i\) on opposite faces in its coordinate. Keep the
whole first modulus \(q=gB\), and descend the second hit to the
block \(d\) for \(j=i+1\bmod m\). Then \(d\asymp K\) and
\((d,qD_i)=1\). Thus [the common hit estimate](Dec30HANormHeight.lean)
gives
\[
              K^{2m+1}\ll qg d^2\ll (1+\|X\|)^2.
\]
This is the [required contradiction](Dec30HATwinScale.lean) at
sufficiently small fixed \(c\), for all large \(K\).

The new Lean modules print only propext, Classical.choice and
Quot.sound as axioms.
