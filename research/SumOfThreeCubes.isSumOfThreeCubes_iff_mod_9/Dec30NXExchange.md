# Small displacements at the unit cube classes

Let \(\rho=(3+\sqrt5)/2\). For every integer \(n\equiv\pm1\bmod9\)
there are arbitrarily large positive integers \(H\) and integers
\(x,c,j\) with \(nc>0,\ j>0\) and
\[
 3c(H^2-4j)=4(n-x^3)-c^3,\qquad H^2-4j\equiv c^2\pmod4.
\]
In the following three bounds one may take absolute constants.
\[
 \begin{split}
  j&\ll H^{(\rho+3)/(8\rho+9)},\\
  |c|&\ll H^{(2\rho+3)/(8\rho+9)},\\
  |x^3+y^3+z^3-n|=3|c|j&\ll H^{(3\rho+6)/(8\rho+9)} .
 \end{split}
\]
Here \(y+z=c,\ y-z=H\) and \(x^3+y^3+z^3=n+3cj\).
The exponents start with \(0.187616,0.275046,0.462662\), respectively.

[Theorem unit_rows](Dec30NXNearUnit.lean) states this in logarithmic
form, with \(9\mid n^2-1\) and additive constants \(72,75,147\)
after multiplication by the common denominator \(8\rho+9\).
It also proves that \((H-1)^2<H^2-4j<H^2\). The rows approximate
a square and miss it. The original existence question for all
allowed residue classes remains open.

## Choosing an adjacent pair

First suppose \(n>0\). Use the [backwards exchange](Dec29ICN.md)
with integer coefficients \(p=8n,\ h=32n^3\). Choose a positive
pair \(t,u\) and integral trace \(R\) with
\[
 (t,u)=1,\quad u\mid t^3+8n,\quad t\mid u^3+256n^4,\quad
 32n^3t^3+u^3+256n^4=tuR .
\]
One can arrange \(t>8n\) arbitrarily large and
\(t\equiv n,\ u\equiv0,\ R\equiv1\bmod3\).
Indeed the residue state at depth \(m\) is
\((pt,phu,pR)\) modulo three. It has period dividing 24,
and equals \((-1,0,-n)\) at depth 2 when \(n\equiv1\bmod3\)
or depth 3 when \(n\equiv-1\bmod3\).
Use positive terminal signs in the backwards exchange.

Set \(uB=t^3+8n\). This gives one extra exchange, with the coefficient
\(2/n\) permitted at the level of divisibilities by clearing \(n\).
Specifically \(t\mid nB^3+2\) because
\(u^3(nB^3+2)\equiv n(8n)^3-512n^4=0\bmod t\).
Also
\[
 32n^3 B=tR-u^2,
\]
so \(3\nmid B\). One has \((t,8n)=(B,t)=1\) and \(B\) odd.
The growth bound of the exchange gives
\[
        B>t^2,\qquad \rho\log t\le \log B+2 .
\]
The Lean modules are [Positive](Dec30NXPositive.lean),
[AtThree](Dec30NXAtThree.lean) and [Exchange](Dec30NXExchange.lean).

## A negative cofactor

With the [fractional coefficient](Dec30NXFraction.md), allow \(g=-1\)
and require \(B^3v-3at=2\). Here \(3a\) is an integer. Put
\[
   9w=t^3-n,\quad tr=9B^3w-2,\quad BH=r(2wr^2-t),
   \qquad v=9w,\quad r=3a .
\]
The first two divisibilities follow from \(n\equiv\pm1\bmod9\),
the residue of \(t\) modulo three and \(t\mid nB^3+2\).
The third follows from
\[
      9t^2(2wr^2-t)\equiv72w-9t^3=-t^3-8n\pmod B
\]
and \((B,3t)=1\). Now take
\[
              x=t-3wr^2,\quad c=9B^2w,\quad j=3Bw .
\]
The parity \(H\equiv c\bmod2\) follows by multiplying by \(B\)
and substituting for \(rt\). Direct expansion gives the row and the
claimed cubic identity. See [Carry](Dec30NXCarry.lean).

Finally \(t^3\le12w,\ B^3t^2\le2r,\ t\le wr^2\), whence
\(96H\ge B^8t^9\). The upper bounds
\(3j\le Bt^3,\ c\le B^2t^3\) together with the logarithmic bound for
\(B\) give all three exponents.
For negative \(n\), negate \(x,c\) and interchange the roles of
\(y,z\) while negating them to keep \(H>0\).
See [Floor](Dec30NXFloor.lean), [Slope](Dec30NXSlope.lean)
and [NearUnit](Dec30NXNearUnit.lean).

These files use Lean 4.33.1 and namespace ThreeCubesResearch.NX.Exchange.
The printed axiom dependencies are propext, Classical.choice and Quot.sound.
