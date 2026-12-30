# A denominator gives the exponent \(5/13\) in the square test

Fix \(n\ne0\) in \(\mathbb Z\). In a [row](Dec27GERows.md)
\[
  3cK=4(n-x^3)-c^3,\qquad K\equiv c^2\pmod4,\qquad c>0,
\]
a square \(K\) would give a sum of three integer cubes. Write
\(K=H^2-4j\), where \(H\) has the parity of \(c\). Thus for
\(y=(c-H)/2,\ z=(c+H)/2\),
\[
  x^3+y^3+z^3=n+3cj.
\]

**Theorem.** For every fixed nonzero signed level there is a positive
constant \(C\) such that rows exist with arbitrarily large \(H\) and
\[
                    0<|j|^{13}\le C H^5 .
\]
Either sign of \(j\) can be prescribed.

More generally, fix any integer \(M>0\) with
\(3\mid M\ \Longrightarrow\ n\bmod 9\in\{1,2,3,6,7,8\}\).
There is a single \(C>0\) such that at each \(k\ge0\) these rows exist
with arbitrarily large \(H\), either prescribed sign, and
\[
            M^k\mid j,\qquad 0<|j|^{13}\le C M^{20k}H^5 .
\]
See [quantitative and five_thirteenths](Dec30NXQuantitative.lean).
In particular, every allowed fixed precision is compatible with the
exponent \(5/13\). The factor \(M^{20k}\) is a cost of this construction.

For comparison, the earlier [quartic tower](Dec27Marked.md) has
\(|j|\asymp H^{4/9}\) and attains higher precision relative to the
height. Here \(B\) below is an independent parameter. The rows above
have nonzero displacement. For fixed precision and large \(H\),
\(4|j|<2H-1\) puts \(K\) strictly between consecutive squares.
The existence of an actual square at every admissible level remains
open.

## The fractional coefficient

Take integers \(g,B,t,a,v,P\), with \(g,B>0\), and set
\[
\begin{gathered}
 n=t^3+gv,\qquad P=B^3t^2+3ga,\qquad c=B^2v,\\
 x=t-3a^2v,\qquad BA=3a(2a^2v-t),\\
 B^2J=B^6 v^2-9a^2t^2-4g .
\end{gathered}
\]
This is the [split translation](Dec27IDSplit.md) with coefficient
\(a/B\) and cofactor \(g/B^2\). If \(B\) is odd, \(A,J\) are integral
and \(12\mid J\), then \(H=-A,\ j=J/12\) give a row when \(v>0\).
The cancellation identity is
\[
  g^2B^2J=(B^3n-Pt)(B^3n+Pt-2B^3t^3)-4g^3 .
\]
These facts are [checked in Lean](Dec30NXFraction.lean).

To see how the denominators disappear, impose
\[
 \gcd(B,6gn)=1,\qquad t^3\equiv-8n\pmod B,\qquad
 i^2\equiv-g,\quad Pt\equiv2gi\pmod{B^2}.
\]
Then \(3at\equiv2i\bmod B^2\), whence \(B^2\mid9a^2t^2+4g\).
Also
\[
 9t^2(2a^2v-t)=2v(9a^2t^2+4g)-(t^3+8n).
\]
Here \(3t\) is prime to \(B\), so \(A\) and \(J\) are integers.
See [Radical](Dec30NXRadical.lean).

## Producing the two roots

For fixed \(g>|n|\) one has \(R=27n^2-64g^3\ne0\). Put
\[
 F=s^3-3sg-n,\quad E=3s^2-g,\quad C_0=n^2+g^3,\qquad
 B=\frac{F^2+gE^2}{C_0}.
\]
For any nonzero integer \(m\), take \(s\) to be arbitrarily large
positive multiples of \(C_0(2gnRm)^2\). This makes \(B\) arbitrarily
large and \(B\equiv1\bmod 2gnRm\) because
\[
 F^2+gE^2=C_0+s\big(s^2(s^3-2n)+3g(s^3+2n)+3sg^2\big).
\]
The relation
\[
 R=-9(3n-8gs)F+\big(3s(3n-8gs)+64g^2\big)E
\]
shows that \(E\) is invertible modulo \(B\).
With \(i_0=F/E\bmod B\), one has
\(i_0^2\equiv-g\) and \(u=s-i_0\) satisfies \(u^3\equiv n\bmod B\).
Lift \(i_0\) to \(i^2\equiv-g\bmod B^2\) by a linear correction.
[Paired roots](Dec30NXOrb.lean) and [denominators](Dec30NXOrbit.lean)
need no prime supply theorem.

## Keeping the precision

For the given \(n,M\), use the [tower theorem](Dec27MarkedTower.lean)
to fix one \(g>|n|\). For each \(k\) take a seed \(b,l,d\) with
\[
       n=b^3+gl,\qquad l^2\equiv4g+9d^2b^2\pmod{12M^k}.
\]
Write \(D=36gM^k\) and impose \(B\equiv1\bmod D\).
Choose \(P\) of prescribed sign \(\sigma\in\{1,-1\}\) by
\[
 P\equiv b^2+3gd\pmod D,\qquad Pu\equiv-gi\pmod B,\qquad
 DB\le|P|<2DB .
\]
This makes \(P\) prime to \(B\). Choose \(t=-T\) by
\[
   t\equiv b\pmod D,\qquad Pt\equiv 2gi\pmod{B^2},\qquad
                  DB^2\le T<2DB^2 .
\]
The Chinese remainder theorem gives both choices.
The conditions imply \(t\equiv-2u\bmod B\) and give integers \(a,v\)
with \(a\equiv d,\ v\equiv l\bmod12M^k\). Thus \(12M^k\mid J\).
See [seed transport](Dec30NXSupport.lean), [the first interval](Dec30NXWindow.lean),
[selection](Dec30NXSelect.lean), and [the fixed coefficient](Dec30NXAmple.lean).

## Height estimates

All implied constants in these four comparisons are absolute.
\[
 g c\asymp D^3 B^8,\qquad
 g^3(-x)\asymp D^7 B^{20},\qquad
 g^4 H\asymp D^9 B^{26},\qquad
 g^2\sigma j\asymp D^5 B^{10}.
\]
Indeed \(g(-a)\asymp D^2 B^7\) and \(gv\asymp D^3 B^6\).
In the cancellation identity the first factor has sign \(\sigma\)
and magnitude of order \(D^2B^3\). The second is positive of order
\(D^3 B^9\).
[Bounds](Dec30NXBounds.lean), [Weight](Dec30NXWeight.lean),
[Coord](Dec30NXCoord.lean), [Height](Dec30NXHeight.lean), and
[near](Dec30NXNear.lean) give explicit inequalities.

Raising the last comparison to the thirteenth power cancels \(B\)
against the fifth power of the height bound.
[Power](Dec30NXPower.lean) proves the needed inequality.
All modules here use Lean 4.33.1, namespace
ThreeCubesResearch.NX.SplitShift, and the axiom checks give only
propext, Classical.choice and Quot.sound.
