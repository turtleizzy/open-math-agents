# Two fixed-level searches on the rotating conic

Fix a noncube integer \(n\). Use (1) of
[the rotating conic](Dec26RSRotation.md) and put
\[
 P=n-u^3,\quad p=Pw,\quad F=u^6-20nu^3-8n^2,\quad K=u(4n-u^3).
\]
Thus \(p^2=mP,\ m=x+y,\ v=x-y\). We write \(R,V\) for the sum and
difference of the initial pair. Its rotation by
\(\tau=\alpha+J\beta\), \(J^2=-3,\ \alpha^2+3\beta^2=1\), must give
the exact output
\[
                 m=\alpha R-3\beta V,\qquad v=\beta R+\alpha V.
\]
The final entries \(x,y,z\) are integral. In the main calculations
we also suppose \(R,V\) integral, so \(u,p,T\) are integers by the
[monic argument](Dec26Line.md). Write \(w=A/B\) in lowest terms,
\(B>0,\ A\ne0\).

* For **each fixed rational rotation** with \(\beta\ne0\), a bound
  on \(|A|\) alone gives an effective finite search. The denominator
  \(B\) is unrestricted on input. This remains true allowing rational
  \(R,V\).
* For odd \(n\) of three-adic valuation one and integral \(R,V\),
  one can leave the angle entirely free and search at each prescribed
  \(u\) by a divisibility, two congruences and a two-square bound below.
  For fixed \(w\), the integer \(T\) has size \(O_{n,w}((1+|u|)^5)\)
  whereas the square congruence has modulus of order \(|u|^6\).
  In particular, for large \(|u|\) each admissible root class gives
  at most one candidate before testing the final square.

These are exact searches on the specified chart. Neither supplies an
effective bound for \(u\) when both the angle and the scale vary.
[Lean checks](Dec26RSAngle.lean) cover the trace elimination, the
gap identity and its square residue. The bounds are on paper.

## Basic arithmetic

The identities to use are
\[
 \begin{aligned}
 3T^2 &=3u^4-12nu-4P(z-u),\\
 pR &=3u^2(z-u)-2P, & 4PpR&=F-9u^2T^2,\\
 pV &=T(u-z), & 4PpV&=3T(T^2+K).
 \end{aligned}                                                       \tag{1}
\]
As \(m=PA^2/B^2\), \(B^2\mid P\). Set
\[
     h=P/B^2,\qquad g=\gcd(P,p)=|h|B,\qquad t=B(z-u)/P .
\]
Then
\[
          AR=3u^2t-2B,\quad AV=-Tt,\quad
          3T^2=3u^4-12nu-4h^2B^3t.                                \tag{2}
\]
The reduced denominator of \(t\) divides \(3n^2\). Indeed it divides
\(g\) and \(3u^2\), and \(g\mid n-u^3\). Also \(p\mid 2PT\) by
(1), hence \(A\mid 2T\). Finally \(A\mid 2F\), since \(A\mid p\)
and \(A\mid 2T\) in the second row of (1).
In particular for fixed \(u\) there are finitely many possible
\(A,B\), since \(F\ne0\) by the irrational roots of
\(X^2-20X-8\).

## 1. Fixed angle and only a bound on the numerator

Choose integers \(a,b,D\) with \(\alpha=a/D,\ \beta=b/D,\ D>0\).
Here \(b\ne0\), and \(a=0\) is impossible over \(\mathbb Q\).
The exact trace condition can be written in two ways
\[
 \begin{aligned}
    4Dp^3&=a(F-9u^2T^2)-9bT(T^2+K),\\
    (3au^2+3bT)t&=2aB+DhA^3 .
 \end{aligned}                                                       \tag{3}
\]
Write \(U=|u|\). For
\[
                     U\ge (10^5 D^2 n^2)^2
\]
we claim
\[
     0< B|t|\le D^{2/3}A^2,\qquad B\le3n^2D^{2/3}A^2.                \tag{4}
\]
In fact \(t=0\) would give \(T^2=u^4-4nu\), impossible by the gap
between \(u^4\) and its neighboring squares at this size. Thus
\(|t|\ge1/(3n^2)\). From (2), \(B\le\sqrt{|P|}\) and
\(|P|\ge U^3/2\),
\[
    T^2\ge\frac{4|P|^{3/2}}{9n^2}-3U^4\ge10^4D^2 U^4.
\]
Using \(|F|\le13U^6,\ |K|\le3U^4\), the terms other than the
leading \(T^3\) on the right of (3) have total magnitude less
than \(5|b|\,|T|^3\). Thus \(|T|\le D^{1/3}|p|\).
Now \(P^2|t|/B\le T^2\) by (2). This proves (4).

For each \(A\) of interest, enumerate \(B,t\) from (4), with
\(3n^2t\) integral. There are \(O_n(H\log(2H))\) choices for
\(H=D^{2/3}A^2\), by summation over \(B\). Eliminate \(T\) using
\[
 (2aB+DhA^3-3au^2t)^2=
               3 b^2 t^2(3u^4-12nu-4h^2 B^3t),\qquad h=(n-u^3)/B^2.
                                                                    \tag{5}
\]
This polynomial in \(u\), after moving the right side to the left,
has degree at most six and **nonzero** coefficient
\(6aDt A^3/B^2\) at degree five. Enumerate its integer roots and recover
\(T\) by the second equation in (3). For smaller \(U\) simply enumerate
\(B^2\mid P\) and take the integer roots of the first cubic of (3).
In every case check (1), \(m=p^2/P\), the rotation and the required
integral half sums. The norm identity of the conic proves sufficiency.

For a rational initial pair the inverse rotation gives \(DR,DV\)
integral. Apply the argument to the level \(D^3n\), scaling the triple
by \(D\), using \(u'=Du,\ T'=D^2T,\ p'=D^2p\). The new
\(w'=w/D\) has reduced numerator dividing the old numerator. The
monic argument gives integral \(u',T',p'\). Every original triple
is thus recovered in the finite search by testing divisibility by \(D\)
of the final entries before scaling back.

For example the [fixed-angle family](Dec26RSRotationExact.md)
has \(w=1/(Ls)\). At each individual level the search here is finite
for **every** fixed rotation on that scale-numerator branch, even
without the restriction \(z=u\).

## 2. No angle bound at odd levels divisible by three once

Use integral \(R,V\) again. For each trial \(u,A,B\), it suffices to
test integrality of (1), \(m=p^2/P\) and the square
\[
                         3v^2=R^2+3V^2-m^2                         \tag{6}
\]
with \(m,v\) of equal parity. This allows every rational norm-one
rotation, since the two Eisenstein numbers of equal norm give the
angle by division. Impose equal parity also on \(R,V\) if the initial
pair itself must be integral.

Here \(u\) is even. Indeed an odd \(u\) in the conic of
[the construction](Dec26RSRotation.md) would require
\(3T^2=-1\bmod8\). Also \(T\) is even, by reducing modulo four.
The parameter \(u\) is a unit at three, because \(3\nmid m\)
at these levels, and \(3\mid u\) would make \(mP\) have valuation
one. In particular \(P\) is a unit at three.

For either sign of \(v\) put
\[
  G=8PpV+9u^4T=6T^3+3u(u^3+8n)T,\qquad r=8Pp\,v-G.
\]
Choose the sign so that \(8Pp\,v\) and \(G\) have the same weak sign.
Completing the square in (6) gives
\[
 3r(8Pp\,v+G)=4F^2-64p^6+9u^2(u^3+8n)^2T^2 .                      \tag{7}
\]
We have \(r\ne0\), since \(4F^2\) has two-adic valuation eight,
the last term is divisible by \(2^{10}\), and \(64p^6\) cannot
have valuation eight. Also \(A\mid 2r\), from \(A\mid 2T\).
A larger lower bound follows from
\[
                  r^2\equiv81n^3(8P-3n)\pmod{|P|g}.                \tag{8}
\]
Indeed \(r\equiv-9u^4T\bmod |P|g\) and (1) gives
\[
  (9u^4T)^2-81n^3(8P-3n)=
        P^2\big(81(P^2-6n^2)-72u^6\big)-36PpR u^6 .
\]
The right side of the congruence (8) has three-adic valuation seven,
so (8) cannot be equality as integers. Its residue representative
has size \(O_n(|P|)\) and \(g\ge\sqrt{|P|}\). For large enough
\(|P|\), its size is below \(|P|g/2\), proving
\(|r|\ge\sqrt{|P|g/2}\). For the bounded range use \(r\ne0\).

Put \(U=1+|u|\) and \(H=\max\{|A|,\sqrt{|P|g}\}\). If
\(|T|\gg_n U^2\) with sufficiently large constant, then
\(|8Pp\,v+G|\ge|G|\gg |T|^3\). Thus (7) gives
\[
 H\ll_n |r|\ll_n U^8/|T|+(U^{12}+p^6)/|T|^3.
\]
In all cases this yields the effective bound
\[
         |T|\ll_n U^2+\frac{U^8}{H}
                       +\frac{U^4+p^2}{H^{1/3}}.                    \tag{9}
\]

Besides \(A\mid2T\), use
\[
  T^2\equiv u^4-4nu\pmod{L},\quad
  g'=\frac{g}{\gcd(g,3u^2)},\quad
  L=\frac{|P|g'}{\gcd(|P|g',3)} .                                   \tag{10}
\]
Indeed \(g'\mid z-u\) by (1). The number of roots is
\(O_n(2^{\omega(|P|)})\), where \(\omega\) counts distinct prime
factors. To see this, \(\gcd(P,u^4-4nu)=\gcd(P,3nu)\) divides
\(3n^2\), and \(L\mid P^2\). The gcd of the right side with \(L\)
is therefore bounded in divisibility by \(9n^4\). For a unit square
there are at most two roots modulo an odd prime power and at most
four at two. A common prime-power factor of bounded valuation only
costs a bounded multiplier, by removing its square part before solving.

For fixed \(w\), \(g=|P|/B\), so \(H\gg_w U^3\),
\(p=O_{n,w}(U^3)\) and \(L\gg_{n,w} U^6\) for large \(U\).
This proves the uniqueness per class announced above. Neither
the size estimate nor the root count forces any class to give an
actual square (6).
