# Four chords and three integral cubes

[Dec27FourChords.lean](Dec27FourChords.lean) proves the interpolation identity.
[Dec27FourIntegral.lean](Dec27FourIntegral.lean) proves the rational integrality lemma.
[Dec27FourLevel.lean](Dec27FourLevel.lean) combines them with the definition in Formal Conjectures.

## Interpolation

Write \(S=x+y,\ V=x-y\) on \(x^3+y^3=D\), with \(D\in\mathbb Q^\times\).
Let \(L_1,\ldots,L_4\) be affine rational functions. Suppose that at five
distinct rational values of \(S\), some pair \(i\ne j\) satisfies

\[
 L_i(S)=-L_j(S),\qquad S^3+3S L_i(S)^2=4D.
\]

The pair can vary. One source is the chord law on the smooth cubic with the
rational flex at infinity as origin. The four lines can pass through

\[
 (P,Q,-P-Q),\quad(-P,R,P-R),\quad(-Q,-R,Q+R),\quad
 (P+Q,R-P,-Q-R).
\]

Here negation exchanges \(x,y\). For this recipe check that the lines are
graphs in \(S\) and that five of the six shared abscissae are distinct.
Lean uses just the incidence tests, so the group-law interpretation is optional.

Let \(e_i\) be elementary symmetric functions of the four values and
\(v=-\sum L_i'/2\). At each incidence, \(e_3=-L_i^2 e_1\). Thus
\(3S e_3+(4D-S^3)e_1\) vanishes identically by the degree-four bound.
Evaluation at zero gives \(e_1(0)=0\). Cancelling the polynomial \(S\)
now gives identities even at zero,

\[
 e_1=-2vS,\qquad 3e_3=2v(4D-S^3).
\]

Put \(U_i=(L_i+vS)/2\). Expansion gives

\[
 \sum U_i=vS,\qquad \sum U_i^3=vD+v(v^2-1)S^3/4.
\]

Omitting \(U_1\), the sum and the sum of cubes are

\[
 T=(vS-L_1)/2,\qquad n=T^3-v(S^3+3S L_1^2-4D)/4.
\]

In particular, the level depends on just the first line, the scale, \(S\)
and \(D\). If \(n\) is integral, the remaining criterion for integral outputs
is that \(T\) and \(U_2^2+U_3^2+U_4^2\) be integers.

Indeed, for three rationals with integral power sums \(s,t,n\) of orders
one, two and three, six times each coordinate satisfies

\[
 u^3=6s u^2-18(s^2-t)u+36(s^3-3st+2n).
\]

The monic equation forces \(u\in\mathbb Z\) by clearing denominators.
Then \(6\mid u^3\) forces \(6\mid u\). No coprimality of the three
coordinates is required.

## Arithmetic example

At \(D=91\), take
\[
 L_1=(4S-31)/3,\quad L_2=13-2S,\quad
 L_3=26-25S/7,\quad L_4=(53S-86)/3.
\]
The five values \(7/37,1,39/19,4,7\) work with pairs
\((3,4),(2,4),(1,4),(1,2),(1,3)\), respectively. Here \(v=-47/7\).
For \(S=7+42j\) the outputs are
\((-24-113j,-24-183j,-23-216j,24+230j)\).
At \(j=1\) the last three cubes sum to \(-6134598\).
This example illustrates the test. Selecting data for a prescribed level
is still open.

[The Cayley construction](Dec27Cayley.md) replaces the incidences by an
explicit polynomial parametrization of a constant third symmetric function.
