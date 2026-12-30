# Rigidity of exact specializations on the toric cubic

This concerns the [primitive local construction](Dec30NXLocal.md) for
the cubic \(A+B+C=n,\ ABC=D^3\). All the theorems below are checked
in Lean 4.33.1, in namespace `ThreeCubesResearch.NX`. The dependency
reports list only `propext`, `Classical.choice`, `Quot.sound`
or subsets of these.

## Polynomial families

Suppose \(A,B,C,D\in\mathbb Q[t]\), \(ABC=D^3\), and
\[
             \deg(A+B+C)<m=\max(\deg A,\deg B,\deg C),\qquad m>0.
\]
If infinitely many integer \(t\) give rational cubes for all three
of \(AB^2,BC^2,CA^2\), then
\[
                    A=uP^3,\qquad B=uQ^3,\qquad C=uR^3
\]
for polynomials \(u,P,Q,R\in\mathbb Q[t]\).
See [`RigidCube.proportional`](Dec30NXWRelative.lean).
In particular this applies if the ratio of any two nonzero entries
is a rational cube, with all three nonzero, at infinitely many inputs.

If infinitely many inputs give three rational cubes whose integral
linear combinations include \(1\), each of \(A,B,C\) is itself
a polynomial cube. The same holds when the cube roots at these inputs
are primitive integer triples.
See [`primitive_rigid` and `exact_rigid`](Dec30NXWRigidity.lean).

The argument works as follows.

1. [Two highest terms cancel](Dec30NXWPair.lean). Three nonzero
   leading coefficients of degree \(m\) summing to zero and with
   cubical product would contradict the exponent-three instance of
   Fermat's last theorem through [the discriminant test](Dec30NXTorSquare.lean).
   Rotate the entries to put \(A,B\) at the highest degree.
2. \(K=AB^2\) has degree \(3m\) and leading term a cube. Successively
   [correct the leading coefficient](Dec30NXWApprox.lean) of the
   residual \(K-S^3\) to make its degree less than \(2m\).
   Integer arguments give values of \(S\) with a bounded common
   denominator. Rational cube roots of \(K(t)\) at these arguments
   also have a [bounded common denominator](Dec30NXWClear.lean).
   If \(K\ne S^3\), the absolute value of \(S^2/(K-S^3)\) tends to
   infinity in both directions. At cube values the difference of
   the two roots is either zero or uniformly separated from zero.
   Factoring the difference of cubes now gives a uniform bound for
   this quotient off the poles, a contradiction.
   See [`rigidity`](Dec30NXWRigid.lean).
3. \(K=S^3\) implies \(CB^2\) is a polynomial cube because
   \(K\cdot CB^2=(BD)^3\) and the polynomial ring is integrally closed.
   [Normalize the three roots](Dec30NXWNormalize.lean) by their common
   divisor to obtain \(P,Q,R\) and the common polynomial factor.
   An integral linear combination equal to one bounds the absolute
   value of \(u(t)\) by a fixed positive integer after denominators
   are cleared. Thus \(u\) is [constant](Dec30NXWCommon.lean)
   under the stronger hypotheses, and one specialization suffices to
   show this constant is a cube.

## The degree forty-two family

Take \(V=t^2-t+1\) and the [integer polynomials](Dec30NXFortyTwo.lean)
\(F,G\) with
\[
          A=t^3 VF^2,\quad B=G^2,\quad C=-V^2FG,
          \qquad A+B+C=243t.
\]
For an integer \(t\), a nonzero rational rescaling of all three entries
to rational cubes exists **if and only if** \(t=0\) or \(t=1\).
This result covers every choice of the common scale. It only concerns
the initial family, before additional conic moves.
See [`Cubic42.scale_iff`](Dec30NXZExact.lean).

Here are the details of the explicit bound. Set \(X=V^2 F\),
\(Y=G,\ W=XY,\ K=XY^2\). A common scaling of just \(B,C\) to cubes
implies \(K\) is an integer cube. Write \(K=z^3\). Then \(X^2Y=r^3\)
with \(zr=W\), since \(K\cdot X^2Y=W^3\).
Put \(N=19683,\ x=N(z-r)\). The exact equation is
\[
                  x^3+3N^2W x=N^3W(Y-X).
\]
Use the degree-18 [polynomial approximation](Dec30NXZValue.lean)
\(T\) to \(x\) given by the polynomial part at infinity of
\(N((XY^2)^{1/3}-(X^2Y)^{1/3})\), taking leading coefficient one
for the two roots. The verification uses the explicit coefficients
and the resulting identities. We have \(T\equiv4\bmod 27\), hence
\(|T-x|\ge4\). The [residual](Dec30NXZR.lean)
\[
      R=T^3+N^2 W(3T-N(Y-X))=(T-x)(T^2+Tx+x^2+3N^2W)
\]
has degree 41. For \(|t|\ge56\), the [two inequalities](Dec30NXZEstimate.lean)
\[
                         -12N^2W<R<12N^2W
\]
follow from [positive Horner tails](Dec30NXZHorner.lean) at 56 for
both signs of \(t\). These imply \(W>0\), contradicting the
[factorization](Dec30NXZBound.lean) because \(T^2+Tx+x^2\ge0\).
For the remaining 111 integers the [kernel sieve](Dec30NXZIff.lean)
tests \(K^{(p-1)/3}\equiv0,1\bmod p\) at \(p=73,151,97,13\).
Both surviving inputs have common scale \(1/81\), giving the triples
of cube roots \((0,9,-9)\) and \((1,1,1)\).

This explains how the initial family can realize strong simultaneous
local congruences despite having just two exact integer parameters.
The integral existence problem at general levels remains open.
