# Sublinear levels in any prescribed triple of residue classes

For any positive integer \(M\) and integer residues \(x,y,z\), there are
positive integers \(C,G\) such that for every \(H>0\) there are integer
triples \(X,W,Z\) in those classes with

\[
\begin{aligned}
  &s=X+W,\qquad Z=R-3s,\qquad H\le R,\qquad 100R\le s,\\
  &3.3s<X<3.5s,\qquad -2.5s<W<-2.3s,\\
  &m=X^3+W^3+Z^3,\qquad 4m=4R^3-Cs,\qquad m^6\le Gs^5 .
\end{aligned}
\]

One triple can be taken with \(m<-H\), another with \(m\ge H\).
In particular all three coordinates and all three pair sums grow at
comparable rates while the level is sublinear in their size. For every
admissible target \(n\), the classes can be chosen so both levels are
congruent to \(n\) modulo \(M\).

These are the statements of
[NearUniversal.prescribed and all_moduli](Dec26GUNearUniversal.lean)
in namespace ThreeCubesResearch.GUNear. All Lean files in this argument
were checked with the pinned Lean version. The theorems use only
propext, Classical.choice and Quot.sound.

## Two operations

Write \(D=X-W\), and set

\[
\begin{aligned}
 Q&=3D^2-107s^2+108sR-36R^2,\quad 4m=sQ+4R^3,\\
 Y&=107s-54R,\quad 107Q=321D^2-Y^2-936R^2,\\
 E&=D-6s+3R,\quad L=s+15E-3R,\quad J=s+21E+3R,\\
 Q&=LJ-312E^2 .
\end{aligned}
\]

Choose \(s,D,R\) in the classes \(x+y,x-y,z+3(x+y)\) modulo \(2M\)
in the intervals \(M[1000,1002),M[3200,3202),M[1000,1002)\)
respectively. They give \(C=-Q>0\), \(Y>0\), \(0<L\le10E\).
With \(t=2Mk\) the operation

\[
 (L,E,J)\longmapsto(L,E+Lt,J+624Et+312Lt^2)
\]

preserves \(Q\) and these classes. The increment in \(R\) is
\((104E-L)t+52Lt^2\). Then choose a Pell unit
\(1+107a+v\sqrt{321}\) with \(a,v>0\) both divisible by \(2M\).
Multiplying \(Y+D\sqrt{321}\) by this unit and keeping \(R\) fixed
also preserves \(Q\) and the classes. The increment in \(s\) for the
second operation is \(aY+3vD\) using the new \(Y,D\).
See [NearMotion](Dec26GUNearMotion.lean), [NearSeed](Dec26GUNearSeed.lean)
and [NearPell](Dec26GUNearPell.lean).

## Crossing a prescribed level

After both operations \(R=f(k)\), \(s=g(k)\) are quadratics with
nonnegative coefficients and positive leading terms. Only \(g\) depends
on the unit. For either threshold \(i=\pm4H\), choose the unit large
enough to have \(F(K)<i\) at \(K=200C+H\), where
\(F(k)=4f(k)^3-Cg(k)\). Take the first subsequent \(k+1\) with
\(F(k+1)\ge i\). The increase is bounded above by
\(4(f(k+1)^3-f(k)^3)\le4\cdot144 f(1)^3 k^5\).
Also \(2f(k)^3\le Cg(k)\), giving \(k^6\le Cg(k)\) and
\(400f(k)\le g(k)\). Since \(f(k+1)\le4f(k)\), both neighboring
points satisfy the shape bounds, and both satisfy the power bound with

\[
 G=(144 f(1)^3+1)^6 C^5.
\]

Use \(k\) for the negative threshold and \(k+1\) for the positive one.
See [NearQuad](Dec26GUNearQuad.lean) and [NearBound](Dec26GUNearBound.lean).
The sector follows from \(Q=-C\), \(C\le R\) and \(100R\le s\).

## Outstanding issue

A crossing of adjacent integer arguments need not hit a particular level.
The construction has \(C\) of order \(M^2\) and \(f(1)\) of order \(M^3\).
Consequently the displayed bound does not force equality with \(n\) by
spacing modulo \(M\). The conclusion concerns varying levels.
