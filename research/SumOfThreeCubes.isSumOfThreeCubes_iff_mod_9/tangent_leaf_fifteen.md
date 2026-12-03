# The first affine tangent-plane move from denominator five can require 1441

On $X_{15}:x^3+y^3+z^3=15$, fix $P=(-29,-29,37)/5$. Define an affine move to mean replacing a rational affine point by a distinct rational affine point lying on a common rational tangent plane to the projective cubic. The smallest denominator after one such move from $P$ is **1441**, attained at $(2639,4466,-3970)/1441$ and its first-coordinate swap. The level itself has the integer point $I=(2,2,-1)$. Even allowing unbounded intermediate denominators, no two affine moves connect $P$ to this particular $I$. This example tests descent from an arbitrary source. Because $I$ already exists, $P$ is not a point of least denominator on the whole surface. [Lean arithmetic and finite sieve](TangentLeafFifteen.lean) · [Certified contact curve computations](tangent_leaf_fifteen.gp)

## All rational tangent planes through the source

At a finite geometric center $Y$, the tangent plane is $\sum Y_i^2 X_i=15$ in the affine chart. If the plane is defined over $\mathbf Q$, every $Y_i^2$ is rational. In the compositum of their quadratic fields, elements in different rational square classes belong to different simultaneous sign eigenspaces. Since $\sum Y_i^3=15$ is rational, the nonrational contributions must cancel within each square class. With only three coordinates and a nonzero rational sum, this would leave just one rational cube equal to 15. Thus every finite center is rational. At a center at infinity, normalize one nonzero coordinate to 1. The same argument with $1+y^3+z^3=0$ and rational $y^2,z^2$ forces $y,z$ rational. The boundary then has only its three rational flexes by Fermat's theorem in exponent three. Their tangent planes $x+y=0$, $x+z=0$, $y+z=0$ all miss $P$ and $I$. This treats planes defined over the rationals even if their initial geometric tangency was not assumed rational.

For a symmetric source proportional to $(a,a,b)$ write $N=2a^3+b^3$. Scale a candidate finite center to coordinates $(u,v,w)$ on $X_N$. The incidence equations become
\[
 u^3+v^3+w^3=N,\qquad a(u^2+v^2)+bw^2=N .
\]
Taking $s=u+v$ projects them to a plane cubic
\[
 -a s^3-3bsw^2+3Ns+2aw^3-2aN=0 .
\]
Conversely, a rational affine point $(s,w)$ lifts exactly when $2(N-bw^2)/a-s^2$ is a rational square, in which case it is $(u-v)^2$. Thus this calculation gives a sufficient test for rigid sources wherever the contact quotient has trivial Mordell–Weil group. It uses the coordinate symmetry of the given source. [General contact quartic](tangent_contact_descent.md)

For $P$ take $(a,b)=(29,-37)$; the scale from $X_{15}$ to $X_N$ is $-5$. The contact quotient is smooth and has the rational point $(58,-37)$. Its Jacobian has minimal model $[1,-1,1,-12994805,243880519897]$. PARI returns rank upper bound zero by algebraic two-descent and verifies that the rational torsion is trivial. The only number field in that descent has discriminant $-6075$ and its class group and units pass unconditional certification. A smooth plane cubic with a rational point is isomorphic to its Jacobian upon choosing that point as origin. Thus the indicated point is the only rational point on this quotient. It lifts only to $(29,29,-37)$, since the sum and sum of squares force $u=v=29$. Consequently $T_P$ is the only rational tangent plane through $P$. The identical computation for $I$ with $(a,b)=(2,-1)$ gives the unique point $(4,-1)$ on its contact quotient, whose Jacobian has model $[1,-1,1,-380,21547]$, again with certified rank upper bound zero and torsion order one. No analytic rank, lower-bound parity adjustment or finiteness of a Tate–Shafarevich group is required. These rank calculations are external to Lean. [Replay both computations](tangent_leaf_fifteen.gp) · [PARI two-descent documentation](https://pari.math.u-bordeaux.fr/dochtml/html/Elliptic_curves.html#ellrank)

## All endpoints below the barrier

The plane $T_P$ is $841(x+y)+1369z=375$. Putting $s=x+y$, the surface identity gives $4(15-z^3)=s^3+3s(x-y)^2$. Eliminating $s^3$ gives
\[
 3(375-1369z)841^2(x-y)^2
   =15(5z-37)^2(497155z+1735411).
\]
If $5z=37$ the original equations give $x=y=-29/5$. Otherwise comparing signs gives $-4\le z\le1$. In particular $|s|<7$. This compact interval for the third coordinate is independent of the denominator.

Write any putative endpoint as $(X,Y,Z)/e$ with $1\le e\le1441$. The tangent equation implies $Z\equiv512e\bmod841$. In the allowed interval the possible values are
\[
 Z=-4e+(516e\bmod841)+841i,\qquad 0\le i<10.
\]
Calculate $S=(375e-1369Z)/841$ and require $3S[4(15e^3-Z^3)-S^3]$ to be a square, necessarily $(3S(X-Y))^2$. For $S=0$ require $Z^3=15e^3$ instead. The kernel-checked finite sieve retains only $(e,Z)=(1441,-3970)$ away from $P$. At this value $S=7105$ and $|X-Y|=1827$. The displayed output triples are primitive and satisfy all equations. This proves the exact minimum.

A two-step affine route to $I$ would have its intermediate on $T_P$ and on $T_I:4(x+y)+z=15$. Their simultaneous solution gives $x+y=448/103$, $z=-247/103$ and $(103(x-y))^2=26730$. The last integer has odd 2-adic valuation. The rational point $[1:-1:0:0]$ does lie on the projective intersection and could serve as a bridge if intermediate points at infinity were admitted; it has no affine denominator.

## Scaled hard levels

The same exact gap holds at the infinitely many levels $15q^3$ for primes $q>1441$ inert in $\mathbf Q(\sqrt{-99431})$. The source is $qP$, the integer representation is $qI$, and scaling preserves uniqueness of their two tangent planes. Suppose $R=(A,B,C)/e$ belongs to $qT_P$, with $e\le1441$. Then $T=R/q$ belongs to $T_P$. If $T$ has a pole at $q$, the triple $(A,B,C)$ reduces to a nonzero point of the boundary cubic with $841(A+B)+1369C=0$. The boundary factorization gives
\[
 3C\big[(37\cdot841(A-B))^2+99431(25C)^2\big]=0.
\]
Inertness therefore forces $C=0\bmod q$, then $A+B=0\bmod q$ with $A$ a unit. Since $A^3+B^3=15e^3q^3-C^3$, the quadratic factor $A^2-AB+B^2$ being a $q$-unit gives $q^3\mid A+B$. The point $T$ differs from $P$, which is $q$-integral. The real bound on $x+y$ gives $|(A+B)/q|<7e<q^2$. Hence $A+B=0$, forcing $T_z^3=15$, impossible. Thus $T$ is $q$-integral; since $q>e$, its reduced denominator divides $e$. The exact gap on $T_P$ applies and scaling the exhibited neighbor preserves its denominator 1441. The same proof excludes all new neighbors of denominator at most $B$ whenever $q>B$ and $q^2>7B$.
