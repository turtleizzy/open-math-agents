# Every pair can agree on many primes

This paper construction is a companion to
[the single common prime criterion](Dec30SCritOne.md).
It uses the rational pencil from
[Moving](Dec29FXMoving.md#choosing-a-node), the local construction
in [BAAnchor](Dec30BAAnchor.md#choosing-points-at-the-denominator-primes),
and the Lean prime count
[positive_mass](DegreeOnePrimeGrowth.lean).
It does not require the measure arguments of the criterion.

**Theorem.** For every admissible signed \(n\), there are six
compatible rows of level \(n\) such that
\[
       \max_{1\le i\le6} M_i(q)\ll q^{33/17},
           \qquad \min_{1\le i\le6} M_i(q)\ll q^{67/51} .         \tag{1}
\]
Here \(67/51=4/3-1/51\).
For **every** pair of different rows \(i,j\) there is a set
\(S_{ij}\) of primes satisfying
\[
          \sum_{\substack{\ell\le X\\\ell\in S_{ij}}}
                       \frac1\ell\gg\log\log X,\qquad
                  U_{i,\ell}=U_{j,\ell}\quad(\ell\in S_{ij}).    \tag{2}
\]
In particular there is agreement at every power of each such
prime. The sets can be taken disjoint, and can avoid any given
finite set. In the noncube construction the six rows have no
single common prime of agreement. Thus moving the common prime
outside the quantifier over pairs in (2) is a substantive step
towards the full signed conjecture, by One.

At a cube we can repeat the constant row six times. The prime
sets can be obtained just as below using the rational field.
Assume henceforth \(n\) is a noncube.

## A real neighborhood

Use the integral pencil described at the start of Moving.
Its affine coordinates are three homogeneous cubic numerators
over one irreducible binary cubic denominator with coprime
endpoint values. Each numerator is coprime to this denominator
over the rationals, as shown there. In a finite real affine
parameter chart the denominator has a simple real root and
all three numerators are nonzero at it. Therefore the product
of the three coordinates changes sign across it. Fix a finite
real point \(P_*\) on the pencil with
\[
                     n P_{*,0}P_{*,1}P_{*,2}>0.
\]
For a real point \(P\) near it put
\[
            B_P(X,Y)=\sum_i P_i X_iY_i,\qquad Q_P(X)=B_P(X,X).
\]
The restriction of \(Q_{P_*}\) to
\(T_*=\{X:J(P_*)\cdot X=0\}\) is definite.
Indeed \(P_*\) is orthogonal to this plane for \(B_{P_*}\),
has norm \(n\) for that form, and the determinant of the
restricted form is positive by the sign condition.

There is a neighborhood of \(P_*\) on the surface with the
following property. For any two distinct rational points \(P,R\)
in it there is a nonreal algebraic point \(U\) of degree at
most three such that
\[
 \begin{gathered}
        F(U)=n,\qquad J(P)\cdot U=J(R)\cdot U=n,\\
       \det(J(P),J(U),J(\bar U))\ne0,\qquad
       \det(J(R),J(U),J(\bar U))\ne0 .                            \tag{3}
 \end{gathered}
\]
The bar denotes complex conjugation.

To prove this consider any sequences of such distinct points
tending to \(P_*\). Write \(R=P+tA\) with \(t>0\) the Euclidean
distance, and pass to a limit \(A\to A_*\) with
\(\|A_*\|=1\). Then \(A_*\in T_*\).
The two tangent plane equations at \(X=P+tY\) are
\[
 J(P)\cdot Y=0,\qquad
   2B_P(A,Y)+tJ(A)\cdot Y=Q_P(A)+2t F(A)/3 .
\]
This follows by subtracting the two equations and using
\(F(R)=F(P)\). They converge to independent equations restricting
\(Y\) to the line \(A_*/2+zV\) in \(T_*\), where \(V\ne0\)
is orthogonal to \(A_*\) for the definite plane form.
By solving with a nonzero limiting minor we may parametrize the
varying lines with coefficients converging to these ones. On
each line the level equation after division by \(t^2\) is
\[
                           3Q_P(Y)+t F(Y)=0 .
\]
Its limit in \(z\) has two distinct nonreal roots
\[
                z_\pm=\pm\frac{i}{2}
                              \sqrt{Q_{P_*}(A_*)/Q_{P_*}(V)} .
\]
The two simple roots persist as a conjugate pair for large
indices by continuity at simple roots. The resulting \(U=P+tY\)
is algebraic of degree at most three, since it is on a rational
line cut out by the two rational planes and is a simple root
of the level equation there.

To test the first determinant in (3), subtract \(J(P)\)
from the other columns and divide both by \(t\).
The two limits are
\(2\operatorname{diag}(P_*)(A_*/2+z_\pm V)\).
Together with \(J(P_*)=\operatorname{diag}(P_*)P_*\)
these form a basis, by \(P_*\notin T_*\).
For the second determinant subtract \(J(R)\) instead,
which replaces \(A_*/2\) by \(-A_*/2\) in the limits.
This again gives a basis. These sequence arguments prove the
neighborhood assertion.

## Six centers and fifteen sets of primes

Choose six distinct rational centers \(P_i=A_i/D_i\) on the
pencil in this neighborhood, in reduced form, with \(D_i>1\)
pairwise coprime and
\[
                        (D_i,6n\textstyle\prod_j A_{i,j})=1 .
\]
Here are details of the elementary avoidance. Exclude all
primes of the three resultants of numerator with denominator,
the primes of \(6n\), and at each choice all earlier denominator
primes. At each excluded prime use a parameter endpoint where
the denominator is a unit. CRT gives a simultaneous pair of
residue classes. Rational slopes of integer pairs in these
classes are dense in any real parameter interval, by taking
the second coordinate large and the first within a bounded
distance of the target ratio times the second. Reducing to
primitive pairs preserves the slope and all unit conditions,
since common divisors are prime to the excluded primes.
Use distinct slopes in a small closed interval inside the
chosen neighborhood, away from denominator roots. On this
interval the nonconstant map has infinitely many values, and
only finitely many are integral by boundedness. The resultant
conditions exclude numerator cancellation at every prime
of the resulting denominator. This gives the required choices.

For each pair \(i,j\) choose a point \(U_{ij}=U_{ji}\)
from (3). Take a fixed number field \(K\) containing all
these points. There is a set of primes with reciprocal sum
\(\gg\log\log X\) through \(X\) at which \(K\) embeds in
\(\mathbb Q_\ell\). Indeed [positive_mass](DegreeOnePrimeGrowth.lean)
and [degreeCount_le](DegreeOnePrimeNorm.lean) give this lower
bound for the primes with a degree-one ideal of \(K\), first
at the indicated geometric sequence of upper bounds, hence
at every large upper bound by monotonicity.
Away from the discriminant of a fixed integral primitive
element's polynomial, reducing that element modulo the ideal
gives a simple root modulo \(\ell\). Lifting it gives the
embedding. Omit finitely many primes to ensure integrality of
every \(U_{ij}\), avoid all the denominators of the centers
and any further prescribed primes. Assign the remaining primes
in increasing order cyclically to the fifteen pairs. Their
reciprocal sums differ by at most a bounded amount, by monotonicity
of the summands and telescoping. This proves the count in (2).

## The rows in their tangent planes

For row \(i\) take the local point \(P_i\) except at these
primes.

* At each prime \(\ell\in S_{ij}\), use the image of \(U_{ij}\),
  with the same embedding for the two rows.
* At primes of \(D_i\) use [the quadratic local choice](Dec30BAAnchor.md#choosing-points-at-the-denominator-primes)
  for \(P_i\).

All its local points lie on \(F=n\) and in the plane
\(J(P_i)\cdot Z=n\).
At each prime at most two rows differ from their own centers.
The remaining centers are distinct rational points, so the
six rows cannot have a common local limit there.

Use the integral basis \(E_0,E_1\) of the plane of differences
in BAAnchor for this row. For \(q\ge1\) let \(B_{i,0}\) be
the full part of \(q\) on the primes of \(D_i\), and \(B_{ij}\)
its part on \(S_{ij}\). Write
\(B_i=B_{i,0}\prod_{j\ne i} B_{ij}\).
In the pair of integers \((a,b)\) impose
\[
           J(U_{i,\ell})\cdot(aE_0+bE_1)=0\bmod\ell^e
                                          \quad(\ell^e\Vert B_i).
\]
This planar lattice has index at most \(B_i\).
Its minimum \(\rho_i\) satisfies
\[
                              \rho_i\gg B_i^{1/17}.                \tag{4}
\]
Indeed the condition on \(B_{i,0}\) is \(a+\theta_\ell b=0\)
locally, with \(\theta_\ell\) a root of the same integral
monic irreducible quadratic at every one of these primes.
Its norm gives \(B_{i,0}\ll\|(a,b)\|^2\) for a nonzero pair.

At \(S_{ij}\) let \(\alpha,\beta\) be the pairings of
\(J(U_{ij})\) with \(E_0,E_1\) respectively. These are
linearly independent over \(\mathbb Q\). Otherwise some
nonzero integral combination of \(E_0,E_1\) would be orthogonal
to all three vectors in the first or second determinant of (3).
In the field \(\mathbb Q(U_{ij})\), of degree at most three,
clear fixed denominators of \(\alpha,\beta\) to obtain integral
elements \(\alpha',\beta'\). The nonzero integer
\[
                \operatorname{Norm}(a\alpha'+b\beta')
\]
is divisible by \(B_{ij}\). At each of its primes the given
embedding takes the element to a multiple of the required
prime power, and the remaining conjugates are integral.
Its magnitude is \(O(\|(a,b)\|^3)\).
Multiplying these five bounds and the quadratic bound gives
(4), including when any of the parts are one.

By planar successive minima there are two independent pairs
of size \(O(B_i/\rho_i)\). Start with an integral representative
of the local points modulo \(q^2\) on the exact plane of \(P_i\).
This is possible by CRT followed by a \(q^2\) multiple of a
Bézout vector for its primitive normal, since the plane constant
is integral as in BAAnchor. Adding \(q\) times either of the
two plane directions preserves the residue modulo \(q\) and
the level modulo \(q^2\), by Taylor expansion. At primes off
\(B_i\) this uses the exact plane condition.
Rounding in the two directions gives
\[
               M_i(q)\ll q B_i/\rho_i\ll q B_i^{16/17}.
\]
The local data ensure compatibility under divisibility even
with independent choices of representatives. Since
\(\prod_i B_i\mid q^2\), some \(B_i\le q^{1/3}\).
This proves (1) and the theorem.
