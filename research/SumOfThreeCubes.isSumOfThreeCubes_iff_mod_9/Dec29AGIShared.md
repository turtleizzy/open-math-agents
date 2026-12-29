# Two representations with one common denominator and the primes retained by their chord

Let \(n\in\mathbf Z\) be a noncube, \(n\not\equiv4,5\bmod9\). We use
\(X_n\colon X^3+Y^3+Z^3=nD^3\) and the exact positive common denominator
of an affine rational triple.

**Theorem.** Fix any finite set \(S\) of primes and any integer \(e>0\).
There are infinitely many pairs of affine rational points \(P,Q\) on
\(X_n\) satisfying all of the following conditions.

* The points are inequivalent under permutation. Both have the **same**
  exact denominator \(D\), coprime to \(S\). In each triple all three
  numerators are separately coprime to \(D\).
* We have \(D=p^e M\) for a prime \(p\nmid M\), and \(p\) can be chosen
  arbitrarily large. At \(p\) the reductions of \(P,Q\) are distinct
  points of the boundary. At every prime power in \(M\) their reductions
  agree projectively. More precisely, for some unit \(\lambda\bmod M\)
  their numerator triples satisfy
  \(DP\equiv\lambda^3 DQ\bmod M\).
* The line \(PQ\) has an affine rational third point \(R\) and
  \[
                   \gcd(D,D(R))=p^e .
  \]
  Thus the chord deletes every common denominator prime except \(p\).
  In addition one can arrange that \(M\) is divisible by any prescribed
  finite product of powers of sufficiently good primes where the
  chosen tangent chart has a boundary root, disjoint from \(S\).
  When no prime powers are prescribed one can take the successive
  \(D\)'s pairwise coprime.

There is also an everywhere aligned version. On the same chart there are
infinitely many pairs of inequivalent points of equal exact denominators
\(D\to\infty\) satisfying the numerator congruence with \(M=D\).
Their chords lose all denominator primes outside a fixed finite set.
Here the assertion does not prescribe avoidance of \(S\).

Both versions give pairs Zariski dense in the product of the chosen
plane cubic with itself. The number field and geometric arguments are
on paper. [Dec29AGIShared.lean](Dec29AGIShared.lean) verifies the
binary-cubic product and determinant identities, the primitive-pair
and content calculations, a Hessian test, and the polar cancellation.

## 1. Tangent charts

Take a homogeneous integral cubic chart
\(\Phi=(\Phi_1,\Phi_2,\Phi_3,F)\) parametrizing a tangent plane section
\(\Gamma\) of \(X_n\), with irreducible binary cubic
\[
                   F(x,y)=a x^3+b x^2y+cxy^2+d y^3
\]
having coprime endpoint values. We use a center \(A=(i,j,k,r)\) with
nonzero entries and pairwise different squared numerators. These data
exist by [prime_progressions_uniform.md](prime_progressions_uniform.md).
Specifically take \(M=e=r=1\) in the notation of that construction,
using [centers_of_base](UniformAllTargets.lean),
[first_base_free](UniformFirstBaseFree.lean) and
[pencil_from_local_center](UniformLocalCenterCriterion.lean).
Its center has fourth coordinate of absolute value greater than one and
each numerator is coprime to that coordinate. No prime-values theorem
is needed for the chart.

Write \(G(X,Y,Z,D)=X^3+Y^3+Z^3-nD^3\), and let
\(m(B,C)=\sum_{i=1}^3 B_i^2 C_i-nB_4^2 C_4\).
In the tangent plane use the coordinates
\((u,v,w,0)+sA\) with \(i^2u+j^2v+k^2w=0\). Its cubic is
\[
       f(u,v)+3s h(u,v)=0,\qquad
       f=u^3+v^3+w^3,\quad h=iu^2+jv^2+kw^2.
\]
Projection from the node \(A\) is the inverse of the tangent
parametrization. Indeed \(h\) is nonsingular as a binary quadratic,
since after eliminating \(w\) its matrix has determinant
\(ij(i^3+j^3+k^3)/k^3\ne0\). The forms \(f,F\) are proportional
after a rational linear change of variables. In particular \(f,h\)
are coprime. The chart has no geometric base point, and its three
boundary roots go to three distinct boundary points. No numerator
is proportional to \(F\), since \(\Gamma\) spans its tangent plane
with all normal entries nonzero. The projective resultants of the
fourth coordinate with the individual numerators are nonzero.

**None of the three boundary points is a flex of \(\Gamma\).**
If one were, all would be by irreducibility. Over the algebraic
closure put \(f\) in the form \(u^3+v^3\) up to scalar, by matching
three projective roots. In coordinates \(t=u/v\) the curve is the
graph of \(-f(t,1)/(3h(t,1))\) near those roots. The flex test
is \(f''h-2f'h'=0\) there. For \(h(t,1)=Lt^2+Mt+N\) this is
\(6t(N-Lt^2)=0\). All three flexes would force \(L=N=0\), hence
\(h\) proportional to the binary Hessian of \(f\). This proportionality
is independent of coordinates by the chain rule. In the original
coordinates write \(k^6f=A u^3+B u^2v+Cuv^2+Ev^3\). Compare the
diagonal coefficients \(3AC-B^2,3BE-C^2\) of the Hessian divided
by four with those of \(k^3h\). Their determinant, in the order
used in **hessian** in Lean, is
\[
           -9i^2j^2k^6(i^3-j^3)(i^3+j^3+k^3)\ne0.
\]

Throughout let \(S_0\) be a fixed finite set of excluded primes,
including those of \(6na\) and the nonzero resultants above. Enlarge
it for all the indicated geometric chart properties to persist in
reduction. This only requires omitting primes of nonzero coefficients,
discriminants, change-of-variable determinants and resultants. For
the nonflex condition one uses the resultant of the boundary cubic
with the flex test, since no boundary point is a flex over the
algebraic closure in characteristic zero.

## 2. Multiplication in a cubic field

Choose \(t\) satisfying \(a t^3-bt^2+ct-d=0\), let
\(K=\mathbf Q(t)\), and write \(W=\langle1,t\rangle_{\mathbf Q}\).
Then \(F(x,y)=a\,N_{K/\mathbf Q}(x+ty)\). Put
\(I=\mathbf Z+\mathbf Zt+\mathbf Zt^2\); this lattice is stable under
\(\mathbf Z[at]\). The latter is an order since \(at\) satisfies a
monic integral cubic. Include in \(S_0\) all primes at which \(I\)
or this order differs locally from the ring of integers, and those
ramified in the splitting field \(L\) of \(K\).

Take a nontrivial norm-one \(\epsilon\in K^\times\). It is nonrational
since \(1\) is the only rational element of norm one. The condition
\(z\in W,\ \epsilon z\in W\) cuts out a line. Indeed a stable plane
for a nonrational cubic element is impossible. Choose a primitive
integer pair \((x,y)\) spanning it, write
\[
 z=x+ty,\quad \epsilon z=X+tY,\quad
 \epsilon=p_0+q at+r a^2t^2 .
\]
Here \(p_0,q,r\) are rational. Comparing the \(t^2\) coefficient gives
\(ar x+(q+br)y=0\). Write
\[
           q+br=g x,\qquad ar=-g y.
\]
Thus \(g\in\mathbf Q^\times\), with \(|g|=\gcd(q+br,ar)\) if
\(q,r\) are integers. Multiplication gives
\[
 X=p_0x-dgy^2,\qquad
 Y=p_0y+g(ax^2+bxy+cy^2),\qquad
 xY-yX=gF(x,y),\quad F(X,Y)=F(x,y).
\]
In fact the quotient of the two \(F\)'s is the norm of \(\epsilon\).
Its multiplication matrix on \(I\) is
\[
 \begin{pmatrix}
 p_0&-dgy&dgx\\
 (ax+by)g&cgy+p_0&-cgx-dgy\\
 -agy&agx&bgx+cgy+p_0
 \end{pmatrix}.
\]
These are **det** and **product**. The inverse matrix gives
**primitive** when \(p_0,g\) are integral and the determinant is 1.

For any two primitive pairs whose determinant is a multiple of a
nonzero integer \(B\), the second vector is a unit scalar times the
first modulo \(B\), by Bézout. Thus any integral binary cubic on those
vectors differs by that scalar cubed modulo \(B\). In particular the
gcd with \(B\) is identical in the two evaluations. See **direction**,
**cubic** and **content** in Lean.

### Everywhere aligned pairs

Take a norm-one unit \(\rho\) of infinite order in \(\mathbf Z[at]\).
It exists by [Dirichlet's unit theorem](https://math.mit.edu/classes/18.785/2016fa/LectureNotes15.pdf#page=1)
since the cubic field has at least two archimedean places. A power
of a unit of the maximal order lies in the given order and has its
inverse there by reducing modulo an integer multiple of the maximal
order contained in the smaller order. Square it to make its norm one.

Use \(\epsilon=\rho^j,\ j>0\). Then \(X,Y\) are primitive integers.
For \(D_0=F(x,y)=F(X,Y)\ne0\), the determinant is divisible by
\(D_0\). The two quadruples therefore have identical gcd of all four
entries, *including at every base prime*. Dividing by that same
content and choosing the same sign gives equal exact denominators
\(D\) and the asserted congruence modulo \(D\). The content is
bounded independently of the primitive parameters by the nonzero
projective resultants of the chart. More explicitly a fixed
nonzero integer times each of two sufficiently high pure powers
of the parameters belongs to the ideal of \(F\) and a numerator.

These pairs are dense as shown below. The denominators must be
unbounded even after removing any proper closed subset of pairs.
Otherwise the values of \(F\) would belong to a finite set of
nonzero integers, each with only finitely many representations by
[Thue's theorem](https://users.math.uoc.gr/~tzanakis/Papers/PracticalSolutionThueEq.pdf#page=1)
for this irreducible integral binary cubic.

## 3. Controlling the primes with a single exception to agreement

Enlarge \(S\) to contain \(S_0\). We will make \(\epsilon\) close to
1 at all these primes, with a chosen first-order direction. At one
new prime \(p\) split completely in \(L\) its three valuations in
\(K\) will be \(e,0,-e\). Everywhere else it is a unit.

Fix an order-three element \(\sigma\) of \(\operatorname{Gal}(L/\mathbf Q)\).
Consider
\[
        \epsilon=\big(N_{L/K}(\pi/\sigma\pi)\big)^e.
\]
The norm to the rationals is 1. The linear map
\(\beta\mapsto\operatorname{Tr}_{L/K}(\beta-\sigma\beta)\)
surjects onto the trace-zero subspace of \(K\). If \(L=K\), use
the one-dimensional kernel of \(1-\sigma\). Otherwise on \(K\)
the map equals \(3\beta-\operatorname{Tr}_{K/\mathbf Q}\beta\),
since an involution fixing \(K\) conjugates \(\sigma\) to its inverse.
The same statements hold after tensoring with \(\mathbf Q_\ell\).
On trace-zero elements \(p_0+qat+ra^2t^2\) the pair
\((q+br,-ar)\) gives an invertible linear coordinate system.
Here \(a\ne0\), and the trace fixes \(p_0\).

At each \(\ell\in S\) take the desired primitive parameter to be
one of the endpoints where \(F\) is a unit. Such an endpoint exists
by coprimality. We may also record finitely many further primes
\(\ell\notin S\) with a boundary root. At each choose an integral
primitive local parameter where \(v_\ell(F)\) is any prescribed
positive exponent. This is possible by lifting a simple root and
moving one digit at that exact order. Call the combined finite set
\(S'\).

For each \(\ell\in S'\), choose
\(\beta\in\mathcal O_L\otimes\mathbf Z_\ell\) for which the linear
map above gives the desired parameter direction, multiplying by a
nonzero scalar to clear denominators. Require
\(\pi\equiv 1+\ell^k\beta\bmod\ell^{2k}\) for \(k\) sufficiently
large at each place. In the local integer algebra
\[
 \epsilon=1+e\ell^k\operatorname{Tr}_{L/K}(\beta-\sigma\beta)
                     +O(\ell^{2k}).
\]
The fixed coordinate change to the basis \(1,at,a^2t^2\) costs at
most a bounded valuation. Thus \(k\) can be chosen so that the
primitive direction of \((q+br,-ar)\) has the required residue to
any fixed precision, and \(\epsilon\) is a unit of the local order
\(\mathbf Z_\ell[at]\) arbitrarily close to 1. This argument also
allows \(\ell\mid e\). After primitive normalization, \((x,y)\)
has this projective direction. In particular its valuation of \(F\)
is as prescribed. The multiplication matrix preserves primitivity
at these primes. At the additional primes one can even make
\((X,Y)\equiv(x,y)\) modulo any fixed power by increasing \(k\).

Choose an algebraic integer \(\pi_0\) in the combined local class
by CRT. We use
[Cobbe, Proposition 1.2.8](https://www.unibw.de/timor/mitarbeiter/cobbe/cobbe-steinitz-classes-of-tamely-ramified-galois-extensions-of-algebraic-number-fields.pdf#page=19).
Every ray ideal class contains infinitely many primes of absolute
degree one. Apply this to the class of \((\pi_0)\) in \(L\), with
the indicated finite modulus and no infinite component.
The resulting prime ideal is principal, with an integral generator
\(\pi\equiv\pi_0\) at the indicated precision, since the quotient
of the ideals has a generator congruent to 1. Its rational prime
\(p\) is arbitrarily large and splits completely in the Galois
field \(L\). The prime ideal and its \(\sigma\)-translate lie over
different primes in \(K\), since \(\sigma\notin\operatorname{Gal}(L/K)\)
and the decomposition group is trivial. Their relative ideal norms
are the two distinct primes of \(K\), with exponent one. This proves
the required valuation assertions on \(\epsilon\).

For every \(\ell\ne p\), multiplication by \(\epsilon\) preserves
\(I\) locally and so does its inverse. Thus \((X,Y)\) is integral
and primitive there, and \(g\) is integral there. At \(p\) identify
\(K\otimes\mathbf Q_p\) with \(\mathbf Q_p^3\), writing
\(z_i=x+t_i y,\ z'_i=X+t_i Y=\epsilon_i z_i\) in the three factors.
The \(t_i\)'s are integral with pairwise unit differences. Every
pair of the \(z_i\)'s contains a unit because \((x,y)\) is primitive.
Order the factors by \(v_p(\epsilon_i)=e,0,-e\). We have
\[
   (t_2-t_3)z'_1+(t_3-t_1)z'_2+(t_1-t_2)z'_3=0.
\]
The first entry is divisible by \(p^e\), and the second is integral.
Thus \(z'_3\) is integral and \(v_p(z_3)\ge e\). Hence both
\(z_1,z_2\) are units, and then \(z'_2,z'_3\) are units as well.
It follows that \(v_p(z_3)=e\), \((X,Y)\) is primitive integral
also at \(p\), and
\[
             v_p(F(x,y))=e.
\]
The two parameter pairs modulo \(p\) correspond to distinct boundary
roots, since the vanishing entries are the third and the first.

We have proved primitivity everywhere. Since \(F(x,y)\) avoids
\(S_0\), all four chart values are already primitive and each numerator
is prime to the denominator. Thus \(D=|F(x,y)|=p^e M\) is exact.
At all primes other than \(p\) we have \(v_\ell(g)\ge0\), giving
\(M\mid xY-yX\). This is the claimed agreement.

### Density and inequivalence

For the ray construction multiply the resulting \(\epsilon\) by
successive powers of a fixed infinite-order norm-one unit \(\rho\)
as above. We take a power of \(\rho\) sufficiently close to 1 at all
primes of \(S'\), so the already chosen local prescriptions persist.
The valuations at the exceptional \(p\) stay unchanged.

In either construction, the resulting sequence of elements is
Zariski dense in the norm-one torus. Here are details. The three
conjugates of \(\rho\) have no multiplicative relation other than
multiples of their norm relation. The rational span of any additional
relation and its cyclic rotations, together with \((1,1,1)\), would
fill \(\mathbf Q^3\). Indeed the cyclic rotation on the sum-zero
plane has irreducible polynomial \(X^2+X+1\). This would force all
conjugates to be roots of unity. Distinct characters of the torus
therefore give distinct nonzero values at \(\rho\). A Laurent
polynomial on it vanishing on the sequence has all coefficients zero
by Vandermonde, also after a fixed translation in the torus.

The rational map from this torus to the two projective parameters
\(([z],[\epsilon z])\) is dominant. Over the algebraic closure, for
a general pair of nonproportional vectors \(z,z'\in W\), take
\(\epsilon\) equal to \(z'/z\) times a scalar making its norm one.
Both vectors have all three entries nonzero in split coordinates.
The plane \(W\) has a normal with no zero coefficient, so only a
scalar diagonal matrix can stabilize it. Hence the line defining
\([z]\) is unique and the pair is recovered. This proves dominance,
and density on \(\Gamma\times\Gamma\) follows. We can discard the
proper closed conditions of coincidence or permutation, and those
where the joining line or affine residual is undefined. From each
ray construction choose one remaining pair and put all primes of
its \(D\) into the next avoidance set if no factors were prescribed.
This gives the pairwise coprime sequence.

## 4. Third points

At a prime \(\ell\notin S_0\) of alignment in \(D\) the two parameters
reduce to the same boundary root. Their secant specializes to the
tangent line there. In local coordinates as above the slope of a
secant is the divided difference of a rational function with unit
denominator, which specializes to its derivative. The residual point
then specializes to the residual of the tangent by division of a
binary cubic by the two known linear factors. The tangent is distinct
from the boundary line since the three boundary roots are simple.
Its residual is different from the point of tangency since that
point is not a flex. Hence the residual is affine modulo \(\ell\).

At the exceptional prime \(p\) the two points reduce to different
boundary roots. Their joining line reduces to the boundary line of
the plane, which cuts the cubic in three distinct points. Thus with
primitive lifts \(\widehat P=(DP,D),\widehat Q=(DQ,D)\), the vector
\[
      B\widehat P-A\widehat Q,\qquad
      A=m(\widehat P,\widehat Q),\quad B=m(\widehat Q,\widehat P)
\]
has a numerator unit at \(p\). Indeed both polar coefficients are
units there by the simple intersections and the two reductions are
linearly independent. Its last entry is \(D(B-A)\). Thus the new
denominator is divisible by \(p^e\). This proves the exact gcd
claim.

Finally, in the ray construction assume
\(\widehat P\equiv k\widehat Q\bmod M,\ (k,M)=1\), using the
unit scalar found above. Then
\[
 M^3\mid A-kB,\qquad M^2\mid B,\qquad
 M^3\mid B\widehat P-A\widehat Q .
\]
For the first use
\(G(\widehat P-k\widehat Q)=-3k(A-kB)\) and \(3\nmid M\).
The second follows from
\(m(\widehat P-k\widehat Q,\widehat Q)=A-2kB\);
the third is immediate. These are **polar_cancel** and
**chord_cancel**. Since
\(3(B-A)=G(\widehat P-\widehat Q)\), we have the explicit estimate
\[
 D(R)\ \le\ \frac{D p^{3e}}{3}
 \left|\sum_{i=1}^3(P_i-Q_i)^3\right|.
\]
One can replace \(M\) in the polar divisibilities by the prime-to-three
part of \(|xY-yX|\) in the ray construction, using the congruence
directly on the two raw tuples modulo that determinant.

This is a support calculation. The estimate has no uniform contraction
factor, and primes outside \(D\) can enter \(D(R)\). The argument
gives no descent all the way to denominator one.
