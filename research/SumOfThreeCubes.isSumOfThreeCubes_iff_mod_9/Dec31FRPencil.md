# Two short tangent directions at many prime denominators

This is a paper construction. The count uses the external
[Heath-Brown and Moroz theorem on translated binary cubics](https://doi.org/10.1112/S0024611503014497)
in its quantitative form, as in the
[prime progression argument](prime_progressions_uniform.md).
The determinant calculation below has an
[exact polynomial check](Dec31FRPencil.py). No Lean verification
of this combined construction is claimed.

Fix a nonzero admissible signed level \(n\) which is not a cube.
For every large \(H\) there exist at least
\(H^{2/3}/(\log H)^{O_n(1)}\) distinct primes \(p\asymp_n H\)
with points \(P=A/p,\ F(P)=n\) of reduced denominator \(p\)
satisfying the following properties.

* \(\|A\|_\infty\ll_n H\).
* All points lie on a **fixed** affine plane \(b\cdot P=d\)
  with integral \(b,d,\ b\ne0\). The restriction of \(F\) to
  \(b^\perp\) is an irreducible binary cubic.
* There are independent integer \(U,V\) perpendicular to
  \(J(A)=(A_i^2)_i\) with \(\|U\|_\infty,\|V\|_\infty\ll_n H\).

Consequently at every \(q\ge1\) coprime to \(p\) we can choose
an integer \(Z_q\equiv P\bmod q\) with
\[
      q^2\mid F(Z_q)-n,\qquad \|Z_q\|_\infty\ll_n qH .           \tag{1}
\]
The same congruence and height bound hold for \(Z_q+qU,Z_q+qV\).
All these choices are compatible modulo common divisors and
satisfy \(b\cdot Z_q\equiv d\bmod q\). The constants are uniform
in this family as \(H\) varies.

## The tangent pencil

Use [the construction of a center](UniformAllTargets.lean)
and its [properties](UniformLocalCenterCriterion.lean),
taking the modulus there to be \(|n|\), the unit class one
and the [checked base](UniformFirstBaseFree.lean). It gives a
rational point \(Q=C/D_0\) of level \(n\) with
\[
       |D_0|>1,\quad (D_0,6nC_1 C_2 C_3)=1,\qquad
                         C_i^2\ne C_j^2\quad(i\ne j).
\]
In particular the coordinates are nonzero. The tangent plane
\(J(Q)\cdot P=n\) gives the required \(b,d\). Its direction
plane has no rational zero of \(F\) except zero. Indeed a
nonzero rational zero would be proportional to a permutation of
\((1,-1,0)\) by the exponent-three case of Fermat's theorem,
contradicting the distinct squares. This proves irreducibility.

The pencil in this plane parametrizes the third intersection by
\[
      P=Q-\frac{3\sum Q_i v_i^2}{F(v)}v,\qquad J(Q)\cdot v=0.
\]
Use the normalized independent choices of directions giving
integral binary cubic numerators \(A_i(s,t)\) and a primitive
irreducible binary cubic denominator \(D(s,t)\) with coprime
endpoint values, as in
[Moving](Dec29FXMoving.md#choosing-a-node) and
[the integral tangents](PrimeDenominatorForms.lean).
The linear substitution of the two direction parameters is
nonsingular over \(\mathbb Q\). This family has no fixed prime
divisor in the denominator, by the coprime endpoints.
The numerators and denominator have no common geometric zero.
In the displayed tangent formula any such zero would require
both \(F(v)\) and \(\sum Q_i v_i^2\) to vanish on a nonzero
direction. The first binary form is irreducible cubic and the
second is nonzero quadratic. The latter is the restriction to
the orthogonal complement of the vector \(Q\) in the
nondegenerate diagonal form with entries \(Q_i\), where the
vector \(Q\) has norm \(n\ne0\).

Apply [Theorem 2 of Heath-Brown and Moroz](https://ora.ox.ac.uk/objects/uuid%3Af9bbed32-c170-427e-b683-8fd72a426827/files/m98f5c889f0f41496bdbd5f3cfca2b711#page=2)
as in [the quantitative discussion](Dec26Endpoint63Review.md).
Choose the overall sign to make the value on the diagonal positive,
which is possible by irreducibility and odd degree.
The theorem counts distinct primes in a shrinking square about
\((H^{1/3},H^{1/3})\), giving the stated count and \(p\asymp H\).
The parameter pair is primitive by homogeneity. Common divisors
of the four specialized forms are bounded by a fixed integer
by coprimality of the forms on the projective line. Thus the
large prime denominator is reduced. The bound for \(A\) follows
from degree three.

## The balanced tangent lattice

We prove the existence of the two short tangent directions for
this pencil by a calculation over the polynomial ring.
Write
\[
    x=Q_2^3/Q_1^3,\qquad y=Q_3^3/Q_1^3,\qquad S=1+x+y.
\]
In homogeneous parameters \((t,s)\) write
\[
    w=(-xt-ys,t,s),\qquad v_i=Q_i w_i,\qquad
    f=w_1^3+xt^3+ys^3,\qquad g=w_1^2+xt^2+ys^2.
\]
Thus \(P_i=Q_i(f-3gw_i)/f\).
Scalar factors on the coordinates and nonsingular parameter
changes do not affect the degrees of polynomial relations among
the squared numerators.

Consider the nine degree-eight forms
\[
           t^j s^{2-j}(f-3gw_i)^2,\qquad i=1,2,3,\quad j=0,1,2.
\]
With columns in that order, rows in increasing degree of \(t\),
the determinant is
\[
 -39366\,x^7y^7(1+x)^4(x+y)^4(1+y)^4 S^9
                    \big[S^3-4S(x+y+xy)-4xy\big].               \tag{2}
\]
This follows by coefficient expansion, reproduced in the
[verification script](Dec31FRPencil.py).
The pair sums do not vanish, since that would make \(n\)
a rational cube. We have \(S=n/Q_1^3\ne0\). At any prime
dividing \(D_0\), the two numbers \(x,y\) are units and \(S\)
reduces to zero. Thus the last factor reduces to \(-4xy\ne0\).
This proves (2) nonzero at the chosen base point.

It follows that the triple \((A_1^2,A_2^2,A_3^2)\) admits
no nonzero homogeneous polynomial relation of degree at most
two in the sense \(\sum_i U_i(s,t)A_i(s,t)^2=0\).
The map taking triples of degree-three forms to degree-nine
forms by this expression has source dimension twelve and
target dimension ten. Take two independent members \(U,V\)
of its kernel and clear denominators. They are independent
even over the rational function field. Indeed the coordinates
of a nonzero degree-three relation have no common nonconstant
factor by the preceding degree bound. A proportional relation
of the same degree must then be a constant multiple, by unique
factorization. Thus \(U\times V\ne0\) as a polynomial vector.
All but finitely many projective parameter values preserve
independence. The primitive pairs at excluded slopes contribute
only finitely many primes. The two directions at the other pairs
are of size \(O_n(H)\) by degree.

## Rounding in the tangent plane

More generally take any rational point \(P=A/D\) in reduced form
of level \(n\ne0\) and any two independent integer directions
\(U,V\) perpendicular to \(J(A)\).
Put \(W=J(A)/g\) where \(g\) is the positive content.
Then \(g\mid |n|\) by the level equation and primitivity, so
\(a=W\cdot P=nD^2/g\) is integral. Given \((q,D)=1\),
first choose \(Z\equiv P\bmod q\). As \(W\) is primitive
and \(W\cdot Z\equiv a\bmod q\), a correction by a vector
in \(q\mathbb Z^3\) makes \(W\cdot Z=a\) exactly.
Now \(Z-P=q(tU+sV)\) with \(t,s\in\mathbb Q\).
Changing \(Z\) by integer multiples of \(qU,qV\) arranges
\(|t|,|s|\le1/2\). This gives
\[
        \|Z\|_\infty\le \|P\|_\infty+
                      q(\|U\|_\infty+\|V\|_\infty)/2 .           \tag{3}
\]
The three triples \(Z,Z+qU,Z+qV\) have the desired level
modulo \(q^2\) by Taylor expansion at \(P\) in
\(\mathbb Z[1/D]\). The constant and linear terms are
\(n\) and zero. This proves (1).
