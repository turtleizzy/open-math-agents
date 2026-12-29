# Which levels can a regular map connect?

Let \(U_a\) be the affine surface \(x^3+y^3+z^3=a\).
Suppose \(a,b\) are nonzero rational numbers and there is a dominant
regular map \(U_a\to U_b\) over \(\mathbb Q\), with coordinate
degree \(D\) after reduction in the source equation. Suppose \(b\) is
outside the three classes
\[
          \mathbb Q^{\times3},\quad 3\mathbb Q^{\times3},
          \quad 9\mathbb Q^{\times3}.
\]
Then
\[
           3\nmid D,\qquad b/a^D\in\mathbb Q^{\times3}.                 \tag{1}
\]
In particular the only possible source levels up to rational cubes
are \(b\) and \(b^2\). For integer targets the exceptional classes
already have solutions by scaling representations of \(1,3,9\).
Indeed an integer \(3^i u^3\) with \(0\le i\le2\) and \(u\) rational
requires \(u\) integral.

The input from [integral reduction](Dec29AGITransfer.md) is the
existence, at **one** prime \(p\ne3\) with \(3\nmid v_p(b)\), of
a nonzero rational \(L\) with \(v_p(L^3 a^D/b)=0\). This gives
\(3\nmid D\) and \(3\nmid v_p(a)\). The key additional step here
is to get rid of the possible factor of three in the cube class.
We give an elementary conic argument. The [Lean conclusion](Dec29MapThreeGlobal.lean)
starts with the displayed valuation test and the polynomial data of
the conic pencil. The passage from a regular map to these hypotheses
is a paper argument.

## Restricting to a pencil

Take \(\alpha^3=a\) and work over \(K=\mathbb Q(\alpha)\).
Write \(s=x+y,\ v=x-y\). Substitute \(z=\alpha+t s\), so
the source equation after multiplication by four becomes
\[
       s\big(3v^2+(1+4t^3)s^2+12\alpha t^2s+12t\alpha^2\big)=0.
\]
Use the conic in parentheses, writing it as \(v^2=Q_t(s)\).
This works even at a degenerate parameter. It defines a ring free
on \(1,v\) over \(K[s]\). The [checked pencil theorem](Dec29MapThreePencil.lean)
uses \(d=D-1\) for its degree parameter.

Choose a pair of output coordinates whose sum has degree \(D\)
on the surface. There is such a pair since the three pair sums recover
the coordinates by linear combinations. The filtration by total degree
is computed by taking the remainder in \(z\) using the monic cubic.
In particular the leading form \(H\) of the sum does not vanish
identically on the cone \(x^3+y^3+z^3=0\).

The sum on a conic is \(A_t(s)+v B_t(s)\), where \(\deg A_t\le D\)
and \(\deg B_t\le D-1\). The coefficients of \(s^D,s^{D-1}\)
respectively are polynomials \(L(t),M(t)\) in the parameter. They are
obtained by substituting \(s=1,\ z=t\) into \(H\) and reducing by
\[
                       v^2=J(t)=-(1+4t^3)/3 .
\]
They cannot both vanish identically. That would make \(H\) zero on
the dense chart \(s\ne0\) of the Fermat cone. Equivalently, after
dehomogenizing at \(s=1\) the polynomial would be divisible by
\(3v^2+1+4t^3\), and homogenizing back contradicts the choice of \(H\).

The norm
\[
                         f=A_t^2-Q_t B_t^2
\]
has degree \(2D\) for some \(t\in K\). Indeed its coefficient at
that degree is \(L(t)^2-J(t)M(t)^2\). If this vanished everywhere,
it would be a polynomial identity, impossible by parity of degrees
since \(\deg J=3\). See [Top](Dec29MapThreeTop.lean).

## Why the target is a cube in the cubic field

At the selected \(t\), write \(p+qv\) for the third output, with
\(p,q\in K[s]\). The pair sum divides \((p+qv)^3-b\) in the conic
ring. Taking norms gives
\[
           f\mid R,\qquad R=w^3-b(\ell^3-3\ell w)+b^2,\qquad
           \ell=2p,\quad w=p^2-Q_t q^2 .
\]
At every irreducible divisor \(g\) of \(f\), the element \(b\)
becomes a cube in \(K[s]/(g)\). To see it, set \(r=\ell^2-w\),
\(c=b+\ell w\). Then
\[
                 c^3-b r^3=(b+\ell^3)R.
\]
If \(r\ne0\) in the residue field, take \(c/r\).
If \(r=0\), then \(R=(b+\ell^3)^2\), so take \(-\ell\).
These identities and the norm calculation are [checked here](Dec29MapThreeNorm.lean).

If \(b\) were a noncube in \(K\), taking field norms would force
\(3\mid\deg g\) for each such irreducible factor. In fact \(b^{\deg g}\)
is a cube in \(K\), and a nontrivial cube class has order three.
[Summing the degrees with multiplicity](Dec29MapThreeDegrees.lean)
would give \(3\mid2D\), contrary to \(3\nmid D\).

## Returning to rational numbers

Write the cube root of \(b\) as \(x+y\alpha+z\alpha^2\). Comparing
the two nonconstant coefficients gives
\[
 x^2 y+a x z^2+a y^2 z=0,\qquad x^2 z+x y^2+a y z^2=0.
\]
Multiplying by \(x,az\) and subtracting gives
\(y(x^3-a^2z^3)=0\). If \(y=0\) then \(x^2z=0\).
Otherwise \(x=z=0\), since \(a\) is a noncube.
Thus \(b=a^r u^3\) for \(0\le r\le2\) and \(u\in\mathbb Q\).
The original valuation condition implies
\(r v_p(a)\equiv Dv_p(a)\pmod3\), proving (1).
See [Basis](Dec29MapThreeBasis.lean), [Transfer](Dec29MapThreeTransfer.lean)
and [Global](Dec29MapThreeGlobal.lean).

The obstruction concerns maps defined on the entire affine surface.
A rational rule with moving denominators can have poles on that surface.
This result gives no obstruction to an isolated integer point.
