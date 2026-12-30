# A degree bound with quadratic poles and a rational boundary direction

Let \(n\ne0\) be rational. Suppose some prime \(p\ge7\) satisfies
\[
       3\nmid v_p(n),\qquad 2\notin\mathbb F_p^{\times3}.
\]
Examples are \(n=42\) at seven and \(n=114\) at nineteen.

**Theorem.** Let \(x,y,z\in\mathbb Q(t)\) be nonconstant as a tuple
and satisfy \(x^3+y^3+z^3=n\). Count a pole of the tuple with the
largest pole order among the coordinates. Suppose every geometric
pole is rational or quadratic over \(\mathbb Q\), and the leading
projective direction at some pole is rational over \(\mathbb Q\).
Then the total pole order is at least nine.

In particular no rational sextic with three double poles, one
rational and the other two quadratic conjugates, occurs at these
levels. This includes the cubic zero embeddings left open by
[the earlier quartic pair-sum calculation](Dec27GEQuartic.md).
More generally, suppose a pair sum of degree four has two conjugate
double poles and the whole tuple has total pole order six. At most
two further pole orders are available, and at any extra pole the
leading direction must be the rational flex where the pair sum
vanishes. If there are no extra poles, then the orders at the two
quadratic poles are both three. The leading pair sum vanishes
there too. Either case contradicts the theorem. This applies
whether or not the quadratic poles are real. There is no conclusion
about the same pair sum with larger total pole order, or about
individual triples.

This extends the local method of [two poles](Dec29AGIEndpoint.md).
An additional step counts zeros of two different pair sums in
disjoint valuation shells. The [Lean checks](Dec29AGIThreeShell.lean)
cover the contact arithmetic, coefficient identities, degree
inequalities and polynomial derivative argument. The theorem and
the passage to reduced polynomials are paper arguments.

## Setup and possible changes of direction

Write \(E:X^3+Y^3+Z^3=0\) with origin \(O=(1:-1:0)\).
Every rational point of \(E\) is a flex by Fermat's theorem for
exponent three. Permute coordinates to make the specified direction
\(O\). Suppose the total pole order \(D\) is at most eight.

Work over a finite extension \(K\) of \(\mathbb Q_p\) of degree
prime to three over which all pole parameters are rational, using
the integer-normalized valuation \(v\). A compositum of quadratic
extensions suffices. All the following arguments also work after
further extensions of degree prime to three. Move one pole mapping
to \(O\) to infinity. Write \(e=v(n)\), still prime to three.
The reduction of \(E\) is smooth. Over the residue field there is
no nonzero point of \(E\) killed by two. In fact negation is
interchange of the first two coordinates, by the chord through
\(O\). A fixed point other than \(O\) would have \(X=Y\ne0\)
and give a cube root of two. Such a root would have degree three
over \(\mathbb F_p\), which does not divide the residue degree.

At a center \(c\in K\) and radius specified by the valuation
\(a\in\mathbb Q\), use the Gauss valuation \(v_a\) in \(t-c\)
with weight \(a\), and put
\[
              g(a)=\min(v_a(x),v_a(y),v_a(z))\le e/3.
\]
At a strict inequality there is a single reduced leading
direction on \(E\). To see this put \(t=c+\rho U\), \(v(\rho)=a\),
and divide the tuple by a scalar of valuation \(g(a)\) before
reducing. The reduced functions give a rational map from a
projective line to a smooth genus-one curve, necessarily constant
by Lüroth's theorem. Equivalently the leading numerator vector
after using a common denominator is a scalar polynomial times a
fixed direction. That direction persists across every break
in the strict region since the extremal coefficient vectors give
the adjacent directions.

Call a weight with \(g(a)=e/3\) an equality. It cannot be integral.
Away from integral weights the common denominator has monomial
leading form since all poles are in \(K\). In an open unit interval
between consecutive integers \(g\) is therefore the minimum of
finitely many affine functions with integral slopes and intercepts.
A flat interval of equality is impossible. At an equality \(a=r/s\)
in lowest terms, \(s>0\), the extreme exponents of the reduced
Laurent tuple are \(-L,M\), both \(L,M>0\). All active exponents
are congruent modulo \(s\), and \(3\mid s\), by the equality of
the active weights to \(e/3\).

Count the shell \(v(t-c)=a\) with width \(L+M\). Two such shells
are disjoint or equal since the centers belong to \(K\) and the
weights are nonintegral. In the equal case the center change has
valuation strictly larger than the weight, so it gives the same
width. The sum of all widths is at most \(D\). Indeed for any
finite selection take a linear combination of the three
numerators with both extremal terms surviving at every selected
shell. This is possible over the algebraic closure of the residue
field by avoiding finitely many hyperplanes and lifting the
coefficients. Factoring a polynomial over the algebraic closure
of \(K\) shows that the difference of its greatest and least
active exponents counts its roots, with multiplicity, in that
shell. The numerator degree is at most \(D\) by using the least
common denominator. Thus there are at most two equality shells,
each of width three or six.

Here is the relation at each such shell. Write the reduced vector
as \(U^{-L}B(U^s)\), so
\[
 F(B(w))=\kappa w^i,\qquad i=3L/s,\quad j=3M/s,\quad
                    \deg B=(i+j)/3\le2 ,
\]
where \(F\) denotes the sum of three cubes and \(\kappa\ne0\).
Both \(i,j\) are prime to three. For instance, if the weight of
the first extreme term is \(b-La\), \(b\in\mathbb Z\), then
\(e=3b-ir\). The endpoints of the plane map \(B\) are precisely
the directions \(P,R\) on the two adjacent strict intervals. On
the reduced elliptic curve they satisfy
\[
                          iP+jR=0 .                       \tag{1}
\]
Indeed the map has no base point by the displayed polynomial
identity and the nonzero extreme vectors. Its intersection
divisor with \(E\), pushed to \(E\), is \(i[P]+j[R]\).
A line or conic cuts a divisor equivalent to its degree times
\(3[O]\), with the mapping multiplicity included if the image
is a line covered twice. This proves (1).

An equality cannot have both adjacent directions equal to \(O\).
For a linear \(B\) this would give \(F(B)=0\). For a quadratic
\(B\) write \(B=(a+xw+bw^2,-a+yw-bw^2,zw)\) with \(ab\ne0\).
In \(F(B)\) the coefficients of \(w,w^5\) vanish together, as
do those of \(w^2,w^4\). This contradicts the required single
nonzero coefficient at \(i\in\{1,2,4,5\}\).

## All leading directions are the same

The strict directions on the intervals of all the paths just
used are connected by the changes at equality shells. Explicitly,
for any two centers choose a sufficiently negative common weight,
smaller than the valuation of their difference. Their Gauss
valuations and leading projective directions agree there. Moving
to larger weights along either path encounters only the shells
counted above. The direction at the very negative end is \(O\)
by the choice of the pole at infinity. At the other end of a
path centered at a finite pole it is the reduction of that pole's
leading direction.

A width-three shell cannot be the first equality on a path
starting from \(O\). Indeed (1) would kill the new direction
by one or two, and both adjacent directions would be \(O\).
Consequently if there is any equality there is only one, of
width six. The only possible directions are then \(O\) and
one other \(R\), with \(dR=0\) for some \(d\le5\) prime to
three by (1). In particular every pole direction reduces to
one of these. If any pole direction reduces to \(R\), then
\(3R=0\). For rational pole directions this follows from the
flex property. For a quadratic orbit the sum of the two directions
is a rational point of \(E\), hence killed by three. Good reduction
respects this relation, giving \(3R=0\) or \(6R=0\), and the
residue field has no nonzero two-torsion. This would force \(R=O\).

Finally the side of the shell with direction \(R\) does contain
a pole. The negative extreme exponent \(-L\) requires that the
denominator have a root with \(v(t-c)>a\). All poles are rational
over \(K\), so centering at this pole gives the same shell and
the inner direction persists to the pole. This contradiction
excludes every equality. We have proved \(g<e/3\) with direction
\(O\) everywhere on these paths.

## Two counts of zeros

Use the pair sums
\[
                         X=x+z,\qquad S=x+y .
\]
Every leading pole direction reduces to \(O\), so \(X\) has
the full pole order at each pole and degree \(D\). The degree of
\(S\) is strictly smaller by the cancellation at the pole mapping
to \(O\) in characteristic zero. Neither is the zero function.
At every zero of \(X\) the coordinates are finite and \(y^3=n\).
Consequently every such zero has degree divisible by three over
\(K\), and \(D=3\) or \(6\). The degree of \(S\) is at most five.

We can enlarge \(K\) by a finite extension of degree a power of
two so that all zeros of \(X\) lie in \(K(\theta)\) with
\(\theta^3=n\). Indeed each zero generates a field of degree
three or six containing a cube root of \(n\). There are cube
roots of unity in \(\mathbb Q_p\), as the noncube assumption forces
\(p\equiv1\bmod3\). The extension \(K(\theta)/K\) is totally
ramified cubic. Every square class of \(K(\theta)\) has a
representative in \(K\). A uniformizer of \(K\) has odd valuation
in the extension, and the residue fields coincide, so this
follows by lifting square roots of units at the odd prime.
Thus any quadratic step over \(K(\theta)\) is obtained by
adjoining a square root of an element of \(K\), as claimed.
Use the new integer-normalized valuation and apply the preceding
direction result over the enlarged field.

Each zero \(\beta\) of \(X\) has the form
\(c+b\theta+d\theta^2\) with \(c,b,d\in K\). It is not in \(K\).
The two possible finite valuations \(v(b\theta),v(d\theta^2)\)
have distinct nonzero fractional parts, so
\(a=v(\beta-c)\) has denominator three. Collect the resulting
distinct shells \(v(t-c)=a\). They are disjoint and include
all the zeros of \(X\).

Fix one shell and let \(A,B,Z\) be the nonzero leading Laurent
polynomials of \(X,S,z\), normalized separately. The coordinate
\(z\) cannot be identically zero since a nonconstant rational map
to \(x^3+y^3=n\) is impossible. The denominators have monomial
reductions. Let \(a_0,b_0\) be the widths of \(A,B\). They count
the zeros of \(X,S\) in the shell, so \(a_0\le6,\ b_0\le5\).
Both are multiples of three, as is the width of \(Z\), by the
weight denominator.

We claim \(a_0\le b_0\). Since the leading direction is \(O\),
\(x^2-xy+y^2\) has leading form three times the square of the
leading form of \(X\), using the same scaling. Reduce
\[
                    S(x^2-xy+y^2)=n-z^3.
\]
For \(3v_a(z)>e\) this gives a constant times \(A^2 B\) equal
to a nonzero constant, so \(a_0=0\). For \(3v_a(z)<e\) it gives
\(2a_0+b_0=3\,\mathrm{width}(Z)\), a multiple of nine. In
the indicated ranges this implies \(a_0\le b_0\).

In the remaining case the reduction is
\[
                      A^2 B + Z^3=\kappa                 \tag{2}
\]
after absorbing nonzero constants, over the algebraic closure
of the residue field. All exponents of \(Z\) are congruent
modulo three and none is divisible by three by \(3v_a(z)=e\).
Thus the right side minus \(Z^3\) is nonzero. For \(\ell,h\)
the extreme exponents of \(Z\) put
\(m=\max(0,h)-\min(0,\ell)\). Taking widths gives
\(2a_0+b_0=3m\).

Suppose \(a_0>b_0\). Then \(m\in\{2,4,5\}\). Thus \(Z\) has
all exponents of one sign, since otherwise \(m=h-\ell\) is
divisible by three. Invert the parameter if necessary to make
\(Z\) a polynomial with zero constant term. The minimum exponent
in \(A^2 B\) is now zero, so shifting \(A,B\) separately to
minimum exponent zero gives a polynomial identity (2) with
\(\deg A=a_0,\deg B=b_0,\deg Z=m\).
Differentiate (2). Since \(\kappa\ne0\), \(A,Z\) are coprime,
so \(A\mid Z'\). The derivative is nonzero since \(0<m<p\).
Hence \(a_0<m\), contradicting \(3m=2a_0+b_0\).

Summing the claim over the disjoint shells gives
\[
                        D=\deg X\le\deg S<D.
\]
This finishes the proof.
