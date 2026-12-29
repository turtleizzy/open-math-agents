# Integral reduction of regular maps between three-cube surfaces

Write \(U_a:x^3+y^3+z^3=a\), and let \(E\) be the smooth Fermat
curve at infinity, with origin \((1:-1:0)\).

## Statement

Let \(a,b\) be nonzero rationals and \(f:U_a\to U_b\) a **dominant
regular** map over the rationals. Let \(d\) be the maximum degree of
the three coordinate polynomials after reducing powers of \(z\) to
exponents at most two by the source equation. The following are
necessary conditions.

1. For each nonzero coefficient \(A\) of a monomial of total degree
   \(j\) in any of these three polynomials and each prime \(p\ne3\),
   $$
              3v_p(A)+jv_p(a)\ \ge\ v_p(b).
   $$
   Some coefficient of degree \(d\) attains equality at each such
   prime. In particular
   $$
                b/a^d\in 3^{\mathbb Z}\mathbb Q^{\times 3}.
   $$
   For a self-map with \(v_p(a)\not\equiv0\bmod3\) somewhere away
   from three, this forces \(d\equiv1\bmod3\).

2. At three there is an integral model after a finite field
   extension and a change of coordinates specified below.
   For \(v_3(a),v_3(b)\in\{0,1\}\), the map sends **every**
   three-adically integral rational point of \(U_a\) to a
   three-adically integral point of \(U_b\). If instead
   \(v_3(b)=2\) and \(v_3(a)\in\{0,1\}\), no such dominant map
   exists when the source has a point over \(\mathbb Z_3\).

3. For a nonzero integer \(n\) with \(9\nmid n\), any dominant
   regular self-map of \(U_n\) preserves integrality at three
   and at every prime away from \(n\). In particular any such map
   on \(U_3\) sends integer triples to integer triples. The possible
   losses of integrality for other \(n\) in this range are confined
   to primes other than three dividing \(n\).

These claims concern arbitrary pole degrees and include nonproper
maps. They leave open the construction of a map and rational input
whose image is an integer point at every admissible target. They also
give no obstruction to individual integral triples. The motivation
for studying nonproper maps is that they exist geometrically on the
triple cover of the complement of a smooth plane cubic. See
[Miyanishi, §4](https://ir.library.osaka-u.ac.jp/repo/ouka/all/12651/ojm22_02_11.pdf#page=15)
and [Dubouloz and Palka, p. 2](https://arxiv.org/pdf/1701.01425#page=2).
The existence of those complex maps alone gives no rational descent.

## Local coordinates

Work over a finite extension of \(\mathbb Q_p\) containing
\(s_a^3=a, s_b^3=b\), and use the valuation normalized by \(v(p)=1\).
Divide the input by \(s_a\), the output by \(s_b\). At \(p\ne3\)
keep the ordinary compactification with equation
\(F(x,y,z)=w^3\), where \(F=x^3+y^3+z^3\).
For \(p=3\), also adjoin \(c^3=1/4,\lambda^4=3\), and on
the normalized affine surface use
$$
      u=\lambda^2(x+y),\qquad v'=\lambda(x-y),\qquad
      t=z+c(x+y).
$$
The projective equation in this case is
$$
  H(u,v',t)=t^3+c^2u^2t-c\lambda^2ut^2+u(v')^2/4=w^3 .       \tag{1}
$$
In particular the left side is monic in \(t\).
In residue characteristic three, the boundary is smooth by the
partial derivatives with respect to \(t,v',u\), in that order.
The special surface is geometrically integral and rational. On
\(u=1\), \((w-t)^3=\bar c^2 t+(v')^2/4\), and \(u=0\)
contains no surface component. The special surface can be singular
away from the boundary. At the other primes the surface is a smooth
cubic, hence geometrically rational, and the boundary is smooth too.

**Local claim.** In these coordinates every normalized map has
integral coefficients after reducing the third variable to exponents
at most two. At least one coefficient of highest total degree is a
unit. The degree is unchanged by the linear changes on either side,
since the degree filtration of the affine coordinate ring and its
inverse images are preserved.

## A boundary fact

For a homogeneous cubic \(H\) over an algebraically closed field
with \(D:H=0\) smooth, let \(Y:H=w^3\).
Let an integral curve \(C\) on \(Y\), outside \(D\) generically,
meet \(D\) only at \(P\) and possibly at \(Q\), and suppose
\(P\) occurs. If \(Q\) is torsion on \(D\) with a flex as origin,
then \(P\) is torsion too.

Indeed projection dropping \(w\) is finite, including in characteristic
three. Its plane image is an integral curve, and its intersection
divisor on \(D\) has positive coefficient at \(P\) and support in
\(\{P,Q\}\), since a point over \(D\) must have \(w=0\).
A plane curve of degree \(r\) cuts a divisor linearly equivalent to
\(3r\) times the origin. Thus \([i]P+[j]Q=0\) with \(i>0\)
and \(j\ge0\). This proves the fact without any restrictions on
intersection multiplicities, separability or the singularities of
\(Y\) off \(D\).

## No common zero at the generic point of the special boundary

Let \(R\) be the valuation ring above, \(\pi\) its uniformizer and
\(k\) the finite residue field. Denote the common projective model
by \(\mathcal X\) and its boundary by \(\mathcal E\). In this
argument \(H\) also denotes the ordinary Fermat form away from three.
Use the coordinates of the local claim. On the generic fiber the
map induces a nonconstant map \(\chi\) on the elliptic boundary.
Indeed a generator of the trivial logarithmic canonical bundle has
no zero and a simple pole at the boundary. Its pullback is nonzero
by dominance and characteristic zero. It has at most a simple pole
there and is regular elsewhere. Therefore the pullback is a nonzero
constant multiple of the generator. A constant boundary image, or
an image in the affine locus, would give zero residue. This is also
the argument of [the fixed-map note](regular_map_denominators.md).

As a map of the original Fermat curve over the rationals, \(\chi\)
is an integer multiplication other than zero followed by a translation.
One can also see the integer assertion by differentiating the
endomorphism after subtracting its value at the origin. Its multiplier
is rational and preserves the complex period lattice, so is an integer.
In the new coordinates the same description holds with the transported
origin. The boundary is a smooth proper elliptic curve over \(R\)
with a section. The translation and the multiplication extend, and
multiplication by a nonzero integer is finite in every characteristic,
including when inseparable. Hence the special boundary map is
nonconstant.

Homogenize the reduced coordinate polynomials to degree \(d\).
Call the resulting polynomials \(F_1,F_2,F_3\). Let \(h\ge0\) be
the least integer clearing all coefficients by \(\pi^h\). Use the
four sections
$$
         \pi^hF_1,\quad\pi^hF_2,\quad\pi^hF_3,\quad\pi^h w^d.
                                                               \tag{2}
$$
They have no common divisor along \(\mathcal E\), because a nonzero
degree-\(d\) part reduced in the third variable cannot vanish on
\(H=0\). For the same monic-division reason they have no common
divisor along the special surface. At the generic point \(\eta\) of
\(\mathcal E_k\), the local ring \(A\) of \(\mathcal X\) is
regular of dimension two, with parameters \(\pi,w\) in a suitable
affine chart. Its residue field is \(L=k(\mathcal E_k)\). The last
section in (2) shows that there is no other possible common
divisorial zero in this local ring.

Consider the closure of the graph over \(\operatorname{Spec} A\)
inside its product with \(\mathcal X\) over \(R\). The graph is
proper and birational over the regular local surface. The fiber over
the closed point is connected by the connected-fiber theorem for a
proper birational map to a normal scheme. It is a closed subscheme of
\(\mathcal X_L\). Its reduced geometric curves are rational. In fact
[resolution by point blowups](https://stacks.math.columbia.edu/tag/0C5H)
gives a proper surjection onto this graph, with geometric exceptional
components rational. Every geometric curve in the closed fiber is
dominated by one of those components. In particular the graph fiber
contains no component lying in the smooth elliptic boundary.

The graph fiber contains the boundary point
\(P=\bar\chi(\eta)\). This point has infinite order over
\(\overline L\), since it is the image of the generic point under a
nonconstant map and all torsion points are algebraic over \(k\).
The only other possible boundary point of this fiber is a constant
point \(Q\) over \(\bar k\). To see this, the pullback of the target
boundary is locally principal and nonzero on the integral graph.
Every point of its support lies on a codimension-one component.
None is an exceptional curve, as established above. Away from the
closed point the only possible components are over \(w=0\) and,
if \(h>0\), over \(\pi=0\). The first gives the section just
described. In the second case (2) on the special surface gives a
rational map into the boundary. This is constant, since the special
surface is geometrically rational. Each of these two components
specializes to its stated point by properness, since the two branches
of the local base are regular curves.

If the fiber has positive dimension, one of its curves must pass
through \(P\) by connectedness. After extending the residue field
this contradicts the boundary fact, as \(Q\) is torsion. Thus the
graph is quasi-finite, hence finite by properness, and is an
isomorphism by normality. In particular (2) has no common zero at
\(\eta\). Indeed in an affine chart of the target containing the
image of the closed point, the corresponding section divides the
other three in \(A\). A nonunit factor would contradict absence of a
common divisorial zero.

It follows that some degree-\(d\) coefficient of a scaled polynomial
\(\pi^h F_i\) is a unit. If \(h>0\), the special rational map is
constant in the boundary and is defined at \(\eta\), contradicting
its value \(P\) there. Thus \(h=0\), proving the local claim.

## Arithmetic consequences

At \(p\ne3\), each normalized coefficient is
\(As_a^j/s_b\). The local claim now gives part 1. Taking valuations
prime by prime and using that minus one is a cube gives the rational
cube-class assertion.

For the three-adic assertions let \(x,y,z\) now denote the original
rational coordinates, let \(e=v_3(a)\) be \(0,1\) or \(2\), and
put \(A=x+y, B=x-y, T=x+y+z\). In the coordinates of (1) after
division by \(s_a\), integrality is exactly
$$
   v_3(A)\ge e/3-1/2,\quad v_3(B)\ge e/3-1/4,\quad
   v_3(T+(c-1)A)\ge e/3 .
$$
Here \(v_3(c-1)=1/3\), by the Eisenstein equation obtained by
translating \(4c^3=1\) by one. Thus the last inequality tests
\(v_3(T)\) and \(1/3+v_3(A)\) separately, since they cannot be
equal when finite. For \(e=0\) these are precisely the ordinary
integral triples. For \(e=1\) they require ordinary integrality and
\(3\mid B,T\). On an integral point at this level all three cube
residues modulo nine have the same nonzero sign, so these extra
conditions are automatic. For \(e=2\) they require all three
coordinates divisible by three, impossible at a level of valuation
two. Polynomial evaluation in the integral model proves parts 2 and 3.

The change of variables, the numerical valuation tests and the
prime-to-three coefficient implications are the algebraic steps.
The geometric argument and the valuation-field identifications above
are paper proofs.

## Verification scope

[The model and valuation checks](Dec29AGITransfer.lean) verify the
coordinate identity, reduced chart, boundary derivatives, elementary
torsion implication, finite valuation comparisons, ordinary integral
residue implications and the prime-to-three numerical formulas.
[The cube-class check](Dec29AGICube.lean) verifies the global implication
from the prime-to-three valuation congruences. Neither file formalizes
the geometric extension argument.
