# How often can the rotated secant have an integral pair sum?

Fix \(n\in\mathbb Q^\times\). Suppose **neither \(n\) nor \(-5n/4\)
is a rational cube**. This includes all integers congruent to \(2,3,6,7\)
modulo nine. Indeed \(-5n/4=(-5)^3 n/100\), and \(100\) is cube-free.

Write
\[
\begin{split}
 \Delta_n(g,z)&=(4z^3+5n)g^6-(4z^6+10nz^3+13n^2)g^3+(z^3-n)^3,\\
 S(g,z)&=\frac{27n g^4(n+z^3)}{\Delta_n(g,z)} .
\end{split}
\]
Here \(S\) is the returned pair sum in the [rotated secant](Dec26GURotateSecant.md).
Indeed substituting \(h=(z^3-n-2g^3)/(3g)\) gives
\(9g^3W=\Delta_n(g,z)\). The numerator is nonzero for rational
\(g\ne0\). An integral return requires an integer value of \(S\).

**Results on paper.** Fix any finite set of primes \(T\), possibly empty.
Consider the rational pairs with \(g\ne0,\ \Delta_n(g,z)\ne0\) and
\(S(g,z)\in\mathbb Z[T^{-1}]\).

1. Any fixed algebraic curve contains only finitely many of these pairs.
   In fact every geometrically irreducible curve over \(\mathbb Q\) with
   nonconstant \(S\) has **at least three distinct geometric poles** on
   its normalization. Every nonzero fiber of \(S\) is geometrically
   irreducible of genus at least two.
2. Assuming the external effective truncated Vojta inequality specified
   below, the set of pairs on the full plane is finite and computable.

The first result uses classical theorems and two finite computations.
The second has the additional external hypothesis. Neither result
decides whether a given \(n\) has a successful input, or applies to
arbitrary triples outside the secant image.

## Nonzero constant fibers

Let \(S=s\ne0\) and use \(G=g/s,\ L=z^3/n,\ a=n/s^3\). The equation is
\[
 Q(L,G)=a^2(L-1)^3-a(4L^2+10L+13)G^3+(4L+5)G^6-27aG^4(L+1)=0.
\]
We work over the algebraic closure in characteristic zero. A factorization
would give a rational function root in \(L\). This root would be a
polynomial in \(G\) since the leading coefficient is constant. Its
constant term is 1. A constant root fails, and comparing highest degrees
forces degree three and leading coefficient \(2/a\). Indeed for degree
\(h>0\) the highest candidates are \(3h,2h+3,h+6\), and when \(h=3\)
the leading coefficient \(c\) satisfies \(c(ac-2)^2=0\).

Substitute \(L=2G^3/a+uG^2+vG+1\). The coefficients at degrees
\(3,4,6,7\) force
\[
 av^3=27,\qquad auv^2=6v+18,\qquad
 a^2u^3+4auv-27au-27=0,\qquad au^2=27 .
\]
They are inconsistent. The last two give \(4auv=27\). The first and
last then imply \(v=16\), whereas the second gives \(v=24\).

Next \(Q(0,G)=5G^6-27aG^4-13aG^3-a^2\) has at least four simple roots.
In fact any repeated root would have \(10G^3=a(36G+13)\). Substitution
gives \((2G+1)(12G+7)=0\). The two possibilities have distinct \(a\),
namely \(1/4,1715/6912\), and the second derivative in \(G\) is nonzero
in each case. [Algebra of the fibers](Dec30QCPoleFiber.lean)

At each simple root the curve is smooth with \(L\) a local parameter.
Thus \(z^3=nL\) gives a connected cubic cover with at least four totally
ramified points. Riemann–Hurwitz gives \(2g_{\rm fiber}-2\ge-6+8=2\).
This proves the assertion on nonzero fibers.

## The pole curve and the diagonal rotation

Let \(C_n\) be the normalization of the plane nonic defined by the
homogenization of \(\Delta_n\), with coordinates \([g:z:w]\). Let
\(\omega\) be a primitive cube root of unity, and
\(\sigma[g:z:w]=[\omega g:\omega z:w]\). Over \(\sqrt[3]n\) we can scale
\(g,z\) by its reciprocal to obtain the curve \(C=C_1\), compatibly
with \(\sigma\).

A model for \(C\) adjoins \(m^3=M,\ z^3=L\) to the elliptic curve
\[
 E:\quad (4L+5)M^2-(4L^2+10L+13)M+(L-1)^3=0.
\]
Here \(m\) is the scaled first coordinate. We use the smooth projective
model of \(E\). The quadratic discriminant in \(M\) is
\(27(4L^3+8L^2+8L+7)\), with the cubic of discriminant
\(-2^4 3^3 17\). At its unique point over infinity \(L,M\) both
have poles of order two, and \(L/M\) tends to 2. Elsewhere \(L\)
has two simple zeros, and \(M\) has a simple pole over
\(L=-5/4\) and a triple zero at \(L=1,M=0\).
All these points are distinct. These facts follow from the displayed
equation, including \(M/(L-1)^3\to1/27\) at the triple zero.

The simple zeros of \(L\) and the simple pole of \(M\) prove independence
of their classes modulo cubes, even geometrically. The degree-nine
cover of \(E\) has ramification index three at the four places consisting
of the two zeros of \(L\), the simple pole of \(M\) and infinity.
At infinity one can adjoin a cube root of the ratio as an unramified
step. Hence \(2g_C-2=4\cdot3\cdot2=24\). This also proves geometric
irreducibility of the plane nonic since off the coordinate axes it
is the indicated cover and no axis is a component.

We need the same curve in characteristics \(11,23,41\). The discriminant,
the orders and the distinctness just checked persist there. More
explicitly the intermediate cover \(C_M\) adjoining \(m\) has genus
three by Riemann–Hurwitz. Put
\[
                   L=1+2m^3+mu .
\]
On substituting, the equation of \(E\) becomes \(m^3\) times
\[
                   u^3+2m^2u^2-18mu-27m^3-27=0.                \tag{1}
\]
This irreducible plane quartic is smooth since its arithmetic genus is
already three. The argument works over all three residue fields as well.
At its two points at infinity \(O=[0:1:0]\), \(P=[1:0:0]\) in
coordinates \([m:u:w]\), the function \(L\) is respectively a unit
of value \(-5/4\) and has a pole of order six. The six finite zeros
of \(L\) are simple since the \(M\)-cover is unramified there.
Thus adjoining \(z^3=L\) gives good reduction at each prime.
Indeed on the smooth quartic model this equation is étale away from
the simple zeros and the pole, smooth over the simple zeros, and
étale at \(P\) after using \(z/m\) there.
[Model and chart algebra](Dec30QCPoleModel.lean)

Also \(C\) is nonhyperelliptic in characteristic zero. The pullbacks
of canonical differentials of the plane quartic distinguish general
points with distinct images there. If \(C\) were hyperelliptic its
canonical map would identify the two points of each general
hyperelliptic pair, so the degree-three map to the quartic would
factor through a map of degree two.

## How a curve with few poles would force torsion

The plane numerator of \(S\) is \(27n g^4(z^3+n w^3)w^2\).
At **every point on \(C_n\) above a zero of this numerator**, the
action of \(\sigma\) agrees with some Galois conjugation of that point.
We check the branches explicitly.

* At \(g=0,\ z^3=nw^3\), use \(P_0=g/z,\ R=w/z\). There are three
  branches, labeled by the limiting slope
  \((1-nR^3)/P_0=3\omega^j\) from the tangent cone. The rotation
  fixes this slope and sends \(R\) to \(\omega^{-1}R\). Over
  \(\mathbb Q(\omega)\), conjugating \(\sqrt[3]n\) to
  \(\omega\sqrt[3]n\) gives this action.
* At finite \(z^3=-nw^3\) the quotient coordinate \(M\) equals
  \(8\) or \(-1\), so \(g/z\) lies in \(\mathbb Q(\omega)\). The
  same conjugation works.
* At \([1:0:0]\) the three tangent directions have
  \((z/w)^3=-5n/4\). The rotation permutes these as conjugation over
  \(\mathbb Q(\omega)\) since \(-5n/4\) is a noncube.
* The other infinity points have \(z^3=2g^3\). Each is a cusp with
  one branch, fixed by \(\sigma\). In the chart \(g=1\) the restriction
  to \(w=0\) is \(z^3(z^3-2)^2\), with coefficient of \(w^3\) equal
  to \(-27n\) at each root of \(z^3=2\).

These are all the singularities of the nonic. The four ordinary triple
points and three cusps account for \(4\cdot3+3=15\) in the genus
drop from 28 to 13.

Let \(\Gamma\) be a geometrically irreducible plane curve over
\(\mathbb Q\) on which \(S\) is nonconstant. Suppose it has at most
two geometric poles on its normalization. Each pole then has residue
degree at most two. None lies over a zero of the numerator. The only
case from the list needing care is the rational point \([1:0:0]\).
On a branch of \(\Gamma\) there let \(h\) be the smaller of the
orders of \(z,w\) in the chart \(g=1\). The numerator vanishes to
order at least \(5h\), and the denominator has order \(3h\) unless
the leading direction satisfies \(4z^3+5nw^3=0\). That direction
would require a cubic root in degree at most two.

There is at most one rational affine point of the nonic. In fact it
has to satisfy \(g=2z,\ n=3z^3\). To see this take
\(w_0=z/g,\ q=(z^3-n)/g^3\). Then
\[
  q^3-13q^2+(36w_0^3-5)q+9w_0^3-27w_0^6=0,
\quad
 (9w_0^3-4q-1)^3+(4q+1)^3=(3w_0(q+1))^3 .
\]
Fermat's last theorem at three, followed by the noncube hypothesis,
gives the claimed point.
[Scaling](Dec30QCTrigonal.lean) · [Rational point proof](Dec30QCPoleRat.lean)

Restrict the homogeneous equation of \(\Gamma\) to \(C_n\).
Its zero divisor is linearly equivalent to a multiple of a plane
section. The part above numerator zeros is invariant under \(\sigma\)
by the Galois check. The remaining part is exactly the sum of the
poles of \(S\) pushed to the nonic with their orders. Indeed the nonic
is smooth at those images, and intersection multiplicity equals the
sum of the orders of its equation on the branches of \(\Gamma\).

It follows that the remaining part is \(eD\), with \(e>0\) and \(D\)
a rational effective divisor of degree one or two. For a conjugate
pair the orders agree, and two rational poles have the same image by
the uniqueness above. Since the plane section class is invariant,
\[
                          U=[\sigma D-\sigma^2 D]                   \tag{2}
\]
is torsion on the Jacobian of \(C_n\). We next show \(U=0\) for every
rational effective \(D\) of those degrees for which \(U\) is torsion.
This is impossible for our \(D\). Otherwise nonhyperellipticity would
give \(\sigma D=\sigma^2D\) as effective divisors. Every point of
its support is affine with \(g\ne0\), hence has orbit of length three.

## A common torsion exponent

Scale from \(C_n\) to \(C\), keeping the notation \(D,U\). For each
\(p=11,23,41\) choose a place where \(\sqrt[3]n\) lies in an extension
of \(\mathbb Q_p\) with residue field \(\mathbb F_p\). Indeed cubing
is bijective on the units for these primes. After scaling by a power
of \(p\), either the cube root is local or its valuation forces a
totally ramified cubic extension. Adjoining \(\omega\) then adds
only an unramified quadratic extension. The scaled \(D\) specializes
to a rational effective divisor over \(\mathbb F_p\), and \(U\)
specializes to a class on which Frobenius acts by negation.
[Katz's injectivity theorem, as stated in Siksek, Theorem 37](https://samirsiksek.github.io/siksek.github.io/modcurves2.pdf#page=28)
applies to torsion since the ramification degree is at most three,
strictly less than \(p-1\).

The group rotating \(m,z\) independently on \(C\) has order nine.
For \(i=M,L,LM\) let \(C_i\) adjoin the cube root of \(i\) to \(E\),
and \(\pi_i:C\to C_i\) be the degree-three quotient. Their genera
are \(3,4,5\) by the respective branch counts \(2,3,4\) on \(E\).
The fourth degree-three quotient is by \(\langle\sigma\rangle\)
and kills \(U\) under pushforward. Thus
\[
                   3U=\sum_{i=M,L,LM} \pi_i^*\pi_{i*}U .            \tag{3}
\]
Indeed pullback after pushforward sums over the subgroup. The four
subgroup sums add to three times the identity plus the full group
sum, which kills \(U\).

Work now over \(\mathbb F_p\). The projection of the reduced \(U\)
to \(J(C_i)\) lies in
\(A_i=(\sigma-\sigma^2)J(C_i)\), using the induced order-three
automorphism. One can subtract a multiple of any geometric
ramification point of \(C_i\to E\) from the projected divisor before
applying \(\sigma-\sigma^2\). This makes it degree zero and gives the
same class. Frobenius preserves \(A_i\) because it exchanges the two
rotations. Up to isogeny \(J(C_i)\) is the product of \(J(E)\) and
\(A_i\). Indeed \(1+\sigma+\sigma^2\) is pullback after pushforward to
\(E\), and \((\sigma-\sigma^2)^2=1+\sigma+\sigma^2-3\). These identities
also give the decomposition on rational Tate modules.

Let \(F\) be Frobenius, \(P_i(t)=\det(1-tF\mid V_\ell A_i)\), with
\(\ell\ne p\). The order of the projected class divides
\(\#\ker(1+F)=P_i(-1)\) since \(1+F\) is separable. For
\(c_j=\#C_i(\mathbb F_{p^j})-\#E(\mathbb F_{p^j})\) the usual
[Jacobian and Weil polynomial identities](https://ritzenth.pages.math.cnrs.fr/web/cours/main.pdf#page=84)
give
\[
                    P_i(t)=\exp\left(\sum_{j\ge1}c_j t^j/j\right).
\]
Odd \(j\) give \(c_j=0\), since cubing is bijective and every base
point has exactly one rational point above it, including the branch
points. Thus \(P_i(-1)=P_i(1)\). Using reciprocity and dimensions
\(2,3,4\) gives the following orders in sequence.
\[
\begin{split}
 M  &\quad 1+p^2+c_2/2,\\
 L  &\quad 1+p^3+(p+1)c_2/2,\\
 LM &\quad 1+p^4+(p^2+1)c_2/2+(2c_4+c_2^2)/8.
\end{split}
\]

The [finite-field count](Dec30QCPoleCount.cpp) gives the following
differences. It enumerates \(L\), solves the quadratic in \(M\), and
adds the fiber size minus one. A unit contributes 2 for a cube and
\(-1\) otherwise. Ramification contributes zero. The triple zero
uses the leading unit \(1/27\).

| \(p\) | \(j\) | \(\#E\) | \(c_j(M)\) | \(c_j(L)\) | \(c_j(LM)\) |
|---:|---:|---:|---:|---:|---:|
| 11 | 2 | 135 | −28 | 12 | −8 |
| 11 | 4 | 14715 | 92 | 192 | 376 |
| 23 | 2 | 495 | 74 | 96 | 64 |
| 23 | 4 | 279675 | −622 | −192 | 580 |
| 41 | 2 | 1755 | 2 | 84 | 130 |

Consequently the three summands of (3), in order, have orders
dividing respectively
\[
      \gcd(108,567)=27,\quad
      \gcd(1404,70686)=54,\quad
      \gcd(14256,297459)=27 .
\]
For this inference one can reduce the subgroup sums on \(J(C)\)
itself. Each rotation extends at good reduction, and in the special
fiber the sum factors through the projection just used. Injectivity
on torsion now gives
\[
                              162 U=0 .                             \tag{4}
\]
[Order calculations and transfer arithmetic](Dec30QCPoleTransfer.lean)

## The rank test at 11

Reduce at \(11\) with the above choice of place. All rational
effective divisors of degree at most two on the special fiber are
supported over \(K=\mathbb F_{121}\). The
[rank calculation](Dec30QCPoleRank.cpp) uses \(K=\mathbb F_{11}[r]\)
with \(r^2=2\) and \(\omega=5+10r\). The action on \((m,u,z)\)
is \((\omega m,\omega^2u,\omega z)\). There are 123 points over \(K\),
of which 9 are defined over the prime field. Thus we check 9 divisors
of degree one and \(9\cdot10/2+(123-9)/2=102\) of degree two.

Let \(H\) be twice the sum of the six points over \(O,P\). Their
pole orders for \(m,u,z\) are \((1,2,0)\) and \((2,1,2)\), respectively.
Use \(k=16\) in degree one and \(k=30\) in degree two. A basis of
\(\mathcal L(kH)\) consists of
\[
 m^a u^b z^c,\quad a,b\ge0,\quad 0\le c\le2,\quad
 \min(a,b)\le1,\quad a+2b\le2k,\quad 2a+b+2c\le2k .
\]
The bounds give membership, and independence follows from the leading
monomial \(m^2u^2\) of (1) and the cubic extension. At fixed \(c\)
the rows \(a=0,\ a=1,\ a\ge2\) with \(b=0,\ a\ge2\) with \(b=1\)
have sizes \(k+1,k,k-c-1,k-c-2\), respectively. The total
\(12k-12\) is the Riemann–Roch dimension.

Write \(B=\sigma\bar D,\ B'=\sigma^2\bar D\), with \(\bar D\) the
reduced divisor in the sense of specialization, retaining multiplicity.
Here \(B'\) is the conjugate of \(B\) under the finite field Frobenius.
Set
\[
       W=\mathcal L(kH-162 B),\qquad
       V=\mathcal L(kH-162 B').
\]
Both dimensions are \(d=18,24\) for degree one and two respectively,
again by Riemann–Roch. If (4) holds then over the algebraic closure
multiplication by a rational function gives an isomorphism
\(R:W\to V\). For any \(f,g\in W\) with \(f\ne0\), the product map
\[
          V\times V\longrightarrow\mathcal L(2kH),\qquad
                      (x,y)\longmapsto fx+gy
\]
cannot have rank \(2d\), since \(f(Rg)=g(Rf)\).
It suffices to show rank \(2d\) **after evaluation** as sections at
the 123 points. Rank over \(K\) persists over the algebraic closure.
[Indices, dimensions and rank obstruction](Dec30QCPoleRank.lean)

Here are details for replicating the exact matrices.

* Order the monomials lexicographically by increasing \((a,b,c)\).
  Compute \(W\) by imposing the vanishing of the local coefficients
  through degree \(162e-1\) at each point of multiplicity \(e\) in
  \(B\). Row reduce from the left. In order of free columns use one
  kernel vector for each, with the corresponding unit vector as its
  free coordinates. Conjugating the coefficients gives the basis of \(V\).
* At affine points use \(m-m_0\) as parameter if the partial in \(u\)
  of (1) is nonzero, and \(u-u_0\) otherwise. No affine point over
  \(K\) here has \(z=0\), so the equation for \(z\) lifts uniquely.
* At \(O\) use \([t:1:t^2h]\), at \(P\) use \([1:t:t^2h]\), in the
  quartic coordinates. Substitution in its homogenization and division
  by \(t^2\) give equations with simple initial roots \(h(0)=-2,2/27\).
  At \(O\) the equation for \(z\) is
  \(z^3=1+18/h+27/h^2+27t^3h\).
  At \(P\) use \((z/m)^3=2+t^3h+t^6h^3\).
  Multiply each monomial by \(t^{2k}\) at either type of point to get
  local section coefficients.
* Choose \(f,g\) with coefficient vectors
  \((1,\alpha,\ldots,\alpha^{d-1})\) in the basis of \(W\), using
  \(\alpha=2+r,7\), respectively. Evaluate both and each basis element
  of \(V\) by the degree-zero local coefficient. The rows are their
  \(2d\) pointwise products.

| Degree | Divisors with \(B=B'\) | Full product rank | Divisors of full rank |
|---:|---:|---:|---:|
| 1 | 1 | 36 | 8 |
| 2 | 2 | 48 | 100 |

This exhausts the list, forcing \(B=B'\) in every possible case of
(4). Thus \(U\) reduces to zero and is itself zero by injectivity.
This finishes the proof of the three-pole assertion.

## Finiteness

For nonconstant \(S\), apply [Siegel's theorem in the form of Theorem
1.1 here](https://arxiv.org/pdf/0905.0418#page=1) on the normalized
curve. For a nonzero constant fiber use Faltings's theorem, recalled
there as well, by the genus bound above. Singular points are a finite
set and a component not defined over \(\mathbb Q\) can contain rational
points only in its intersection with a distinct conjugate. This proves
the first result.

For the second result **assume** the
[effective truncated Vojta inequality, Theorem A](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L212-L251).
Only rational points are needed. The external proof has not been
checked here.

Blow up the four ordinary triple points and three cusps of the nonic.
Its strict transform \(D_*\) is now smooth. With \(H_0\) the plane
class, and \(E_i,F_j\) the exceptional curves in the two groups, the
log canonical class is
\[
 K+D_*=6H_0-2\sum_i E_i-\sum_j F_j .
\]
It is big. The quartic \(g^2 w^2\) has at least the required
multiplicities, leaving a free class \(2H_0\). Resolve the rational
map \(S\) to \(\mathbb P^1\) by further point blowups. Retain just the
strict transform of \(D_*\) as boundary. The new log canonical class
is the pullback of the old one plus an effective divisor since the
old boundary is smooth. The boundary maps entirely to infinity.

Spread this model and the morphism out away from finitely many
primes. Include them and \(T\) among the excluded places. For any of
the input pairs under consideration the lift has zero truncated
contact count, since its image reduces to a finite value. Theorem A
with degree one now puts all such points in a proper closed subset
apart from points of bounded height. Apply the first result to the
images of its curve components.

For clarity, the effective form also gives an algorithm, with no
claim of practicality. On a smooth projective model write \(B\) for
the big log canonical class and \(H'\) for a very ample class. Choose
\(m>0\) with a nonzero section \(e\) of \(mB-H'\), using bigness.
Present \(h_B=\ell h_{H'}-h_{\ell H'-B}\) using monomials for
\(\ell H'\) and a generating system for \(\ell H'-B\), with \(\ell\)
sufficiently large. Products of \(m\) of the latter sections with
\(e\) and one coordinate for \(H'\) are restrictions of homogeneous
polynomials of degree \(m\ell\) by Serre vanishing. These data can be
found by linear algebra and increasing the integers until the
generation and restriction tests succeed. Away from the zeros of
\(e\) the polynomial height bound then gives
\[
           m h_{\ell H'-B}+ h_{H'}\le m\ell h_{H'}+O(1)
\]
with computable constant from the coefficients. Take \(A=H'\)
and \(\epsilon=1/(2m)\) in Theorem A. This bounds the embedding
height effectively outside the computed closed set and the zeros of
\(e\). On the normalizations of the remaining plane curves apply
the same procedure with boundary the reduced pole divisor in the
nonconstant case and empty boundary on nonzero constant fibers.
In both cases the log canonical class has positive degree. The new
exceptional sets are finite and the singular and conjugate
intersections can be handled separately.

## Checks

The Lean files below were checked in Lean 4.33.1. The axiom checks
use only `propext`, `Classical.choice` and `Quot.sound`. These files
verify the indicated algebraic pieces. The geometry, arithmetic
arguments and finite computations above are outside Lean.

* `Dec30QCTrigonal` checks the scaling used for the rational pole.
  It also contains algebraic identities for the depressed cubic and
  its coordinate changes, which the torsion argument does not need.
* `Dec30QCPoleRat`, `Dec30QCPoleModel` and `Dec30QCPoleFiber` import
  `Dec30QCTrigonal`.
* `Dec30QCPoleTransfer` and `Dec30QCPoleRank` use only Mathlib.

The two exact checks use standard C++17, assertions enabled, and no
third-party dependencies. For example, with fresh output filenames
one can run the following.

```sh
g++ -std=c++17 -O2 Dec30QCPoleCount.cpp -o /tmp/qc30_pole_count
/tmp/qc30_pole_count
g++ -std=c++17 -O2 Dec30QCPoleRank.cpp -o /tmp/qc30_pole_rank
/tmp/qc30_pole_rank
```
