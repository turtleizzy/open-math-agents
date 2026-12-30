# Unit pair sums and a generator with cube denominator prime to three

Fix an arithmetic progression of positive integers in any one of the seven
allowed residue classes modulo nine. A positive lower proportion of its
members \(n\) have the following properties for a sign \(\epsilon\) fixed
on the progression.

* The curve \(x+y=\epsilon,\ x^3+y^3+z^3=n\) with its point at infinity
  as origin has rational group **infinite cyclic**.
* Either rational generator gives a triple of exact common denominator
  \(q^3\), with \(3\nmid q\). The denominator of \(z\) divides \(q^2\).
  On this plane an integral triple exists if and only if \(q=1\).
  Passing from three times the generator back to the generator removes
  all factors of three when \(3\nmid n\) or \(9\mid n\).
  When \(3\parallel n\), doubling and returning has this property.
  At all other primes the final denominator divides the initial one.
* For \(3\nparallel n\), one can also prescribe one or two additional
  primes outside six times the progression modulus to avoid in \(q\).
  One of the primes can instead be two if the progression admits even \(n\).

Here \(3\nparallel n\) means that the valuation at three differs from one.
The proportion may depend on the progression and additional primes.
This is a result about rational points. It does not show \(q=1\) or that
an arbitrary individual level has such a generator.

The [Lean calculations](Dec29AGIUnit.lean) check the coordinate changes,
denominator test, local polynomial and residue calculations and the
inequalities for extracting generators from the average counts.
The group, density and number field arguments are on paper. In particular
the proof uses the external results on [weak BSD and finiteness of the
Tate–Shafarevich group over the rationals](https://math.mit.edu/~drew/openai-bsd/).
We use the rank equality only for parity via the functional equation and
use finiteness with the nondegenerate alternating Cassels–Tate pairing.
These results are external to the local Lean file.

The construction for \(3\parallel n\) uses a comparison of two different
two-descent problems over a common pure cubic field. Compare the
[prime pair sum method](Dec26ThuePrimePairSum.md) at \(n=27m\) and the
[density-one result for those levels](Dec26ThuePairSumDensity.md).
Here the varying level can lie in **any** admissible progression. The
component to be reached is at three. At \(3\nparallel n\) a direct count
of three-isogeny classes with prescribed local exclusions suffices.

## The integral model

Take \(m=\epsilon n\) with \(m\equiv0,1,2,-3\bmod9\), choosing \(\epsilon=1\)
when \(9\mid n\). Work first at level \(m\) with pair sum one, then multiply
the three entries by \(\epsilon\). Write \(H=1-4m\). In order the four
residues of \(H\) modulo nine are \(1,6,2,4\). The models are
\[
 E:\ Y^2=X^3-432H,\qquad
 v^2+v=u^3+27m-7,\qquad X=4u,\quad Y=4(2v+1).
\]
Use
\[
              x=(5+v)/9,\quad y=(4-v)/9,\quad z=-u/3 .
\]
Indeed \(X=-12z,\ Y=36(x-y)\). This invertible projective linear
change on the plane takes the point at infinity to the Weierstrass
origin. The long model has integer coefficients. At three the short
model is minimal since its discriminant has valuation \(9\) or \(11\).

For a rational point write \(u=a/q^2,\ v=b/q^3\) with \(q>0\) and
\((b,q)=1\). These exponents follow by comparing negative valuations
in the long equation. Away from three the exact common denominator has
valuation \(3v_p(q)\) and the denominator of \(z\) has valuation at most
\(2v_p(q)\). The points with integral coordinates on the plane at three
are precisely those reducing to the singular point \((0,0)\) of the
short model, i.e. those outside \(E_0(\mathbf Q_3)\). In fact \(3\mid u\)
at an integral affine Weierstrass point implies
\[
                  (2v+1)^2=4u^3-27H\equiv0\bmod27 ,
\]
so \(9\mid 2v+1\). Conversely integrality on the plane gives the claimed
reduction by the inverse map.

The Lean theorem 'lift' checks the numerator statement directly. From
\(b^2+bq^3=a^3+(27m-7)q^6,\ 3\mid a,\ (b,q)=1\) it obtains integers
\(A,B,C\) with
\[
 9A=5q^3+b,\quad 9B=4q^3-b,\quad 3C=-a,\quad
 A+B=q^3,\quad A^3+B^3+(Cq)^3=m(q^3)^3 .
\]
Moreover \(q^3\mid tA\) forces \(q^3\mid t\). In particular the first
coordinate of this triple over \(q^3\) already has exact denominator
\(q^3\).

The filtration at infinity of an integral Weierstrass model is preserved
by multiplication by integers. This follows directly from the integral
formal group in the parameter \(-u/v\), of valuation \(v_p(q)\) when the
latter is positive. Thus at \(p\ne3\) each multiple of a generator
retains at least the denominator exponent of the generator. At three
we will put the generator outside \(E_0\). Multiples in \(E_0\) have a
pole on the plane there. These facts imply all the denominator claims
once the group and its component at three are established.

## Component at three

Every point outside \(E_0\) has \(X=12w,\ Y=36d\) over \(\mathbf Z_3\)
and satisfies
\[
                        3d^2=4w^3-H .
\]
In all cases \(w\equiv H\bmod3\). When \(H\equiv1,6,2\bmod9\) one has
\(d\) a unit by reduction modulo nine. Such points exist by taking
\(w=1,0,-1\) respectively and extracting a square root of a unit
congruent to one modulo three. Two such points with the same \(d\bmod3\)
give the same component. For distinct \(w,w'\) the slope for their
difference is \(3(d+d')/(w-w')\), of valuation at most zero. Thus the
resulting \(X\) has valuation at most zero. Equal \(w\) forces equality
of the two points with this choice of sign. Doubling has slope \(6w^2/d\)
divisible by three, so twice such a point is again outside \(E_0\).
This gives exactly three components.

For \(H\equiv4\bmod9\), \(w\equiv1,\ d\equiv0\bmod3\). The point with
\(d=0,\ w^3=H/4\) exists since the right side is one modulo nine.
All the singular reductions give the same component. For distinct \(X,X'\)
the slope for the difference is
\[
                 \frac{X^2+XX'+X'^2}{Y-Y'} .
\]
The numerator has valuation three since \(w^2+ww'+w'^2\equiv3\bmod9\).
The denominator has valuation at least three. For equal \(X\), either
the difference is zero or one uses the doubling slope \(6w^2/d\), of
valuation at most zero when defined. This gives exactly two components.
Here we use the usual subgroup of smooth reduction on a minimal model.
Its quotient by the formal group has order three in both cases, the
number of smooth points of the cuspidal cubic over \(\mathbf F_3\).

In all families below \(E(\mathbf Q)\) is torsion-free after discarding
finitely many parameters. The coefficient \(-432H\) has valuation four
at two, excluding rational two-torsion. The three-division polynomial
\(3X(X^3-1728H)\) excludes three-torsion unless \(-432H\) or
\(-3(-432H)\) is square. This leaves only finitely many exceptions
since outside a fixed finite set \(H\) will be squarefree. The same
argument for three-torsion applies to \(J:Y^2=X^3+16H\).
For a prime \(l\ge5\) choose a good prime \(p\equiv2\bmod3,\ p\equiv1\bmod l\)
by Dirichlet's theorem. Bijectivity of cubing gives \(\#E(\mathbf F_p)=p+1\),
excluding rational \(l\)-torsion by good reduction.

## Three-isogeny classes for \(H\equiv1,6,2\bmod9\)

Use \(\phi:J\to E\) given on the usual affine open by
\[
       (U,V)\longmapsto
       ((U^3+64H)/U^2,\ V(U^3-128H)/U^3).
\]
Its image over \(\mathbf Q_3\) is in \(E_0\). Indeed \(U=0\) gives the
origin and a pole of \(U\) gives a pole of the first output. Positive
valuation of \(U\) also gives a pole, since \(v_3(H)\le1\). For \(U\) a
unit a singular reduction would require \(U\equiv-H\bmod3\).
For \(H\equiv1,2\bmod9\) this gives \(U^3+16H\equiv6\bmod9\), impossible
for \(V^2\). For \(H\equiv6\bmod9\) it contradicts the unit condition.

Write \(c_p(\phi)=\#(E(\mathbf Q_p)/\phi J(\mathbf Q_p))/\# J[\phi](\mathbf Q_p)\).
The product includes the real place. We arrange
\[
                              c(\phi)=3 .
\]
Here and in the following count use Bhargava, Elkies and Shnidman,
[BES, Theorem 5](https://arxiv.org/pdf/1610.05759#page=3) and
[Proposition 28 and the real factor](https://arxiv.org/pdf/1610.05759#page=13).
For \(k=16H\), their three-adic table gives \(c_3=3\) in each of the
three classes. At two the ratio is one. The real factor is \(1/3\)
for \(H>0\) and one for \(H<0\). At \(p\ge5\) the ratio is one except
at \(p\equiv2\bmod3\) with \(v_p(H)\equiv2,4\bmod6\), where it is
\(3^{-\chi(p)}\) for the character of \(\mathbf Q(\sqrt H)\).
Fixed sixth powers can be removed from \(k\) by scaling the curves.

To impose this product, refine the given progression to fix valuations
and sufficiently precise units of \(H\) at the primes dividing six times
its modulus. This is possible by first choosing a nonzero representative
for \(H\). At each extra avoidance prime \(l\ge5\) prescribe \(H\) a
nonzero square modulo \(l\). If two is requested, choose \(n\) even,
giving \(H\equiv1\bmod8\). At finitely many fresh primes \(p\equiv2\bmod3\)
prescribe \(v_p(H)=2\) and either quadratic character for \(H/p^2\).
This adjusts the product to three. Keep \(H\) squarefree at all remaining
primes. All these conditions are compatible by CRT. The resulting family
has positive density in the original progression by the squarefree
sieve for a linear polynomial. Equivalently remove the fixed prime
powers and count squarefree integers in a fixed reduced progression.
In applying BES after removing fixed sixth powers, the resulting signed
\(k\)'s form an acceptable family. The variable has linear height in \(n\),
and the sign is fixed for large \(n\).

Put \(N=\#\mathrm{Sel}_\phi(J)\). The product formula in BES gives
\[
 N=3\#\mathrm{Sel}_{\hat\phi}(E),\qquad \operatorname{avg} N=4 .
\]
Use these linear conditions on \(\mathrm{Sel}_\phi(J)\).

* At three take the inverse image of \(E_0/\phi J\) under localization.
  This subgroup has index three in the **local** Kummer image, by the
  component calculation. We do not assume \(\phi J=E_0\).
* At each extra prime take the inverse image of the zero local class.
  Here both curves have good reduction, and the kernel of \(\phi\)
  has order three locally since \(H\) is square. Thus the local quotient
  has order three. The formal group is in \(\phi J\) since the isogeny
  degree is prime to this place, by the dual isogeny and divisibility
  of the formal group by three.

Call the number of places \(j\in\{1,2,3\}\). Count by \(M\) the elements
outside every indicated subgroup, and by \(Z\) the nonzero elements
inside all the subgroups. The localized averages are
\[
           \operatorname{avg}M=3(2/3)^j,\qquad
           \operatorname{avg}Z=3(1/3)^j .                       \tag{1}
\]

Here are details of the localization in (1). In the proof of
[BES, Theorems 38 and 40, Proposition 39](https://arxiv.org/pdf/1610.05759#page=17)
count the irreducible orbits with the same weights, multiplying the local
weight at each marked place by the corresponding indicator. This
counts the nonidentity classes. The target curve in their dual-isogeny
description has coefficient \(-27k\), and the source after scaling by
three has coefficient \(k\). The automorphism group size of a local orbit
at fixed invariant is constant by their Corollary 21. Thus in the
change of variables in Proposition 39 all soluble rational local orbits
at fixed invariant carry the same weight after the integral-orbit
multiplicity correction. The local factor is multiplied by \(2/3\) or
\(1/3\), respectively. These are local indices before any restriction
from a global Selmer group. Only finitely many weights change.

For the local continuity required in this application, on the nonzero
discriminant locus use the smooth projective cubic \(f(r,s)=t^3\)
and its covering via covariants in
[BES, Proposition 23 and Remark 24](https://arxiv.org/pdf/1610.05759#page=10).
The local points of a soluble covering all map into the specified
Kummer class. They vary locally by the implicit function theorem,
and the covering map is continuous in the coefficients and point.
One may choose a point in the affine open of the formulas since
the local points of a smooth soluble curve are infinite. Belonging to
\(E_0\) at three is locally constant by reduction on the stated model.
At an extra prime, being the trivial local orbit is exactly reducibility
over the local field, locally constant for nonzero discriminant.
Insolubility is also open by compactness of the projective plane.
The fixed scalings of the models at the marked places are continuous.
Thus the extra weights are admissible, with the zero-discriminant
exception of measure zero. The identity class is omitted in both
counts, as in the main term before BES adds one.

To extract generators, let \(I\) indicate \(N=3,\ M>0\). We have
\[
             M+3\le N+2I,\qquad 3M+6\le 2N+3Z+6I .             \tag{2}
\]
Indeed when \(N=3\) this is direct. When \(N\ge9\), \(M\le2N/3\).
Two independent nonzero localization functionals give \(M\le4N/9\).
If their span has dimension at most one then \(N\le3(Z+1)\).
These alternatives give (2). The two inequalities are checked in
the Lean theorem 'weighted'. Using the first for \(j=1,2\) and the
second for \(j=3\) gives lower proportions
\[
                          1/2,\quad 1/6,\quad 1/18
\]
respectively in the selected family.

For a hit, \(\mathrm{Sel}_{\hat\phi}(E)=0\). The isogeny exact sequence
gives \(\#\mathrm{Sel}_3(J)=3\), using absence of rational three-torsion.
Finiteness and the alternating pairing imply rank one and trivial
three-torsion in \(\Sha(J)\). Thus \(E(\mathbf Q)/\phi J(\mathbf Q)\)
realizes the full \(\phi\)-Selmer group. A generator of \(E(\mathbf Q)\)
maps to a generator of this quotient, so it escapes each selected
subgroup. This proves the asserted integral localizations.

## Two-descent for \(H\equiv4\bmod9\)

Here \(3\parallel n\). We arrange a fixed odd positive squarefree \(d\)
with \(d\equiv1\bmod24\), and put
\[
 B:\ Y^2=X^3+4d^3H^2,\qquad
 \rho^3=2H,\qquad K=\mathbf Q(\rho).
\]
The same root algebra works for both curves. Identify their two-torsion
by the roots \(\theta=6\rho\) for \(E\), \(\theta'=-d\rho^2\) for \(B\).
Both cubics are irreducible by the valuation at two. We will have
\[
 \ker\big(\mathrm{Sel}_2(E)\longrightarrow E(\mathbf Q_3)/2E(\mathbf Q_3)\big)
                  \ \subseteq\ \mathrm{Sel}_2(B).              \tag{3}
\]

### Fixed primes and comparison away from three

As before fix the valuations of \(H\) at primes dividing six times the
original modulus and the needed unit residues, by refining the progression.
Let \(D\) be the product of fixed primes \(p\ge5\) with
\(e=v_p(H)\equiv3\bmod6\). Take \(d=Dr\) for one new prime \(r\ge5\).
In addition to \(d\equiv1\bmod24\) prescribe, for each \(p\mid D\),
\[
                          H d^3/108\in\mathbf Q_p^{\times2}.
\]
The valuation is even, and the square class of the unit part is adjustable
by the residue of \(r\bmod p\). Dirichlet's theorem supplies \(r\), and
we impose \(v_r(H)=1\). We allow one additional fresh prime with valuation
two as chosen below. Away from these primes require \(H\) squarefree.

We verify (3) using the square-norm subgroup of
\(K_v^\times/K_v^{\times2}\), where \(K_v=K\otimes\mathbf Q_v\).
The Kummer maps are \(X-\theta,\ X-\theta'\) away from the roots.
At a rational root the vanishing coordinate is replaced by the
polynomial derivative there. See the
[étale description of two-descent](https://arxiv.org/pdf/2001.02263#page=3).
The formula at a root also follows by continuity since the norm is
square and the other components are units near that point. At the
real place both local quotients are zero. At an odd finite place the
order of the local quotient by two equals the order of the rational
two-torsion, by applying multiplication by two to a sufficiently deep
formal subgroup and the finite quotient. At two there is an additional
factor two by the formal logarithm.

At \(p\ge5\) with \(3\nmid e\), \(K_p\) is a field and neither curve
has local two-torsion. Both local conditions are zero. At \(p\ge5\)
with \(6\mid e\), both models have good reduction after scaling. Both
local images are the unramified subgroup. Indeed the Kummer extensions
are unramified by the étale multiplication map on the good model, and
the unramified cohomology \(E[2]/(\mathrm{Frob}_p-1)E[2]\) has the
required size by the kernel-cokernel count.

Suppose \(e\equiv3\bmod6\). If the algebra is a field the same zero
condition applies. Otherwise it splits over an unramified extension.
Write its roots as \(\rho_i\). For any rational root \(\rho_i\), consider
the Kummer classes of the corresponding two-torsion points. The ratio
of their \(i\)-th entries is square by the derivative formula. For
\(j\ne i\) and remaining index \(k\), the ratio is
\[
       \frac{-d\rho_i^2+d\rho_j^2}{6\rho_i-6\rho_j}
                       =\frac{d\rho_k}{6}.
\]
Its cube is \(Hd^3/108\), so it is square. These classes generate each
local image. In fact, for \(E\) the valuation in the \(i\)-th factor
is even and in each of the other factors it is \(e/3\), odd, because
the roots of unity are distinct modulo \(p\). This proves independence
of two such classes in the split case and nontriviality of the single
class in the partially split case. The asserted generation follows
from the local quotient orders.

At two one may remove \(d\) since it is a local square. Write
\(L=K_2\), a totally ramified field with uniformizer \(\rho\), and
\(U_j=1+\rho^j\mathcal O_L\). In the square-class group the image of
\(U_2\) has square-norm kernel of dimension at most one. Indeed \(U_7\)
consists of squares by Hensel's lemma, and one may remove terms at
depths two and four using \((1+\rho)^2\) and \((1+\rho^2)^2\).
Each filtration quotient has order two. This leaves dimension at
most three, and the norms of rational odd units already have dimension
two because the degree is three.

Both Kummer images lie in that kernel. For \(v_2(X)\le0\) this valuation
is even, and dividing \(X-\theta\) or \(X-\theta'\) by \(X\) gives a
unit in \(U_2\). The square class of \(X\) itself is represented by
an odd rational unit. For \(v_2(X)\ge2\), including \(X=0\), divide
instead by \(-\theta\) or \(-\theta'\), noting
\(-6\rho=(-3/H)\rho^4\) and \(-\theta'=\rho^2\) after removing \(d\).
At \(v_2(X)=1\) the right side on \(E\) has odd valuation three.
On \(B\) it gives after division by four a unit of the form
\(2t^3+H^2\equiv3\bmod4\). Neither can be square. Both local images
have order two, so they coincide.

This proves the comparison at every place other than three. A trivial
localization at three always satisfies the condition for \(B\), proving
(3).

### Root signs and the average

Use [Várilly-Alvarado, Lemma 4.1 and Proposition 4.4](https://msp.org/ant/2011/5-5/ant-v5-n5-p04-p.pdf#page=11).
The signs at two for \(E,B\) are respectively \(+1,-1\), and at three
both are \(+1\). At \(p\ge5\), for valuation \(a\) of a short coefficient,
the sign is \(1\) for \(a\equiv0\bmod6\), the symbol \((-1/p)\) for odd
\(a\), and \((-3/p)\) for the two remaining classes. Here the valuations
are \(e,\ 2e+3v_p(d)\). Their signs have product \((3/p)\) when
\(e\equiv1,5\bmod6,\ p\nmid d\), and one otherwise.
Hence the product over \(p\ge5\) is one. Indeed it is the value at
\(|H|/d\) of the quadratic character modulo twelve attached to three.
We have \(H\equiv1\bmod12,\ d\equiv1\bmod12\) and the character is even.
Thus \(E,B\) have opposite global signs.

In the sign of \(E\), the product of the odd-valuation symbols is fixed
by \(|H|\bmod4\), which is fixed by the sign of \(H\). The other
factors have been fixed except for the optional extra square prime.
By requiring exponent two at one fresh prime \(p\equiv2\bmod3\) or
omitting it we may therefore set
\[
                              W(E)=-1,\qquad W(B)=+1 .
\]
All the resulting conditions still give positive density in the
original progression by the linear squarefree sieve.

The curve \(B\) varies over cubic twists with fixed coefficient.
In fact \(H=hT\) with fixed signed \(h\) and positive squarefree \(T\)
in a fixed reduced progression. Its coefficient is \(4d^3h^2T^2\).
The [Alpöge–Bhargava–Shnidman average, Theorems 1.4 and 5.3](https://arxiv.org/pdf/2210.10730#page=3)
gives \(\operatorname{avg}\#\mathrm{Sel}_2(B)=3\) on this family.
For keeping the positive parameters, see the
[one-sided orbit count](cube_shift_rank_density.md). In brief the
two signs of the real invariant \(A_3\) correspond to the two branches
of the real section at height one in their §4.1.2. Restricting the
smooth averaging weight to one branch halves the real volume and
the parameter count together. The upper bounds for the cusp and
large square divisors persist by nonnegativity.

The two-Selmer dimension of \(B\) is even by the sign, rank parity,
absence of rational two-torsion and the alternating pairing on
\(\Sha(B)\). Thus at least \(1/3-o(1)\) of the selected family
have trivial two-Selmer group on \(B\). For each of them (3) makes
localization at three injective on \(\mathrm{Sel}_2(E)\).
The local quotient has order two. Indeed \(E_0(\mathbf Q_3)\)
is uniquely two-divisible by the formal group and its additive
reduction, and the component group has order two. Consequently
\(E\) has rank at most one. Its negative sign forces rank one.
Its rational generator has nonzero local class and thus the
required singular reduction.

The argument supplies no estimate on \(q\). Even on these rank-one
planes it leaves the test \(q=1\) for an integral solution unresolved.
