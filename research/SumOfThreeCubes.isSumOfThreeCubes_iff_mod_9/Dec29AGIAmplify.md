# Rank-one pair-sum planes for almost every admissible level

Let \(0<\epsilon<1/3\) and \(L(n)\ge1\) with \(L(n)=n^{o(1)}\).
Apart from \(o(X)\) admissible \(0<n\le X\), there are at least \(L(n)\)
**distinct primes** \(L(n)<p<n^\epsilon\), each admitting an exponent
\(k\ge1\), with the following properties. Here admissible means
\(n\not\equiv4,5\bmod9\).

* We have \(p\equiv7\bmod12\) and
  \(n^{1/3-\epsilon}<s=p^{2k}<n^{1/3}\).
* With a sign \(\sigma\) depending only on \(n\bmod9\), the plane
  \(x+y=\sigma s\) on \(x^3+y^3+z^3=n\) has infinite cyclic rational
  group, with the point at infinity as origin.
* For a generator \(P\) there is a positive odd \(j_0\le
  p^{k-1}(p+1+2\sqrt p)/4\) such that the nonzero multiples giving
  integral triples at \(p\) are exactly the odd multiples of \(j_0P\).
* If \(9\nmid n\), the triple for \(j_0P\) has exact common denominator
  \(q^3\), with \((q,3p)=1\). If \(9\mid n\) the denominator is \(q^3\)
  or \(9q^3\), with \((q,5p)=1\). In the latter case an arbitrary
  preassigned prime \(l\ge5,\ l\equiv2\bmod3\) may replace five.
* The plane has an integral triple if and only if \(j_0P\) gives one.
  At every prime other than three its denominator divides the
  denominator of each odd multiple. A pole at three also persists
  under multiplication.

The conclusion concerns rational points. There is no bound here on
\(q\) that forces it to be one. No assertion is made about an individual
exceptional level. Negative levels follow by changing all signs.

The main step is to use many exponents **for the same prime** and
**the same auxiliary curve**. This lets one average the level shifts
over primes even though the local test on the auxiliary curve itself
depends on the prime. Two-descent identifies the relevant Selmer group
with one in a cubic-twist family. The proof uses the congruence
dependence in the orbit count of Alpöge, Bhargava and Shnidman (ABS),
including for a prime growing with the height. Compare the earlier
[prime pair sums for almost every hard core](Dec26ThuePairSumDensity.md)
and the [fixed unit pair sum result](Dec29AGIUnit.md).
The latter obtains a generator itself integral at the marked places on
a positive proportion in any admissible progression.

This is a paper proof. [Dec29AGIAmplify.lean](Dec29AGIAmplify.lean)
checks coordinate and primitivity formulas, the root comparison,
the obstruction to order four, the index calculation in an additive
group, and the numerical inequality extracting rank-one hits. The
Selmer, orbit-counting, Fourier and density arguments are outside Lean.
We use the external [rank equality and finiteness of the Tate–Shafarevich
group over the rationals](https://math.mit.edu/~drew/openai-bsd/),
with the functional equation and the Cassels–Tate pairing, to pass
between signs, two-Selmer dimensions and ranks.

## 1. A plane with a prime power as its pair sum

Put \(m=\sigma n\), taking \(m\equiv0,-1,-2,-3\bmod9\) and taking
\(\sigma=1\) in the zero class. Work at level \(m\) with pair sum
\(s=r^2,\ r=p^k\). Multiply the output entries by \(\sigma\) to return
to \(n\).

Use \(c\in\{1,3\}\), \(b=3/c\), and
\[
                  H=(r^6-4m)/c^3 .
\]
We will have the following four cases. The last column specifies the
fixed place at which we require a nonzero local two-descent class
in addition to the moving place \(p\).

| \(m\bmod9\) | \(c\) | \(H\bmod9\) | fixed place |
|---|---|---|---|
| \(-1\) | 1 | 5 | 3 |
| \(-3\) | 1 | 4 | 3 |
| \(-2\) | 3 | 4 | 3 |
| \(0\) | 1 | 1 | \(l\) |

The first, second and last congruences for \(H\) are automatic.
In the third row prescribe \(p^{6k}\equiv4m+108\bmod243\).
This is possible on each fixed class of \(m\bmod243\) because the
sixth powers of units modulo \(243\) are exactly the units congruent
to one modulo nine. A sixth root can be chosen congruent to one modulo
three by negating it if necessary. In the last row require \(l\nmid H\).

The short and long models are
\[
 E_H:\ Y^2=X^3-16b^3 H,\qquad
 X=4u,\quad Y=4(2v+1),\qquad
 v^2+v=u^3-(b^3H+1)/4.
\]
The long coefficient is integral since \(c^3H\equiv1\bmod4\).
The invertible linear change of projective plane coordinates is
\[
                z=-c^2 X/12,\qquad x-y=c^3Y/(36r).
\]
Indeed \(4m=r^6+3r^2(x-y)^2+4z^3\). This takes the point at infinity
to the origin of \(E_H\). The group of rational torsion is trivial
except for finitely many \(H\) within each of the families considered
below. The coefficient has valuation four at two, excluding rational
two-torsion. For three-torsion either the coefficient or its product
by \(-3\) must be square by the division polynomial. Outside a fixed
finite set \(H\) is squarefree, leaving finitely many cases. Larger
prime orders are excluded by reduction at good primes \(t\equiv2\bmod3\),
whose group order is \(t+1\), as in the [unit case](Dec29AGIUnit.md).

At every prime \(t\ne3,p\), if \(u=A/q^2,\ v=B/q^3\) in lowest
Weierstrass denominator terms, the exact common denominator exponent
is \(3v_t(q)\). This follows immediately from the change of coordinates
at odd \(t\). At two use
\[
 x=\frac{9r^3+c^3+2c^3 v}{18r},\qquad y=r^2-x
\]
and the even constant \(9r^3+c^3\). The negative valuations of \(u,v\)
are \(-2e,-3e\) by the long equation. This argument works even on
nonminimal integral models. The formal group in \(-u/v\) at infinity
preserves the denominator filtration under multiplication.

At three the short model is minimal, its discriminant valuation being
nine or three. The subgroup \(E_0(\mathbf Q_3)\) of smooth reduction is
uniquely two-divisible, since the formal group is pro-three and the
smooth reduction has order three. In the first three rows, a nonzero
local class modulo two therefore reduces to the singular point. This
gives integral plane coordinates. For \(c=3\) this follows from the
formulas immediately. For \(c=1\) a singular reduction forces
\(3\mid u\), hence \(9\mid2v+1\) from
\((2v+1)^2=4u^3-27H\). Conversely for \(c=1\), smooth reduction
always gives a pole on the plane at three. Its factor is \(9\)
times the cube of the three-part of the Weierstrass denominator,
including when that part is one. In the last row, nonzero localization
at \(l\) excludes a pole there. Indeed the formal subgroup is
two-divisible at odd \(l\).

## 2. An exact multiple at the moving prime

Require \(p\equiv7\bmod12,\ p\nmid6H\), and \(2H\) a cube modulo \(p\).
Then \(E_H\) has full rational two-torsion over \(\mathbf Q_p\).
The two-primary part of \(E_H(\mathbf F_p)\) has order four.
For if a nonzero two-torsion point \((e,0)\) were twice another point,
then \(e-\omega e\) and \(e-\omega^2 e\) would both be squares, with
\(\omega\) a primitive cube root of unity in the residue field.
One can see the square conditions by evaluating the tangent line whose
third intersection is \((e,0)\) at the two other roots of the cubic.
The difference between its cubic and the square of the line is
\((X-e)(X-X_0)^2\), where \(X_0\) is the abscissa of contact.
The ratio of the two squares is \(-\omega\), impossible at
\(p\equiv3\bmod4\). The theorem 'no_four' checks this final identity.

Suppose \(P\) generates the infinite cyclic group and its local
two-descent class at \(p\) is nonzero. Its reduction then has even order
since the formal kernel is two-divisible. Modulo \(p^k\) the order is
\(2j_0\) with \(j_0\) odd because the extra kernel is a \(p\)-group.
The order divides twice the odd part of \(\#E_H(\mathbf F_p)\) times
\(p^{k-1}\), giving the claimed bound by Hasse. Plane integrality at \(p\)
means precisely that \(X,Y\) are integral and \(Y=0\bmod p^k\). This is
a nonzero two-torsion point in \(E_H(\mathbf Z/p^k)\), and conversely
every such point is affine since its reduction has order two.
In the subgroup generated by \(P\) these are exactly the odd multiples
of \(j_0P\). This last fact is checked in 'multiples'.

The odd multiplier \(j_0\) preserves every nonzero local class modulo
two. Applying §1 gives the indicated denominator for \(j_0P\), with
\(q\) its positive Weierstrass denominator parameter. If any multiple
is integral it is an odd multiple of this point. The denominator
filtration away from \(3,p\) and the subgroup property of \(E_0\)
at three for the last row now give the stated equivalence.

## 3. Transferring two-descent to a cubic twist

We record the fixed families of \(H\) used in the proof. Fix the sign
and the congruences in §1, and impose finitely many more congruences.
Outside a fixed finite set require \(H\) squarefree. At the fixed
primes the valuations and any indicated unit classes are fixed.
Write \(e_t=v_t(H)\). In these families \(H\) is odd, prime to three,
and \(b^3H\equiv3\bmod4\). Arrange the following conditions, whose
availability for the shifts is proved in §6.

1. The global sign of \(E_H\) is negative.
2. Put \(D=\prod_{t\ge5,\ e_t\equiv3\bmod6}t\). There is a fixed
   \(d=D r_0\) for a new prime \(r_0\ge5\) with \(e_{r_0}=1\).
   We have \(d\equiv1\bmod8\), and \(d\equiv-1\bmod3\) in the second
   row of the table, \(d\equiv1\bmod3\) otherwise. For \(t\mid D\),
   \(d^3H/(4b^3)\) is square in \(\mathbf Q_t\).

Use the auxiliary curve
\[
                   B_H:\ Y^2=X^3+4d^3H^2 .
\]
The identification by \(\rho^3=2H,\ \theta=2b\rho,\ \theta'=-d\rho^2\)
of the two root algebras induces
\[
                 \mathrm{Sel}_2(E_H)=\mathrm{Sel}_2(B_H)       \tag{1}
\]
inside the common square-norm group. This equality includes
identification of the zero localizations at **every** place.

Here are the details, adapting the
[comparison in the unit pair-sum calculation](Dec29AGIUnit.md).
Use the [étale Kummer maps](https://arxiv.org/pdf/2001.02263#page=3)
given by \(X-\theta,\ X-\theta'\). At a root use the derivative in
the vanishing coordinate.

* At infinity both quotients by two vanish. At two drop \(d\), a
  local square. Both curves have local quotient of order two by the
  formal logarithm and absence of rational two-torsion there. Both
  images in \(\mathbf Q_2(\rho)\) are represented by units of depth
  at least two. For \(v_2(X)\le0\) divide by \(X\), whose valuation
  is even. For \(v_2(X)\ge2\) divide instead by the negative of
  the root, using \(-2b\rho=-(b/H)\rho^4\). Rational odd units
  already have depth at least three. At \(v_2(X)=1\) the right
  side on \(E_H\) has odd valuation and on \(B_H\), after division
  by four, is three modulo four. The square-norm part of that depth-two
  group has dimension at most one. Namely, depths seven and above
  are squares by Hensel's lemma, and depths two and four can be
  removed using \((1+\rho)^2,(1+\rho^2)^2\). This leaves at most
  three dimensions, two detected by norms of rational odd units.
* At odd primes with a field as root algebra the local quotients
  vanish. At any odd prime the local quotient by two has the same
  order as the rational two-torsion, since a sufficiently deep
  formal subgroup is uniquely two-divisible. At \(t\ge5\) with
  \(6\mid e_t\) the curves have good reduction after scaling, and
  both images are the unramified subgroup. This follows by the
  étale multiplication map on the good models and by comparing
  orders with the cokernel of Frobenius minus one on the two-torsion.
* For \(t\ge5\) with \(e_t\equiv3\bmod6\) and a rational root
  \(\rho_i\), the Kummer classes of rational two-torsion generate
  the image on \(E_H\). Indeed at the entry \(i\) the derivative
  has even valuation, and at the other entries the differences of
  the roots have odd valuation \(e_t/3\). In the split case these
  patterns give two independent classes, in the partly split case
  one. For the corresponding point on \(B_H\) the derivative ratio
  is square and at entry \(j\ne i\), for remaining index \(a\),
  the ratio is
  \[
             \frac{-d\rho_i^2+d\rho_j^2}{2b(\rho_i-\rho_j)}
                          =\frac{d\rho_a}{2b}.
  \]
  Its cube is \(d^3H/(4b^3)\), square by hypothesis. This proves
  equality. All other \(t\ge5\) are covered by the preceding cases.
* At three in the last row the algebra is a field. In the first
  three rows let \(\rho_0\) be the rational local root. The other
  two roots are \(\rho_0\omega,\rho_0\omega^2\) in
  \(\mathbf Q_3(\sqrt{-3})\). The Kummer class of the rational
  two-torsion generates, since the derivative is three times a
  nonzero square. In the quadratic component the same ratio as above
  is square. Indeed \(\omega\) is square and for \(b=3\) it suffices
  that \(-d\rho_0/2\) be square in \(\mathbf Q_3\), on multiplying
  by the square \(-3\) in the extension. Here \(\rho_0\equiv1,-1\)
  in rows one and two respectively. For \(b=1\) the condition is
  that \(d\rho_0/2\) be square, and \(\rho_0\equiv-1\). The chosen
  congruences of \(d\) give precisely these squares.

This proves (1). Let \(N\) be the order of this Selmer group. Since
the sign of \(E_H\) is negative, \(N=2\) or \(N\ge8\) by parity and
the alternating pairing. In the former case \(E_H\) has rank one and
the nonzero class comes from either rational generator, up to the
finitely many torsion exceptions already discarded.

## 4. A uniform lower bound for a moving local test

Fix one of the families \(\mathcal H\) of §3. Let \(p\equiv7\bmod12\)
be large, and restrict further to
\[
              \mathcal H_p=\{H\in\mathcal H:2H\in\mathbf F_p^{\times3}\}.
\]
For \(H\) in this set let \(M\) count the Selmer classes nonzero both
at \(p\) and at the fixed place of §1. The local quotients have orders
four and two, respectively, by the root computations. At \(l\) in
the last row cubing is bijective on \(\mathbf F_l\), so there is
exactly one rational two-torsion point other than the origin.
Let \(f_p(H)\) indicate \(H\in\mathcal H_p,\ N=2,\ M=1\), excluding
the finitely many rational torsion exceptions. Each such hit yields
the point required in §§1–2 whenever the shift equation holds.

We use the following weighted estimate. There are constants \(\eta_0>0\)
and \(0<\delta<1/4\) such that, uniformly for sufficiently large
primes \(p\le X^{\eta_0}\) as above and \(0\le w\le1\) supported on
\(|H|\le C X\),
\[
           \sum_H w(H) f_p(H)\ \ge\
           \frac1{12}\sum_{H\in\mathcal H_p}w(H)-o(X).          \tag{2}
\]
Here \(C\) is fixed and \(w\) is required to have total variation
\(O(X^\delta)\) on each residue class of any fixed positive modulus.
The intended meaning is that one may choose **one** fixed modulus,
and bound variation separately on each of its classes. The exponents
can be chosen independently of this modulus.

For clarity we give the uniformity argument. The two main terms needed
are
\[
 \begin{aligned}
 \sum_{H\in\mathcal H_p}w(H)(N-1)&=2\sum_{H\in\mathcal H_p}w(H)+o(X),\\
 \sum_{H\in\mathcal H_p}w(H)M&=\tfrac34\sum_{H\in\mathcal H_p}w(H)+o(X).
 \end{aligned}                                                    \tag{3}
\]
For **fixed** \(p\), a fixed progression and the chosen sign these are
the two-Selmer averages of [ABS, Theorems 1.4, 5.3 and 5.4](https://arxiv.org/pdf/2210.10730#page=36)
on \(B_H\). The positive parameter may be taken to be \(|H|\) after
removing its fixed prime powers, since this only changes the fixed
coefficient of its square. The local congruence conditions are
acceptable. On nonidentity classes the second average multiplies the
first by \((1-1/2)(1-1/4)\), using the local factors in the proof of
Theorem 5.4 at the two distinct places and inclusion-exclusion.

Here is why the argument allows growing \(p\) and the weights in (3).

1. The [finite congruence count, ABS Theorem 4.2](https://arxiv.org/pdf/2210.10730#page=19)
   has error \(O(R^{C_0}X^{1-\kappa})\) at modulus \(R\) for some
   \(C_0,\kappa>0\). It holds with a prescribed real sign and the
   same error exponents. In the real averaging of §4.1.2 retain just
   the bump at the corresponding real orbit of the height-one section.
   The two disjoint sign branches are preserved by the group and
   positive scaling. The stabilizer factor is unchanged, and both
   the real volume and the count of allowed parameter values halve.
   The smooth estimates apply separately and the cusp and reducibility
   upper bounds persist by domination. See also the
   [one-sided argument](cube_shift_rank_density.md).
2. On the support of the test at a sufficiently large \(p\) the orbit
   invariant \(A_3\) of ABS is a unit. This uses the fixed scaling in
   their Theorems 3.18, 3.19 and proof of Theorem 5.3. The split test
   on \(2H\) is a congruence modulo \(p\). The trivial local class
   is the reducible orbit, and on the unit locus this test too is
   determined modulo \(p\). For details, let \(Y\) denote their
   invariant quadric \(A_1=0\), and \(G\) the group acting on it.
   On \(A_3\ne0\) the differential of
   \((t,g)\mapsto t g y\) at \((1,1)\) spans \(T_yY\) in characteristic
   zero. Indeed the geometric stabilizer in \(G\) is finite by
   [ABS, Theorem 3.8](https://arxiv.org/pdf/2210.10730#page=13),
   so the six group directions span the tangent to the invariant
   fiber. Scaling changes \(A_3\) by the sixth power. The quadric is
   smooth off zero. This full-rank calculation persists for all large
   primes on the unit locus. One may cover the open quadric by
   finitely many affine charts and clear denominators in the unit
   ideal generated by the maximal minors over characteristic zero.
   Equivalently, the rank-drop locus of this fixed finite-type
   morphism over the base has constructible image missing the
   generic point of \(\operatorname{Spec}\mathbf Z\). Thus two lifts
   of the same residue differ by a group element and unit scaling,
   by smooth lifting at the identity. Scaling preserves reducibility.
   On the model representative \((3xy^2,x^3+A_3 y^3)\), after scaling
   by \(t\) the determinant-one variable change
   \((x,y)\mapsto(t^{-1}x,ty)\) and pair scaling by
   \(\operatorname{diag}(t^{-2},t^2)\) give the representative at
   \(t^6A_3\).
3. In the proof of [ABS, Theorem 5.3](https://arxiv.org/pdf/2210.10730#page=37)
   the nonidentity count uses the product of local weights
   \(0\le\varphi_t\le1\) including the integral orbit multiplicities.
   At the fixed place one can include the fixed localization test
   for the second count. There is no global stabilizer correction
   needed here since \(B_H\) has no rational two-torsion.
   Approximate these **fixed** weights from above by retaining finitely
   many places and taking upper step functions on residue cylinders.
   The approximations can be taken invariant, since integral group
   elements permute the cylinders. They decrease to the original
   weights almost everywhere, by local constancy off a null set.
   For each fixed approximation the congruence modulus is fixed before
   inserting the two moving tests of step 2. The total extra weighted
   mass on \(|H|\le C X\), before either moving test is imposed, is
   \(\le\epsilon_R X+o_R(X)\) with \(\epsilon_R\to0\) as the
   approximation is refined. Indeed apply the fixed-weight main terms
   of ABS Theorems 4.1 and 4.2 and use convergence of the product
   integrals from above. The moving tests and \(w\) can only decrease
   this absolute error. The same approximation for the parameter
   count uses just the tail of the squarefree sieve. Equivalently
   at fixed cutoff \(R\) its tail is \(O_C(X/R+\sqrt X)\).
4. With the fixed weights so approximated, each test has modulus a
   fixed constant times \(p\). The constants may depend on the fixed
   progression and approximation. Apply step 1 to each step-function
   component and use partial summation in each residue class of the
   chosen modulus for \(w\). For \(\delta,\eta_0\) small enough that
   \(\delta+C_0\eta_0<\kappa\), this gives an error \(o_R(X)\)
   uniformly, using \(C_0\ge1\) also for the elementary parameter
   count. In each class the leading coefficient per unit interval
   differs from the full fixed-\(p\) coefficient by \(O(\epsilon_R)\)
   uniformly in \(p\). This follows by first keeping \(p\) fixed and
   taking the limit in the domination estimate of step 3, whose bound
   does not depend on \(p\). The sum of the absolute coefficient
   errors over the fixed classes is bounded the same way.
   Multiplication of the leading terms by bounded nonnegative
   \(w\) therefore costs \(O_C(\epsilon_R X)\), with no variation
   factor on this error. First send \(X\) to infinity and then refine
   the approximation. This proves (3).

To deduce (2), note that \(2M\le N\) by the fixed localization.
For \(N\ge8\) this gives \(3M\le2(N-2)\). For \(N=2\) we have \(M\)
equal to zero or one. Thus, apart from the finitely many exceptions,
\(f_p\ge M-\tfrac23(N-2)\) on \(\mathcal H_p\). The main term is
\(3/4-2/3=1/12\), as claimed.

## 5. Averaging many exponents

We need a smoothing fact for an arbitrary indicator \(A\) on the
integers supported on \([-4X,4X]\). Fix a reduced prime progression
\(p\equiv a\bmod R\), a positive integer \(K\), and distinct positive
exponents \(k_1,\ldots,k_K\). Set \(Y=X^\eta\) with \(\eta>0\) such that
\[
            1-\delta/2<6\eta k_i<1-\delta/4\quad(1\le i\le K).
                                                               \tag{4}
\]
Use the average over \(Y<p\le2Y\) in the progression, with weights
\(\log p\) normalized to have sum one. For any fixed \(\tau>0\)
there is a fixed integer \(W\), which may be made divisible by any
specified fixed integer, such that
\[
 A_*(t)=\frac1J\sum_{j=1}^J A(t+jW),\qquad J=\lfloor X^{1-\delta}\rfloor
\]
satisfies
\[
 \operatorname{avg}_p \sum_{h\in\mathbf Z}
 \left|\frac1K\sum_{i=1}^K (A-A_*)(p^{6k_i}-h)\right|^2
              \ll (K^{-1}+\tau+o(1))X.                       \tag{5}
\]
The implied constant is absolute. The limit may depend on all of the
fixed data.

Here is a proof. For each pair \(e>f\) of the degrees \(6k_i\),
\[
   \left|\operatorname{avg}_p
              \exp(2\pi i\alpha(p^e-p^f))\right|\le\tau
\]
for large \(Y\) outside the arcs
\[
             |\alpha-a'/q|\le C_1 Y^{-e},\qquad q\le C_1
\]
on the circle, with \(C_1\) fixed sufficiently large. To justify the
uniformity in \(\alpha\), one can use the
[prime cube Fourier argument](prime_coordinate_cube_shifts.md) with
the following changes. Apply
[Tao and Teräväinen, Theorem 1.4](https://arxiv.org/pdf/2107.02158#page=4)
at fixed Gowers order \(e+1\). Thus the von Mangoldt weights may be
replaced in this average, up to any prescribed small error, by the
fixed periodic weights \((W'/\varphi(W'))\mathbf1_{(t,W')=1}\)
for a sufficiently large fixed primorial \(W'\). Indeed repeated
Cauchy–Schwarz bounds the normalized correlation against the
polynomial phase by a constant times the interval Gowers norm,
as the \((e+1)\)-st multiplicative difference is one. Extend by zero
to a cyclic interval of length greater than \(2^{e+2}\) times the
endpoint and subtract initial segments. The fixed progression adds
only finitely many linear phases. Proper prime powers have negligible
mass and the normalization follows from the prime number theorem in
the fixed progression.

For the resulting periodic mean, choose a reduced Dirichlet
approximation \(a'/q\) with \(q\le Y^{e-1/2}\) and
\(|\theta|=|\alpha-a'/q|\le1/(qY^{e-1/2})\).
For \(q\ge Y^{1/4}\), the [classical Weyl bound](https://math.berkeley.edu/~avizeff/additive/talk_9.pdf#page=4)
after the finite Fourier expansion of the periodic weights is \(o(1)\).
For \(q<Y^{1/4}\), summation in residue classes gives the normalized
complete sum with those weights times
\[
                \int_1^2 \exp(2\pi i\theta(Y^e t^e-Y^f t^f))\,dt
\]
up to \(O_{R,W'}(q(1+|\theta|Y^e)/Y)=o(1)\).
The complete sum is \(o_{R,W'}(1)\) as \(q\to\infty\) by Weyl on
each progression of fixed period, using a full period of \(q\)
terms in the new variable and leading denominator at least \(q\)
divided by the fixed period to the power \(e\). The integral is
\(O_e((1+|\theta|Y^e)^{-1})\) by the first derivative estimate.
These estimates prove the arc assertion.

Take \(W\) divisible by the finitely many possible arc denominators
from all pairs. On the union of the arcs the Fourier multiplier of
\(A-A_*\) is \(O(WJ C_1\max_i Y^{-6k_i})=o(1)\) by (4).
Off these arcs, expanding the square of the normalized sum of phases
gives average at most \(K^{-1}+\tau\) by the diagonal and the pair
estimates. The multiplier is bounded by two everywhere, and
\(\sum_t|A(t)|^2\le8X+1\). Plancherel now gives (5).

## 6. Preparing congruences for a set of positive density

Suppose the conclusion fails. Along a sequence \(X\to\infty\) there is
a set \(\mathcal A_X\) of \(\gg X\) exceptional signed \(m\) in one row
of the table and of one sign, with \(a_0 X\le |m|\le X\) for a fixed
\(a_0>0\). Restrict to one class modulo \(243\), retaining positive
density along a subsequence. In what follows all further restrictions
of positive density may also pass to subsequences.

We prepare \(R\), a reduced class \(a\bmod R\), and a family
\(\mathcal H\) as in §3. The exponents will be taken
\(k\equiv1\bmod\varphi(R)\). Thus \(p^{6k}\equiv a^6\bmod R\).
We will have \(p\equiv7\bmod12\). At two take \(a\equiv-1\) to the
needed precision. At three take \(a\equiv1\bmod3\), with a lift giving
the required sixth power in §1 in the third row. For the last row also
choose \(a\) at \(l\) to give \(l\nmid H\), first fixing a residue
of \(m\bmod l\). At least two distinct sixth powers of units occur
there since \(l\equiv2\bmod3\) and \(l\ge5\).

At other primes \(t\ge5\) start with the shift one. We may fix the
finite set of these primes at which \(e_t=v_t(1-4m)\) is at least two,
the exact such valuations, and the corresponding units modulo \(t\).
Indeed the number of \(m\) with \(t^2\mid1-4m\) for some prime \(t>B\)
is \(O(X/B+\sqrt X)\), by summing the single residue class at each
prime up to \(O(\sqrt X)\). Arbitrarily high powers of the finitely
many smaller primes likewise have arbitrarily small upper density.
Finite pigeonholing proves the assertion. At the primes of this
finite set impose \(a\equiv1\) to precision at least \(t^{e_t+1}\),
so \(H\) will have these valuations and the units are divided by
\(c^3\) modulo \(t\).

The sign of \(E_H\) is now determined for these data and squarefree
remaining part, taking \(H\) of sign opposite \(m\). In fact the signs
at two and three are fixed. At \(t\ge5\) the sign is one for valuation
zero modulo six, \((-1/t)\) at odd valuation and \((-3/t)\) for
valuations two and four modulo six. The product of the odd-valuation
symbols is determined by \(|H|\bmod4\).
See [Várilly-Alvarado, Lemma 4.1 and Proposition 4.4](https://msp.org/ant/2011/5-5/ant-v5-n5-p04-p.pdf#page=11).
If necessary switch the sign to negative by prescribing exponent
two at one fresh prime \(t\equiv2\bmod3,\ t\ge5\). The product of
odd-valuation symbols remains unchanged.

With \(D\) now fixed, choose \(r_0\) in a progression making \(d=D r_0\)
satisfy §3. At each \(t\mid D\) the parity of the valuation of
\(d^3H/(4b^3)\) is already even, and the square class of its unit can be
set by \(r_0\bmod t\). The requirements at two and three are independent.
Prescribe exponent one in \(H\) at this fresh prime \(r_0\).

Here is why both fresh-prime requirements can be met on a subset of
the original exceptional set still of positive density. For any infinite
set of available primes \(t\ge5\), the condition that \(4m\) be a
nonzero sixth power modulo at least one of the primes holds outside a
set of density zero. At each such prime at least \((t-1)/6\) residues
work, and the proportions avoiding finitely many of the primes
multiply by CRT. Take a sufficiently long finite list and then retain
one successful prime and one residue class of \(m\) modulo the needed
power. Each available progression has infinitely many primes by
Dirichlet's theorem. A unit sixth root modulo \(t\) is simple, so
one can choose \(a\bmod t^{e+1}\) prescribing **exactly** \(e=2\)
or \(e=1\) in \(a^6-4m\). Apply this argument successively, excluding
all previously used primes. The extra exponent one does not change the
determined sign.

We now have \(|\mathcal A_X|\ge\beta X\) for some fixed \(\beta>0\)
after all restrictions. Choose a fixed cutoff \(B_0\) larger than all
the fixed primes and sufficiently large compared with \(1/\beta\).
At every prime \(5\le t\le B_0\) not yet treated impose
\(a\equiv1\bmod t^2\). Since \(1-4m\) was squarefree there throughout
our selected set, this keeps the valuation at most one. These
requirements, with those already chosen, define \(a\bmod R\).
Include \(243\) and \(8\) in \(R\). The family \(\mathcal H\)
consists of the chosen signed \(H\) satisfying the fixed conditions
on its valuations and residues and squarefree away from the indicated
primes. In particular for every multiple \(W\) of \(c^3 R\),
every \(m\in\mathcal A_X\), \(p\equiv a\bmod R\),
\(k\equiv1\bmod\varphi(R)\) and integer \(j\), the parameter
\[
                H=(p^{6k}+jW-4m)/c^3                          \tag{6}
\]
is integer and satisfies all the required local conditions through
\(B_0\).

## 7. Contradiction

Decrease \(\delta\) of (2) if needed to have \(\delta<\epsilon\).
Take \(K\) sufficiently large and \(\tau\) sufficiently small in terms
of \(\beta\). Choose \(K\) distinct exponents congruent to one modulo
\(\varphi(R)\) in an interval \([k_0,k_0+K\varphi(R)]\).
Taking \(k_0\) sufficiently large, we can choose
\(0<\eta<\min(\eta_0,\epsilon)\) satisfying (4). All these choices
are fixed before \(X\) tends to infinity. Use (5) for
\[
                A(t)=\mathbf1_{\{4m:m\in\mathcal A_X\}}(t),
\]
taking \(W\) divisible by \(c^3R\).

Consider the mean
\[
 T=\operatorname{avg}_p \sum_H f_p(H)\frac1K\sum_i
                  A(p^{6k_i}-c^3H) .
\]
For every term, \(p>L(|m|),\ p<|m|^\epsilon\) and
\(|m|^{1/3-\epsilon}<p^{2k_i}<|m|^{1/3}\) for large \(X\) by (4).
For a fixed \(m,p,k_i\) there is only one possible \(H\).
Each hit supplies a successful prime for that \(m\). Since \(m\)
is exceptional there are at most \(X^{o(1)}\) such primes per \(m\).
Each prime has mass \(O_R(\log Y/Y)\), so \(T=o(X)\).

Replace \(A\) by \(A_*\) in \(T\), obtaining \(T_*\). Only
\(|H|\le10X\) need be considered in either sum. Cauchy–Schwarz
and (5), retaining only \(h=c^3H\) in its nonnegative sum, give
\[
              |T-T_*|\ll (K^{-1}+\tau+o(1))^{1/2}X
\]
with an absolute implied constant.

On the other hand for each \(p,i\) the function
\(w(H)=A_*(p^{6k_i}-c^3H)\) has variation \(O_W(X/J)=O_W(X^\delta)\)
on each class modulo \(W\). Indeed translating \(H\) by \(W\) loses
and gains at most \(c^3\) terms at each end of the moving average.
Thus (2) applies uniformly. We bound its parameter count from below.
For each \(m\in\mathcal A_X\), at least a quarter of \(1\le j\le J\)
give \(2H\) a nonzero cube modulo \(p\) in (6), since
\(p\nmid W\) for large \(X\), \(p\equiv1\bmod3\) and \(J/p\to\infty\).
The sign of \(H\) is opposite \(m\) and \(|H|\le10X\) by (4)
and the choice of \(J\).
For each \(j\), the number lost to a square \(t^2\mid H\)
for \(t>B_0\) is \(O(X/B_0+\sqrt X)\), uniformly in \(p,i,j\),
by summing one residue per \(t^2\) in (6). By the choice of \(B_0\),
\[
                     \sum_{H\in\mathcal H_p}w(H)\ge\beta X/8 .
\]
Consequently \(T_*\ge\beta X/96-o(X)\). This contradicts \(T=o(X)\)
for the stated large \(K\) and small \(\tau\).

The proof gives a density-one assertion without a numerical rate.
Its local two-descent conditions handle two marked places. They do
not control the common denominator at all other primes, which is the
remaining global integrality obstacle.
