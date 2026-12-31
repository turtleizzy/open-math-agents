# Agreement of one coordinate to finite precision

This paper criterion uses [the two-row argument](Dec31Shared.md).
Two arithmetic parts, the test at a pole and the obstruction to
a recurring quadratic prescription, have separate Lean proofs.
The full reduction still uses the paper inputs in Shared.

For a nonzero signed integer \(n\) put
\(s_p=\lfloor\nu_p(n)/3\rfloor\) and adopt \(\nu_p(0)=+\infty\).
Use the local points \(U_{i,p}\) and minimum lengths \(M_i\)
of Shared. Write \(x_{i,p}\) for the first coordinate of \(U_{i,p}\).

**Theorem.** Representation of \(n\) by three signed integer cubes
is equivalent to the following simultaneous requirements on
two rows.

* At each prime \(p\) we have
  \[
    x_{1,p}\equiv x_{2,p}\pmod{p^{s_p+1}},\qquad
    \nu_p(n-x_{1,p}^3)=\nu_p(n-x_{2,p}^3).                     \tag{1}
  \]
* At every positive modulus \(q\) we have
  \[
       \min_i M_i(q)\ll q^{4/3},\qquad
       \max_i M_i(q)\ll q^{2-\epsilon}
  \]
  for some fixed \(\epsilon>0\).
* As primes \(p\) tend to infinity,
  \[
         \max_{i,\ 1\le h\le4\lfloor\log_2 p\rfloor+7}
                         M_i(ph)=o(p^{3/2}).                    \tag{2}
  \]

In particular both individual bounds hold if
\(\max_i M_i(q)\ll q^{3/2-\epsilon}\).
For cube-free \(n\) the residue part of (1) asks for just
one digit. The order test is automatic if \(x_{1,p}^3\ne n\bmod p\).
When the orders are infinite the equality of orders is an
exact local condition. At a noncube, in the proof below only
comparisons with a known finite order are used.

A constant pair gives necessity. We prove sufficiency assuming
there is no representation. Then \(n\) is a noncube.

## What the order test does at a pole

Suppose \(P=(a,b/D,c/D)\) has level \(n\), \(a\in\mathbb Z_p\),
\(p\mid D\) and \(b,c\) are integral at \(p\) with at least one
a unit. Both are units since \(b^3+c^3=D^3(n-a^3)\).
Take \(w=\nu_p(n-a^3)<\infty\). In the application \(a\) is
rational and \(n\) is a noncube. Suppose an integral local
point \((x,y,z)\) of level \(n\) satisfies
\[
  x\equiv a\bmod p^{s_p+1},\quad \nu_p(n-x^3)=w,\qquad
        b^2y+c^2 z\equiv D^2(n-a^2x)\bmod p^{w+1}.             \tag{3}
\]
This is impossible by [Shared.pole](Dec31SHPole.lean),
applied to integral representatives of sufficiently high precision.

Indeed \(p^w\mid p(n-a^2x)\).
For unit \(a\) use the [factorization](Dec31SHUnit.lean)
of \(x^3-a^3\). The factor \(x^2+ax+a^2\) has order zero
except at 3 where its order is one. To [strip powers](Dec31SHStrip.lean)
when \(a\) is a nonunit, both \(x,a\) are multiples of \(p\).
Orders at most three give the claim directly. Otherwise divide
\(n\) by \(p^3\) and both coordinates by \(p\), and iterate.
Thus \(p^{w+1}\mid b^2 y+c^2 z\). Cubing and using
\(p^{w+1}\mid b^3+c^3\) gives \(p^{w+1}\mid b^6(y^3+z^3)\).
This contradicts the specified order of \(n-x^3\).

## Recovering the two fixed centers

Use Shared through [the comparison of adjacent scales](Dec31Shared.md#stabilization-with-one-common-coordinate).
For its system (6), equality of the first coordinates modulo
the primes in the large product is enough. If that system has
rank three, the argument there gives \(Q'_1=a=P_1\), where
the subscript denotes a coordinate. The second row at the
chosen pole \(r\) of \(P\) is close to \(Q'\) to log precision
\(\gg t'T^{1/3}\) by (4) in Shared. In particular \(a\) is
integral at \(r\), and
\[
        (1+\nu_r(n-a^3))\log r=O(T^{10})
\]
by the height of \(P\) and \(n-a^3\ne0\). Take a reduced
denominator \(D\) of \(P\), so that we can write it as in (3).
Condition (1) gives the two scalar tests of (3) on the first
row, with indices interchanged if necessary. Its tangent
congruence holds to much higher precision. This excludes rank
three. All other steps of the stabilization and the recovery
of (1) in Shared work unchanged.

We have two fixed rational centers with global tangent equations
and, at every prime, at least one row at its own center. If
the first coordinates of the centers are equal, take a pole
of one. The other row is at its center there and (3) applies
again. So the two first coordinates differ.

## Reduction at one digit

At each sufficiently large prime exactly one row is away from
its center, since the first coordinates must agree modulo \(p\).
The other row specifies that digit. Thus the row away from
its center reduces to a point in its line section of
[Shared](Dec31Shared.md#the-two-fibers), modulo \(p\).
We may omit the finitely many primes of degeneration of the
linear parametrizations, denominators, or leading coefficients.

A rational root of either section can account for only finitely
many primes. Otherwise amplification at the matching primes of
unbounded size gives the reverse tangent equation for that root
at every prime. The match for its row's center in Shared gives
mutual contact, hence equality to that center, impossible
by the different first coordinates.

Each section has at most one irreducible nonlinear factor.
As in Shared, the Galois group on those factors must be covered
by the sets of elements fixing a root. A single factor of
degree two or three cannot suffice, since a transitive action
of either degree contains a full cycle. Therefore the only
remaining possibility is the quadratic and cubic pair of
Shared. At unramified primes acting by a 3-cycle the quadratic
row necessarily reduces modulo \(p\) to a point prescribed
by its quadratic factor, apart from the finitely many exceptions.

## At most three primes

For such a quadratic pair write the points
\[
   (Y\pm\sqrt{\Delta}\,Z)/D,\qquad Y,Z\in\mathbb Z^3,\quad
        D\ne0,\quad Z_1=0,\quad Z\ne0 ,
\]
with \(\Delta\) a nonsquare integer. The first coordinate is
rational and its cube differs from \(n\). Separate the two
coefficients in the level equation to obtain
\[
   F(Y)+3\Delta\,Y\cdot J(Z)=nD^3,\qquad
              3Z\cdot J(Y)+\Delta F(Z)=0 .
\]
These are the conditions of [Fiber](Dec31SHFiber.lean), with
coordinates numbered from zero in Lean. Put
\[
 A=J(Y)+\Delta J(Z),\qquad B=(2Y_iZ_i)_i .
\]
One of \(V=A,B\) satisfies \(b=V\cdot Z\ne0\). Otherwise
\(Y\cdot J(Z)=F(Z)=0\), and since \(Z_1=0\) the other two
coordinates of \(Z\) cancel. Then the other two coordinates
of \(Y\) cancel too, making the level a cube.

In a dyadic interval \([R,2R)\) of large integers take the primes
\(p\) with
\[
      t_p^2\equiv\Delta\bmod p,\qquad
                    DT(p)\equiv Y+t_pZ\bmod p                    \tag{4}
\]
in this row, where \(T\) takes minimum representatives. This
includes all the primes required above, outside a fixed finite
set. Put \(L=4\lfloor\log_2 R\rfloor+7\). The finite Lean theorem
[Shared.atMostThree](Dec31SHMain.lean) shows that (2) permits at
most three such primes per interval for large \(R\).
Here are the details of the deduction and of the size conditions.

* By (4) the gradient line modulo \(p\) contains
  \(A+t_pB\). Take \((u,v)\ne(0,0)\) of maximum norm at most
  \(\lfloor\sqrt p\rfloor\) with \(v\equiv t_pu\bmod p\),
  by [pigeonhole](Dec29QuadLiftShort.lean). Then
  \((v,\Delta u)\) is a second pair with the same congruence.
  Their determinant is nonzero since \(\Delta\) is nonsquare.
  The two [test vectors](Dec31SHAxes.lean)
  \(uA+vB,\ vA+\Delta uB\) have length at most
  \[
         \lfloor\sqrt p\rfloor
              (\|A\|+(1+|\Delta|)\|B\|).
  \]
* For each such vector \(w\) and \(1\le h\le L\) we have
  \(p^2\mid3w\cdot(T(p)-T(ph))\) by Taylor expansion.
  Condition (2) gives the hypothesis of [Small](Dec31SHWindow.lean),
  namely 18 times the displayed length bound times the larger
  of the two heights is strictly below \(p^2\).
  Hence the dot products agree. Invert the two tests and reduce
  modulo \(h\) to get
  \(V\cdot T(p)\equiv V\cdot T(h)\bmod h\) with \(V=A,B\).
* Take \(H=\lceil R^{7/4}\rceil\). Both
  \(3\|V\|\|T(p)\|\le H\) hold for large \(R\) by (2),
  and \(2H\le R^2\). [The logarithmic bound](Dec31SHLimit.lean)
  gives \((L+1)2H<2^L\). Since the lcm through \(L\) is
  at least \(2^L/(L+1)\), all integers \(V\cdot T(p)\) in
  the interval must have the same value \(x\).
* For the selected \(V\), put \(a=V\cdot Y\).
  The [residue calculation](Dec31SHResidue.lean) and
  [quadratic norm bound](Dec31SHCount.lean) give
  \[
         p\mid (Dx-a)^2-\Delta b^2,\qquad
        0<|(Dx-a)^2-\Delta b^2|
                \le (|D|H+|a|)^2+|\Delta|b^2<R^4
  \]
  for all large \(R\). Thus [four primes are impossible](Dec31SHBatch.lean).

The sum of reciprocals of primes in a set containing at most three
in each dyadic interval converges. The primes acting by a 3-cycle
have positive Dirichlet density by the same Chebotarev theorem as
in Shared. This contradiction proves sufficiency.

## A variant avoiding the dynamics

For a more elementary criterion one can replace the critical
minimum by \(\min_i M_i(q)\ll q^{4/3-\rho}\) with any fixed
\(0<\rho<1/3\). This version still uses Chebotarev.
Here is a direct substitute for the only observation input
used from PowerBits and the dynamical results behind it.

At each necessary prime power \(B=r^e\) and in each row
take an integral vector \(w_i\ne0\) of length \(O_n(B^{2/3})\)
on the gradient line modulo \(B\), including the factor 3.
To see the bound, the content of \(3J(T_i(B))\) with \(B\)
divides \(3n\), by contraction. The lattice has index at most
\(|3n|B^2\) and a box with more points than this index suffices.
Take \(a_i\) the centered lift of \(w_i\cdot T_i(B)\bmod B^2\).
For all \(m\le B^{\rho/2}\), if this row supplies the small
height at \(Bm\), Taylor expansion and size give exactly
\[
                       w_i\cdot T_i(Bm)=a_i.
\]
Indeed the dot product is \(O(B^{2-\rho+2\rho/3})=o(B^2)\).
If each row failed the residue test at some \(h_i\le B^{\rho/4}\),
take \(m=h_1 h_2\). Neither could then supply the small height,
by compatibility. Thus one observation has all the residues of
(3) in Shared. Its log height is within the stated bounds, and
its charge agrees with the local point to precision \(2\log B\)
by Taylor expansion at \(B\). Dividing off the content when
writing its congruence with the primitive gradient costs at most
a fixed factor. This proves all the required observation properties.

The missing construction is a pair meeting the conditions
simultaneously. In particular the [existing pair](Dec30HA.md)
achieves the stronger minimum in this last variant with
\(\rho=1/12\), without the required shared digits or the
little-oh height estimate.
