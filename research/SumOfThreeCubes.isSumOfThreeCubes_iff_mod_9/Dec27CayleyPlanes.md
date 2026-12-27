# Local approximation and a lower bound for every integral return

This is a proof on paper. The [Cayley plane identities](Dec27Cayley.md)
and several specializations have Lean proofs. The sieve and local arguments
below have not been formalized.

**Statement.** Fix an integer \(n\) which is not a cube and is outside the
classes \(4,5\bmod9\). On \(X^3+Y^3+Z^3=n\) prescribe an integral local
point at each of any finite set of primes, with any open neighborhood of
each point. One may also prescribe a real point and neighborhood. Fix any
finite Galois extension \(L/\mathbb Q\).

For all sufficiently large \(B\), there are
\[
 \gg \frac{B^3}{(\log B)^3\log\log B}
\]
distinct rational planes through the origin of the form \(N(x,y,z)^\perp\)
in [the preceding note](Dec27Cayley.md), with integer parameters of absolute
values \(\asymp B\) and primitive normal height \(\asymp B^7\), having all
the following properties.

* The section has a real point and an integral point over every
  \(\mathbb Z_\ell\), matching the prescribed neighborhoods.
* The restriction of the sum of cubes to the plane is an irreducible
  binary cubic whose splitting field has group \(S_3\) and is linearly
  disjoint from \(L\).
* Every integral point on the section satisfies
  \[
       |X+Y+Z|\gg B^6/(\log B)^2.
  \]
* The gcd of the three normal entries is bounded independently of \(B\).
  Thus the parameters \(l,m\) giving any integral return, even locally,
  have uniformly bounded denominators by the inverse formulas.

All constants may depend on the fixed data. The third assertion does not
assert existence of an integral point. In a basis of the saturated plane
lattice the outstanding question on each plane is a Thue equation.
The field condition can be iterated with \(L\) containing the earlier
fields to give an infinite sequence with jointly disjoint splitting fields.

## Moving the plane at finitely many places

Local points exist at any places where none have been specified. At three
write the desired residue as a sum of three terms in \(0,\pm1\), using a
nonzero term even for zero. Vary that unit cube by any multiple of nine
using \((1+3u)^3=1+9(u+3u^2+3u^3)\) and Hensel lifting. At primes
\(2\bmod3\), cubing permutes the residue field. At primes \(1\bmod3\)
the cubes including zero have size \((\ell+2)/3\) and their triple sum is
the whole field by Cauchy–Davenport. For a zero target residue use
\((1,-1,0)\), so there is a nonzero coordinate for the lift. The real
case is immediate.

At each specified place, perturb within the neighborhood if needed to
have \(Y+Z\ne0\). Indeed, if \(Y+Z=0\), then \(X^3=n\ne0\) and \(X\)
can be solved for locally while \(Y,Z\) vary. Set \(2k(Y+Z)=Z-Y\).
The plane with normal \((0,-1-2k,1-2k)\) contains the local point. At
that point the derivative of the restricted cubic in the radial direction
is \(3n\ne0\) in the local field. All sufficiently close projective normals
therefore work. Explicitly, adjust one coordinate to put the point on the
new plane, then scale by a cube root near one, which exists by the local
inverse function theorem. At a finite place stay inside the integral
neighborhood.

[The exact expansions](Dec27CayleyLimit.lean) give
\[
 x^{-3}N(x,1+kx^2,1)\longrightarrow (0,-1-2k,1-2k).
\]
Thus the permitted parameter triples contain a nonempty open set at each
place. At finite places take integral representatives by common scaling.
Use congruences sufficiently strong to fix the valuation of each nonzero
parameter and of at least one nonzero normal entry, choosing off the axes.
The same procedure works at any added finite set of primes.

At the real place choose an open box with compact closure inside the
permitted set, away from the axes, diagonals, \(N=0\), and the zero set of
the nonzero polynomial \(R(y,z)\) below. We can also arrange injectivity
on projective directions there. At \((4,2,1)\) the Jacobian of \(N\) is
\[
 \begin{pmatrix}
 -840&-272&432\\-1612&0&-188\\876&-16&756
 \end{pmatrix}
\]
of determinant \(-273014784\). Thus the derivative is nonsingular on a
dense open set, and by homogeneity it maps the radial line onto the
radial line there. Apply the inverse function theorem on projective
charts and shrink the box. In its dilation by \(B\), the normal has
size \(\asymp B^7\).

## Good reductions and the boundary field

For a nonzero normal \((u,v,w)\) over a field of characteristic other
than two and three, rotate to make \(w\ne0\). Clearing \(w^3\), the binary
form is \(w^3(H^3+K^3)-(uH+vK)^3\). Its discriminant is
\(-27w^6\delta\), where
\[
 \delta=(u^3+v^3+w^3)^2-4((uv)^3+(vw)^3+(wu)^3).
\]
A triple root requires one normal entry zero and equality of the cubes
of the other two. Indeed, if \(uv\ne0\), the coefficients of \(H^2K\)
and \(HK^2\) force a putative cube to be \(-(uH+vK)^3\), impossible.
If \(uv=0\) inspect the two pure coefficients. At such a triple root
all derivatives of \(\delta\) vanish.

For \(\ell>31,\ \ell\nmid n\), if \(N\) is nonzero modulo \(\ell\)
and there is no triple root, the form represents \(n\) on the plane
over \(\mathbb Z_\ell\). In the double-root case the simple and double
linear factors are independent and both defined over the residue field.
Their values may be set separately. In the separable case the projective
curve obtained by equating the restriction to \(nU^3\) is a smooth plane
cubic. The [Hasse–Weil bound, Corollary 7.2.1](https://math.mit.edu/~poonen/papers/Qpoints.pdf#page=220)
gives more than three points, hence an affine one. At any nonzero target
residue the radial derivative gives a lift. When \(\ell\equiv2\bmod3\)
and \(N\ne0\bmod\ell\), even a triple root works by bijective cubing.

For irreducibility use the [finite certificates](Dec27CayleyBoundary.lean).
At \((4,2,1)\) the normal is \((-496,-948,604)\).
The dehomogenized cubic modulo 13 has coefficients \(3,1,6,7\) in
descending order and no root. The Galois group over the rationals is
therefore transitive and contains a three-cycle. By [Chebotarev](https://kconrad.math.uconn.edu/blurbs/galoistheory/galoisaspermgp.pdf#page=11)
there are arbitrarily large primes with irreducible reduction for this
specialization. At one such fresh prime, greater than 31 and prime to
\(n\), impose this parameter triple modulo the prime.

To force a new ramified prime let \(F(t)=\delta(N(t,2,1))\). Then
\(F(11)\equiv17,\ F(28)\equiv187\bmod289\), so 11 is a simple root
modulo 17. Some primitive irreducible nonconstant factor over the rationals
has multiplicity one, contains this root modulo 17 and is prime to the
remaining factors over the rationals. Infinitely many primes divide its
nonzero values by Schur's theorem. For completeness, if their product
were \(M\), translating the polynomial to have nonzero constant \(a\)
and evaluating at \(aMt\) would give a nonconstant integer polynomial
after division by \(a\), always \(1\bmod M\). Its values of absolute
value greater than one give a contradiction.

Avoid all fixed bad primes, the ramification of \(L\), the discriminant
and leading coefficient of this factor and its resultant with the
complement. At a new prime \(b\) so obtained, \(F\) has a simple root.
Choose a lift modulo \(b^2\) with \(v_b(F)=1\) and fix the other two
parameters to \(2,1\bmod b^2\). The nonzero derivative ensures a nonzero
normal and excludes a triple root. Thus both extra places have integral
local points. The valuation of the discriminant is odd at \(b\) in a
chart using a unit normal entry. The splitting group must be \(S_3\)
and its quadratic subfield ramifies at \(b\). Every nontrivial Galois
subextension contains that quadratic subfield, proving the claimed
disjointness.

## Uniform control away from a fixed set

At a prime \(\ell\) where \(xyz\) is a unit, discard any parameters with
\(N_i=0,\ N_j^3=N_k^3\) for some cyclic ordering, including zero normals.
Outside a fixed finite set, for each fixed unit \(z\) this discards only
\(O(1)\) choices for \(y\bmod\ell\) and for each such pair only \(O(1)\)
choices for \(x\bmod\ell\).

Indeed take \(R(y,z)\) to be the product of the three resultants in \(x\)
of the two displayed conditions, dividing the first polynomial by \(x^2\)
for \(i=x\) only. This is homogeneous since the input pairs are homogeneous.
The specializations at \(y=2,z=1\) of the three normal entries are
\[
 x^2(-3x^3+19x^2-45x+37),\quad
 -4x^5+20x^4-40x^3+40x^2-12x-4,\quad
 x^5-x^4-5x^3+13x^2-12x-4.
\]
The resultants reduce to \(4,3,1\bmod5\), respectively, by the Sylvester
determinants. Here the first polynomial of each pair keeps its full degree.
Even if the second loses degree, the corresponding extra power of the
leading coefficient of the first is a unit. In particular \(R\ne0\).
Exclude its content primes. With \(z\) a unit, homogeneity gives a nonzero
polynomial in \(y\).

For \(y\ne z\), \(N_y,N_z\) as polynomials in \(x\) have equal nonzero
constant term \(-y^2z^2(y-z)^3\). The polynomial \(N_x/x^2\) has a
nonzero leading term for \(y+z\ne0\) and a nonzero quadratic term otherwise.
For \(y=z\), the normal entries are zero and the pair of opposite entries \(\pm y^2x^3(y-x)^2\), by cyclic rotation of the tie
identity. Thus among units only \(x=y\) is discarded in this case. This
also shows positive allowed density at every prime outside the finite set.

Use a finite set \(\mathcal S\) containing the primes at most 31, the
divisors of \(n\), the prescribed primes, the content primes and the
two auxiliary places. Apply the preceding finite-place construction
to impose fixed congruences at all these primes, using the special
congruences at the two auxiliary places. Choose those two places outside
the other fixed sets. The parameter residues may be refined to make all
three parameters nonzero in the local fields and to bound the valuations
of the normal gcd.

## A positive proportion of prime parameters

Let \(C\) be a sufficiently large fixed positive constant, to be chosen
last. Choose signed fixed integers \(c_x,c_y,c_z\) and distinct primes
\(h,p,q,r\equiv2\bmod3\) with
\[
  x=c_x hp,\qquad y=c_yq,\qquad z=c_zr,\qquad
 h\asymp C\log B,\quad p\asymp B/(C\log B),\quad q,r\asymp B.
\]
Take the signs from the real box and include the exact fixed
\(\mathcal S\)-valuations in each \(c_i\). Choose fixed reduced classes
for the primes by CRT, so the products match the congruences after
stripping those valuations. At three the required unit of \(hp\)
must be \(1\bmod3\), and those of \(q,r\) must be \(2\bmod3\). Correct
any conflicting sign modulo three by including in the corresponding
\(c_i\) one further fixed prime \(2\bmod3\), using distinct new primes
outside \(\mathcal S\). At each such prime impose that the other two
coordinates are units and unequal modulo it. Then \(N\) has a unit
entry by the edge formula and the cube map gives local solubility.
Include these primes in \(\mathcal S\). For \(hp\), first choose a class
for \(h\) and then the required class for \(p\). At the new primes all
conditions on units are free to choose as just described.

Take the four primes independently in fixed relative subintervals of
the indicated scales whose entire product box maps into the desired
dilated box. The intervals for \(q,r\) can be chosen disjoint. The
[prime number theorem in fixed progressions](https://arxiv.org/pdf/2209.11816#page=2)
gives a total of
\[
 \asymp B^3/((\log B)^3\log\log B)
\]
tuples. As \(B\to\infty\) with \(C\) fixed the leading constant is
independent of \(C\), since the two changes of interval length cancel.

Sieve out the bad reductions above at \(\ell\notin\mathcal S\) with
\(\ell\nmid xyz\). For each fixed finite set of these primes the unit
triples are asymptotically independent and uniform by the same prime
number theorem and CRT. The product of the allowed densities is positive
since every factor is positive and the losses are \(O(\ell^{-2})\).

Here are the tail estimates justifying passage to all primes.

* For \(\ell\le\sqrt B\) with \(\ell\nmid xyz\), fix \(h,r\). There
  are boundedly many classes of \(q\), then boundedly many classes of
  \(p\), modulo \(\ell\). The [Brun–Titchmarsh bound](https://encyclopediaofmath.org/wiki/Brun-Titchmarsh_theorem)
  applied twice gives a loss \(O(\ell^{-2})\) as a proportion of the
  tuples. Indeed the logarithms of the two prime ranges divided by
  \(\ell\) are each \(\gg\log B\) for large \(B\), and the fixed
  progressions cost only fixed constants.
* For \(\ell>\sqrt B\) with \(\ell\nmid xyz\), fix \(q,r\). The integer
  \(R(y,z)\) is nonzero by the real box and bounded by a fixed power of
  \(B\), so it has only \(O(1)\) such prime divisors. For fixed \(h\)
  there are \(O(1+B/(C\ell\log B))\) possible integers \(p\) for each.
  This is a vanishing proportion of the prime choices.
* At \(\ell=h,p,q,r\) precisely one parameter vanishes. Exclude equality
  of the other two modulo \(\ell\). At \(h\) fix \(h,r\) and apply
  Brun–Titchmarsh to \(q\), losing proportion \(O(1/h)\). At \(p\)
  fix \(p,r\) and count the integers \(q\) in one class, losing at most
  \(O((1+B/p)\log B/B)\). At \(q\) or \(r\) fix that prime and \(h,p\)
  and count the remaining prime in one class in the same way.
  All these losses tend to zero. The edge formula and bijective
  cubing now apply.

This proves a positive lower proportion independent of the fixed \(C\)
in the limit. The normal is primitive outside \(\mathcal S\) and its
gcd is bounded at the fixed primes.

## Excluding small sums

By [the square divisors](Dec27CayleyDiv.lean), taking \(d=hp,e=q,f=r\),
any integral return in the surviving family requires
\[
 (hpqr)^2\mid S^3-n,\qquad S=X+Y+Z.
\]
Here the coprimalities follow exactly from the edge conditions. For
fixed \(p,q,r\), cubing is an automorphism on units modulo \((pqr)^2\).
Thus at most one integer \(S\) in
\[
 |S|\le c B^6/(C\log B)^2
\]
can work, with \(c>0\) fixed sufficiently small from the ranges. This
candidate is independent of \(h\). The integer \(S^3-n\) is nonzero by
the noncube hypothesis and is \(O(B^{18})\). There are at most
\(O(\log B/\log\log B)\) primes \(h\) from the prescribed interval
dividing it. Before sieving the number of choices for \(h\) is
\(\gg C\log B/\log\log B\). Thus an \(O(1/C)\) proportion of the
original tuples accounts for all possible small returns. Choose \(C\)
large enough to leave a positive proportion.

Finally the normal direction determines the parameter direction inside
our box. The parameter gcd is bounded since its seventh power divides
the normal gcd. Each direction gives only boundedly many integer triples,
and each triple determines its primes up to the order of \(h,p\).
This proves the distinct-plane count and the stated height and sum bounds.

The result exhibits many everywhere locally soluble choices with very
large minimum possible sum. It neither excludes large integral solutions
on them nor implies any lower bound for solutions off the selected planes.
