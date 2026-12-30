# Primitive diagonal planes with integral local multipliers

Write \(F=X^3+Y^3+Z^3\). Fix a noncube signed integer \(n\) outside
\(4,5\bmod9\), a finite set \(S\) of primes, a choice
\(j\in\{1,2\}\) and a nonempty open interval \(I\subset\mathbf P^1(\mathbf R)\).

**Theorem on paper.** There are infinitely many distinct primes
\(\ell\equiv j\bmod3\) and integers \(u,v,z,d\) satisfying
\[
\begin{gathered}
 M=u^3+v^3,\qquad z^3+M=n d^3,\qquad |u+v|=\ell,\qquad
 (u:v)\in I,\\
 (u,v)=(z,d)=1,\qquad (M,6nzd)=(d,210n)=1,\qquad
 p\nmid d\quad(p\in S).
\end{gathered}                                                    \tag{1}
\]
Here \((\ ,\ )\) denotes positive gcd. We may insist that
\[
 |u|,|v|,|z|,|d|\asymp\ell,\qquad
 |v^3-u^3|,\ |z^3+n d^3|\asymp\ell^3 .
\]
For fixed data and any \(\epsilon>0\) at least
\(\gg H^{2/3-\epsilon}\) distinct such primes occur with all four
coordinates of absolute value at most \(H\), for all sufficiently
large \(H\). The constants can depend on the data and on \(\epsilon\).

For each of these infinitely many distinct primitive planes
\((X,Y,Z)=(u b,v b,a)\), one has all the following.

* The binary equation
  \[
                              a^3+M b^3=n                         \tag{2}
  \]
  has a solution in every \(\mathbf Z_p\) with **\(b\) a unit**.
  Its known rational solution is \((z/d,1/d)\).
* Every prime dividing \(M\) has a unit cube root of \(n\) over
  \(\mathbf Z_p\). The only possible prime \(2\bmod3\) of \(M\)
  is \(\ell\), and \(\ell\parallel M\) in both choices of \(j\).
* The smooth projective completions of (2) and \(a^3+b^3=M\)
  have positive rational rank. More explicitly, put
  \[
                     W_k:\quad y(y+k)=x^3 .
  \]
  The two integral points
  \[
   P=(-uv,-u^3)\in W_M,\qquad
   Q=(nzd,nz^3)\in W_{nM}
  \]
  have infinite order. Their doubled abscissas have reduced
  denominators \(\asymp\ell^6\). The root number of either one
  of the two curves may be specified in place of \(j\), keeping
  the other assertions.

These are statements at the exact level \(n\). They leave open the
existence of a single pair of integers satisfying (2). The unit
condition on \(b\) is local, with \(b\) allowed to change with \(p\).
An integral point with *any* \(b\) would give three integral cubes.
For comparison the earlier [sixth-power planes](Dec28Six.md) impose
an extra requirement on 2 at the primes of \(n\).
The proof below uses and extends the
[prime numerator construction](Dec29AGIPfaff.md). The main new
condition on its rational point is \((z,d)=1\). This gives the
local unit solutions and simultaneous control over the two
integral points.

## Local solutions and multiplicative properties

Take a tuple as in (1) with \(\ell\nmid 6uv\). The prime \(\ell\)
does not divide \(u^2-uv+v^2\), which is \(3u^2\bmod\ell\).
For any prime \(p\ne3\) dividing this quadratic form,
\(-u/v\bmod p\) is a primitive cube root of unity. This uses
\((u,v)=1\). Thus \(p\equiv1\bmod3\). If \(p\mid M\), equation (1)
gives \(n=(z/d)^3\bmod p\), a nonzero cube which lifts since
\(p\ne3\). In particular the binary cubic in (2) is irreducible
over \(\mathbf Q\), because \(\ell\parallel M\).

For \(p\nmid d\) the rational point itself works locally.
For \(p\mid d\) we have \(p\ge11,\ p\nmid nM\) and
\(M\equiv-z^3\bmod p\). Nonsingular binary cubics represent
every nonzero residue at these primes. For this form it also
follows from the Hasse bound since there are at most three
points at infinity. If the solution has \(b=0\), take
\((a',b')=(0,-a/z)\) instead. Now \(3M(b')^2\) is a unit and
we lift with \(a'\) fixed. This proves the full local assertion.

## The two integral points

The marks on \(W_M,W_{nM}\) follow by expansion. For \(a,b,c\)
with \(a\ne0,\ a\mid b,\ (b,c)=1\), suppose
\(x^3=a^2bc,\ y=ac,\ k=a(b-c)\). This gives a point on \(W_k\).
The tangent formula is
\[
 x(2P)=\frac{x(x^3-2k^2)}{(2y+k)^2}
      =\frac{x\{9bc-2(b+c)^2\}}{(b+c)^2}.
\]
Thus for \(b+c\ne0\) the reduced denominator is between
\((b+c)^2/9\) and \((b+c)^2\). Indeed, \(xbc\) is coprime to
\(b+c\). Use \((a,b,c)=(1,v^3,-u^3)\) and
\((a,b,c)=(n,n d^3,z^3)\). In the latter case \((z,n)=1\)
follows from (1). Our size choices now give the asserted
denominators.

For clarity, the infinite order conclusion can be seen directly
without a torsion classification. The map
\((x,y)\mapsto(4x,4(2y+k))\) identifies \(W_k\) with
\(Y^2=X^3+16k^2\). A rational torsion point on this integral
short model has integral coordinates by the Nagell–Lutz theorem.
The doubled points for large \(\ell\) violate this condition.
Alternatively, at any odd prime of the reduced denominator one
can use the torsion-free formal group. In our case both
\(v^3-u^3\) and \(z^3+n d^3=2z^3+M\) are odd.

The curves \(a^3+b^3=M\) and \(a^3+M b^3=n\) have nonconstant
maps to \(W_M,W_{nM}\), respectively. The first sends
\((a,b)\) to \((-ab,-a^3)\), the second sends
\((a,b)\) to \((na/b^2,na^3/b^3)\). They extend to the smooth
projective curves and induce isogenies of Jacobians. Both sources
have rational points, so both have positive rational rank.

For the root number assertion, use the
[sign formula recalled here](Dec26IntegerCoordinateBSD.md)
for the Fermat cubic, which is isogenous to \(W_k\) for the
same \(k\). For the positive cube-free representative \(k_0\)
of the absolute cube class the sign is
\((-1)^{r(k_0)-t(k_0)-1}\), where \(r\) counts distinct primes
\(2\bmod3\), and \(t\) is 1 for \(k_0\equiv\pm1\bmod9\) or
\(3\parallel k_0\), otherwise 0. In the construction \(M\bmod9\)
is fixed in advance of choosing \(j\), and \(3\nmid M\). Since
\((M,n)=1\), changing \(j\) toggles \(r\) by one on *both*
curves while preserving \(t\). No parity theorem for rational
ranks is needed here.

## Avoidance in the tangent chart

We give the changes to the construction in
[Dec29AGIPfaff](Dec29AGIPfaff.md). Let \(A=(a,b,c,r)\) be a
primitive center on \(G(X,Y,Z,D)=F(X,Y,Z)-nD^3=0\). Write
\(J(A,L)=a^2L_1+b^2L_2+c^2L_3-nr^2L_4\) and \(U(W)=W_1+W_2\).
For \(J(A,L)=0\) put
\[
                        \Psi_A(L)=G(L)A-3J(L,A)L .
\]
It is invariant under adding a multiple of \(A\) to \(L\).

At a prime \(p\nmid6n\) exclude the finite geometric set
\[
 \{a=b=0\}\quad\cup\quad\{c=r=0\}\quad\cup\quad
                       \{a=b,\ c^3=-nr^3\}.                    \tag{3}
\]
In particular the second set now includes the nonrational flexes.
Outside this set we can arrange
\[
 U(\Psi_A(L))\ne0,\qquad
                   (\Psi_A(L)_3,\Psi_A(L)_4)\ne(0,0)                \tag{4}
\]
over the residue field.

If \(s=a+b\ne0\), use \(L=(v,-v,z,d)\) with
\(z^3-nd^3\ne0\) and \(cd-rz\ne0\). Then \(U(\Psi)=sG(L)\ne0\)
and the determinant of the last two components of \(\Psi,L\)
is \(G(L)(cd-rz)\). For \(a\ne b\), take \((z,d)=(1,0)\) if
\(r\ne0\), and \((0,1)\) otherwise. Solve the tangent equation
for \(v\). For \(a=b\), take \((z,d)=(nr^2,c^2)\) and \(v=0\).
Here \(c^3\ne nr^3\) since \(2a^3\ne0\), and
\(c^3\ne-nr^3\) by (3). If \(a+b=0\), both \(a,c\) and \(r\)
are nonzero. Use \(L=(-c^2,-c^2,2a^2,0)\). This gives
\(U(\Psi)=24a^4c^3\ne0\). Either \(G(L)\ne0\), so the last
coordinate is nonzero, or the third coordinate is
\(-24a^6c\ne0\).

## Centers meeting the enlarged condition

Include all primes of \(210n\) in \(S\). We need centers with (3)
excluded outside \(S\), and at the primes of \(S\) we instead
require the local choices of [Dec29AGIPfaff](Dec29AGIPfaff.md),
namely unit \(U\) and fourth coordinate after one common division
by \(g\), where \(g=1\) except possibly \(g=3\) at three. Require
also the third coordinate to be a unit at primes \(p\ge5\) of \(n\).
This last requirement already holds for the Richmond endpoint there.
In its raw order the point reduces to \((1,-1,0,d)\) with
\(d\ne0\), up to scaling, the omitted coordinate is the first,
and the indicated direction preserves that point.

Use the same first Richmond endpoint with a generic allowed parameter
\(v_0\), and the same endpoint for three if \(9\nmid n\). The
verification at the first endpoint away from three in that proof
misses only the newly added condition \(c=r=0\). This can fail only
at finitely many primes \(p\notin S\). Use a further Richmond
endpoint, with parameter \(v_2\) divisible by all these primes,
otherwise generic. In the notation \(K=nd_0^3/9\) there, the
raw point modulo each such prime is proportional to
\((1,-1,0,0)\) since \(p\nmid K\). The selected omitted coordinate
is again the first. Hence the reduction avoids all of (3).
All these choices concern projective reductions of primitive tuples.

Here are details to ensure that adding this endpoint preserves the
avoidance argument. For \(9\nmid n\) use the same seed path and
initial permutations as in the joining step of
[Dec29AGIPfaff](Dec29AGIPfaff.md). Evaluate the seed path at
\(t(2-t)\) and the Richmond path at a rational function \(v(t)\)
with values \(v_0,\infty,v_2\) at \(0,1,2\), respectively.
For instance interpolate the numerator over the denominator \(t-1\),
with numerator 1 at \(t=1\). Take their chord. At 0 and 2 this
produces the two Richmond endpoints with the same permutation, since
the seed starts at a boundary flex. At 1 it produces the same
permuted endpoint at three. When \(9\mid n\) the first Richmond
endpoint already works at three. In this case interpolate directly
between the two Richmond parameters without a chord.

In either case the resulting path \(C(t)\) can be deformed to
avoid (3) over the algebraic closure at every finite parameter,
retaining its stated endpoints. To recall the argument, take the
dominant map \(g:\mathbf A^2\dashrightarrow X_n\) of
[Dec29AGIPfaff](Dec29AGIPfaff.md) and form
\[
                   g(V)\star(C(t)\star g(W)).
\]
Off the base locus, the inverse image of any fixed point has
codimension at least two. On open sets where both independent input
maps are smooth and dominant this follows from counting lines through
a fixed point on the smooth cubic surface, including its finitely
many contained lines. A divisorial exception on the complement would
be vertical in one input. The other input stays dominant, and taking
a chord with the specialized point of the first input is birational.
After removing a common polynomial factor the base locus also has
codimension at least two. Choose \(V_0=W_0\) so the two chords are
defined and cancel at all prescribed endpoints, possible for a general
choice. Replace \(V,W\) by \(V_0+h(t)V',V_0+h(t)W'\), where \(h\)
is the product of the linear factors of the endpoint parameters.
Off their zeros this substitution is invertible with \(t\) retained.
The bad set of dimension at most three projects into a proper closed
subset after closure in the four variables \(V',W'\). Each endpoint
is affine rational and avoids (3) for noncube \(n\).

On the resulting path univariate Bézout leaves only finitely many
primes to control. At each of them approximate the appropriate good
endpoint above by CRT. This retains precisely the needed reductions
and local direction choices. We can take centers with all coordinates
nonzero and \(a^2\ne b^2\), since this holds at the generic first
Richmond endpoint. Only finitely many parameter values must be removed
for each of these open conditions. One fixed center now suffices.

## A primitive tangent lattice and prime values

Use a full integral basis \(T,V\) of
\(\ker_{\mathbf Z}J(A,-)/\mathbf Z A\), lifted to the kernel.
This quotient is free since \(A\) is primitive, and both kernel
and quotient commute with extension to \(\mathbf Z_p\). In the
kernel statement one can first divide the normal row by its content.
Set
\[
  (X,Y,Z,D)=\Phi(x,y)=\Psi_A(xT+yV)/g,\qquad f=X+Y .
\]
In case \(g=3\) all first three center coordinates are units modulo
three and the fourth is too. Then \(G(L)=J(A,L)^3\) as polynomials
modulo three, so *all* coefficients of \(\Phi\) are integers.
Using the full lattice ensures that (4) and the conditions at
\(S\) are realized by parameter residues. Indeed, away from \(S\)
there is a unit coefficient of the normal row for lifting each
tangent direction. Translation along \(A\) does not change the map.

For convenience recall why \(f\) is irreducible and the map is
base-point-free, as in [the tangent chart](Dec29AGIPfaff.md).
Write \(s=a+b,\ w=L_1+L_2\). We have
\[
         (wc-sL_3)^3+n(sL_4-wr)^3=-s^2 U(\Psi_A(L)).
\]
The two linear forms on the left are independent on the quotient.
Their common kernel would require \(sL-wA\) to be proportional to
\((1,-1,0,0)\), which fails the tangent condition unless the
multiple is zero. Thus \(f\) is irreducible by the noncube
hypothesis. The quadratic \(J(L,A)\) is nonsingular in the ambient
space, so it does not vanish identically on the tangent hyperplane.
Projection from \(A\) then recovers a general input direction.
Hence the map is nonconstant, and it has no common geometric base
point since such a point would make all coordinates divisible by
the irreducible \(f\). It parametrizes a cubic spanning the tangent
plane. In particular none of its coordinates is proportional to \(f\)
as all four coefficients of the tangent plane are nonzero.

There is no common geometric zero of \(Z,D\) on the parameter
line, since otherwise \(X^3+Y^3=a^2 X+b^2 Y=0\), contrary to
\(a^2\ne b^2\). Similarly there is no common geometric zero of
\(X,Y\), since \(Z^3=nD^3,\ c^2Z=nr^2D\) would force \(n\)
to be a rational cube. Thus \(R=\operatorname{Res}(Z,D)\ne0\),
and each resultant of \(f\) with an individual coordinate is
also nonzero.

Take one parameter residue class \((x_0,y_0)\bmod m\) with
\(m\) the product of primes of \(S\) and \(R\), each taken once.
Use the conditions at \(S\) and use (4) for all remaining primes
of \(R\). Thus \(f\) is a unit at all primes of \(m\), \(D\) is
a unit at \(S\), \(Z\) is a unit at primes \(p\ge5\) of \(n\),
and at least one of \(Z,D\) is a unit at each prime of \(R\).
At every prime outside \(m\) we can still attain a unit value
of \(f\) by (4). In particular neither \(f\) nor the translated
polynomial has a fixed prime divisor. The class fixes
\(X^3+Y^3\bmod9\) since it fixes \(X,Y\bmod3\).

Choose a sign \(\sigma\) such that
\(\sigma f(x_0,y_0)\equiv j\bmod3\).
The map \((X:Y)\) on the real parameter line is surjective,
since \(X,Y\) are coprime cubics and every real binary cubic
has a projective real zero. Choose an open cone of parameters
with \((X:Y)\in I\) and
\[
  XYZD f (Y^3-X^3)(Z^3+nD^3)\ne0,\qquad \sigma f>0 .
\]
Only finitely many projective directions must be deleted from the
nonempty open inverse image of \(I\), and reversing sign permits
the indicated orientation. For a unimodular integral matrix \(U_0\)
taking \((1,1)\) to a primitive integral vector in this cone, put
\((x,y)=(x_0,y_0)+mU_0(h,k)\), interpreting pairs as column vectors.

Apply [Heath-Brown and Moroz, Theorems 1 and 2](https://ora.ox.ac.uk/objects/uuid%3Af9bbed32-c170-427e-b683-8fd72a426827/files/m98f5c889f0f41496bdbd5f3cfca2b711#page=1)
to the fixed form \(\sigma f\circ U_0\) and fixed translated
lattice, as in [the quantitative argument](prime_progressions_uniform.md).
For \(h,k\) in their box of scale \(B\) and shrinking relative
side about direction \((1,1)\), this gives \(\gg B^{2-\delta}\)
primes \(\ell=\sigma f(x,y)\asymp B^3\) for any \(\delta>0\).
The primes can be counted without multiplicity. Indeed \((x,y)\)
is primitive by homogeneity. A fixed sufficiently large prime
value yields at most three projective residue classes modulo that
prime. Within one class the determinant of two inputs is
\(O(B^2)<\ell\), hence zero, and primitivity and sign then give
the same input.

Now put \((u,v,z,d)=\Phi(x,y)\). The cone gives the size bounds.
The four resultants with \(f\) guarantee \(\ell\nmid uvzd\) once
\(\ell\) is sufficiently large. Hence \((u,v)=1\). Any common
prime of \(z,d\) would divide \(R\) by primitivity of the input,
contradicting the prescribed class. Then \(M=nd^3-z^3\) is
coprime to \(d\). It is coprime to 6 by the prime sum, and
coprime to \(n\) by the extra conditions on \(Z\) above. It is
therefore coprime to \(z\) as well. Distinct primes give distinct
planes since \((u,v)=1\). Taking \(B\) a sufficiently small
constant times \(H^{1/3}\) gives the stated quantitative bound.

## Lean checks

* [Direction](Dec29ICNDiagonalDirection.lean) checks (4) over a
  field of characteristic different from 2 and 3.
* [Local](Dec29ICNDiagonalLocal.lean) checks the cube condition at
  coefficient primes, local solubility and integral recovery from
  (2). [Unit](Dec29ICNDiagonalUnit.lean) strengthens local
  solubility to the unit condition.
* [Marks](Dec29ICNDiagonalMarks.lean) checks the two integral
  equations and the denominator divisibilities from the tangent
  formulas.

The remaining geometric, analytic, rank and sign arguments above are
on paper. The checks use the local files cited in their imports and
the standard Lean dependencies recorded by the axiom prints.
