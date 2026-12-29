# Restricting every denominator prime to a quadratic and a cubic splitting condition

Fix a noncube \(n\in\mathbf Z\) avoiding \(4,5\bmod9\), two nonzero integers
\(m,\Delta\), and any finite set of primes \(S\).

**Theorem.** On \(x^3+y^3+z^3=n\) there is a Zariski dense set of rational
points \((X,Y,Z)/d\), with \(X,Y,Z,d\in\mathbf Z\), such that

* \(d>1\) is coprime to \(6nm\Delta\) and to every prime in \(S\),
* each of \(X,Y,Z\) is separately coprime to \(d\),
* at **every** prime \(\ell\mid d\), both \(R^3=m\) and \(J^2=\Delta\)
  have solutions in \(\mathbf F_\ell\).

Thus one can take \(m=n,\ \Delta=-3\) to require every denominator prime
to split completely in \(\mathbf Q(\omega,\sqrt[3]n)\).
The same congruences hold modulo the entire exact denominator, by Hensel
lifting and CRT. The points come in infinitely many distinct plane cubic
sections. Each section here has a one-variable integer polynomial family
with denominator of degree 36 whose absolute value is the exact common
denominator at every integer argument, and whose prime divisors satisfy
the conditions above. One can select arbitrarily large pairwise coprime
denominators within each family.

This is a paper argument. [Dec29AGISplit.lean](Dec29AGISplit.lean) checks
the discriminant, the field identities forcing both roots, and the local
ring calculations indicated below. The analytic prime-values theorem,
existence of the charts with these prime values, and the global theorem
above are outside that file.

## 1. An initial cubic chart and the prime-values input

Write \(X_n\) for the projective surface \(\sum X_i^3=nD^3\). Start with
an integral homogeneous cubic tuple on two parameters, mapping to \(X_n\),
whose last coordinate \(f_0\) is irreducible over \(\mathbf Q\), with
\(f_0(1,0), f_0(0,1)\) coprime, and with nonconstant image. This is the
existing construction in [prime_progressions_uniform.md](prime_progressions_uniform.md).
More precisely, take \(M=e=r=1\) in
[centers_of_base](UniformAllTargets.lean) with
[first_base_free](UniformFirstBaseFree.lean), followed by
[pencil_from_local_center](UniformLocalCenterCriterion.lean).
The [PencilAt conclusion](UniformPrimeProgressions.lean) includes a nonzero
fixed bound on common divisors of the denominator and one numerator at
primitive parameters. This rules out a constant map, since the denominator
is unbounded already at \((j,1)\) as \(j\) varies. Its irreducibility
then rules out any common geometric base point of the tuple.

We use [Heath-Brown and Moroz, *On the representation of primes by cubic
polynomials in two variables*, Theorem 1](https://ora.ox.ac.uk/objects/uuid%3Af9bbed32-c170-427e-b683-8fd72a426827/files/m98f5c889f0f41496bdbd5f3cfca2b711#page=1).
For an irreducible integral binary cubic \(f\) with coprime endpoint
values, any parameter class \((u,v)\equiv(u_0,v_0)\bmod M\) such that
\(\gcd(f(u_0,v_0),M)=1\) gives infinitely many positive prime values.
Indeed the original form is primitive, hence irreducible over the integers.
No prime of \(M\) divides a translated value, and at all other primes
the parameters still cover both endpoints modulo the prime. Thus the
translated polynomial has no fixed prime divisor and in particular its
content is 1, as needed for the primitive normalization in Theorem 1.
The positive sign also agrees with the count on page 2, where the sign
of the leading value can be set by negating the free variables.
Both uses below concern **fixed** forms and moduli.

Two elementary properties will be useful for all such nonconstant
charts at a noncube target. No numerator is proportional to \(f\).
Otherwise the image would lie in a section \(X_i=cD\), \(c\in\mathbf Q\),
a smooth plane cubic because \(c^3\ne n\). This contradicts Riemann–Hurwitz
for a nonconstant map from \(\mathbf P^1\). The same reasoning rules out
\(X_i=X_j\) identically. The relation \(X_i=-X_j\) cannot hold at an affine
rational point since \(n\) is a noncube. In particular every numerator is
coprime as a binary form to \(f\), by irreducibility. The three projective
resultants exclude only finitely many primes at which a primitive
parameter pair might give a numerator and denominator both zero modulo
that prime.

Apply the prime-values result with \(M=1\) to the starting chart. Take
an arbitrarily large prime value \(P\nmid 6nm\Delta\) avoiding these resultants
and the finitely many exceptional parameters just described. A pair
giving a prime is primitive by homogeneity. This gives a point
\[
                A=(a,b,c,P)
\]
on \(X_n\) with \(abc\) prime to \(P\) and \(a^2,b^2,c^2\) pairwise distinct.

## 2. A transposition at the old denominator prime

Use the polar \(M(B,T)=\sum B_i^2T_i-nB_D^2T_D\), and
\(G(T)=M(T,T)\). For \(M(A,T)=0\) let
\[
                  \Psi(T)=G(T)A-3M(T,A)T .
\]
This lies on \(X_n\), and is unchanged by adding a multiple of \(A\)
to \(T\). On the two-dimensional quotient by \(A\), the denominator
form is, up to a nonzero scalar, the boundary cubic on
\(a^2 u+b^2 v+c^2 w=0\). Indeed \(G(PT-T_D A)=P^2\Psi_D(T)\).
Its projective rational zeros would be rational boundary points, which
by Fermat for exponent three must be permutations of \((1,-1,0)\).
These are excluded by the distinct squares. Its discriminant square
class \(\delta\) has **odd** valuation at \(P\). In the displayed line
coordinates the binary form \(c^6(u^3+v^3)-(a^2u+b^2v)^3\) has discriminant
\[
       -27 c^{12}\prod_{\epsilon,\eta=\pm1}(a^3+\epsilon b^3+\eta c^3).
\]
The all-positive factor is \(nP^3\) and the other factors are units at
\(P\). Changing the basis or scaling the form preserves the square class.
This identity is **tangent_discr** in Lean.

Here are details ensuring coprime endpoint values for this new tangent
chart. At every prime we can find an integral local \(T\) in the kernel
of \(M(A,\cdot)\) such that the last coordinate of \(\Psi(T)\) is a unit
after dividing the whole tuple by a local factor \(g_\ell\), equal to
1 except possibly at 2 and 3.

* At \(P\), take \(T_D=1\), and reduce the other entries to
  \((b^2,-a^2,0)\) modulo \(P\), lifting one entry by its unit coefficient.
  Then \(M(T,A)\equiv-abc^3\not\equiv0\bmod P\).
* Elsewhere take \(T_D=0\). Divide \(a,b,c\) by their common gcd to
  define the same tangent condition using primitive squared coefficients.
  At \(\ell>3\) the plane of directions cuts out a line in the boundary
  plane. The smooth Fermat cubic contains no line, so some direction
  has nonzero cubic value, and it lifts by a unit coefficient.
* At 2 or 3, if a primitive squared coefficient vanishes modulo the prime,
  lift the corresponding coordinate vector. Otherwise take the first
  two entries equal to 1 and solve for the third. At 3 the third entry
  is \(1\bmod3\), so \(G(T)\equiv3\bmod9\). The entire tuple is divisible
  by 3 and we use \(g_3=3\). At 2 the third entry is \(2\bmod4\), so
  \(G(T)\equiv2\bmod4\). Also \(M(T,A)\) is even since \(a,b\) have
  the same parity. We use \(g_2=2\).

Take a global integral direction \(U\) approximating those at 2 and 3
to sufficient precision. This is ordinary CRT in the free lattice
\(\ker M(A,\cdot)\), which has the indicated local kernels after tensoring
since one may divide the row by its content. Put \(g=g_2g_3\).
At each prime dividing the nonzero \(\Psi_D(U)/g\), necessarily \(>3\),
choose a second direction \(V\) with unit raw denominator by the same
local construction. Choose \(V\) independent of \(U\) modulo \(\mathbf Q A\)
by avoiding a proper rational subspace in this full-rank CRT class.
Then
\[
                 \Psi(xU+6yV)/g
\]
has integral coefficients, and its denominator \(f\) has coprime
endpoint values. This chart is nonconstant. For example the restriction
of \(M(T,A)\) to the two-dimensional quotient is nondegenerate, since
the diagonal form with entries \(a,b,c,-nP\) is nondegenerate and the
kernel of \(M(A,\cdot)\) is the orthogonal space of the isotropic vector
\(A\). General \(T\) therefore gives a point distinct from \(A\), and
the joining line recovers its parameter.

If \(\Delta\) is a rational square replace it by \(-3\), retaining the
original excluded primes. We can prescribe simultaneously at an
arbitrarily large new prime value \(\pi=f(x,y)\)
\[
       \left(\frac{-3}{\pi}\right)=
       \left(\frac{\Delta}{\pi}\right)=
       \left(\frac{\delta}{\pi}\right)=-1 .
\]
Indeed take a common modulus for the three quadratic characters. The
first two are either identical or independent, and the third is
independent of them by its odd valuation at the fresh prime \(P\).
These statements follow directly from the injectivity of the
square-class to quadratic-character correspondence (quadratic
reciprocity and CRT). Their joint image thus contains the indicated
signs. Choose a parameter pair giving a unit modulo the modulus by CRT
on the endpoints. Scaling the pair by a unit multiplies the three
character values by those of the scaling unit, since \(f\) is cubic.
Choose the desired class and apply the prime-values result once more.
Avoid all finitely many previously excluded primes, \(S\), the primes of
\(6nm\Delta\), the discriminant of \(f\) and the coordinate resultants.
In particular \(\pi\equiv2\bmod3\).

Use a unimodular parameter change taking \((1,0)\) to the chosen primitive
pair. Denote the affine chart in parameter \(v\) by \(\Phi(v)\), with
denominator
\[
                     f_1(v)=\pi v^3+b_1v^2+c_1v+d_1 .
\]
At infinity the exact denominator is \(\pi\).
The root at infinity modulo \(\pi\) is simple and the remaining quadratic
irreducible, by the discriminant sign. In particular \(b_1\) is a unit,
and every \(v\in\mathbf Z_\pi\) gives a \(\pi\)-integral point.

## 3. A change of variable of degree 12

Put \(s=\lambda(v+b_1/(3\pi))\) for a nonzero rational \(\lambda\)
to be chosen. The pole polynomial becomes, up to scalar,
\(F(s)=s^3+ps+q\). Over \(\mathbf Q_\pi\) the roots \(v_2,v_3\)
of \(f_1\) lifting the finite pair are integral conjugates in the
unramified quadratic extension, with distinct residues. By Vieta the
remaining root \(v_1\in\mathbf Q_\pi\) has valuation \(-1\). Choose
\(\lambda\) of valuation 1 so the transformed first root
\(s_1\equiv2\bmod\pi^3\). This is possible as
\(v_1+b_1/(3\pi)=-2b_1/(3\pi)-v_2-v_3\) has valuation \(-1\).
Then
\[
 s_{2,3}=-s_1/2\pm\pi\sqrt{\Lambda},\qquad
 p\equiv-3-\Lambda\pi^2,\qquad q\equiv-2+2\Lambda\pi^2\pmod{\pi^3}
\]
for a nonsquare \(\pi\)-adic unit \(\Lambda\). Indeed
\((s_2-s_3)/(2\pi)\) reduces to a nonzero trace-zero element in the
quadratic field. The parameters \(s\equiv-1\bmod\pi\) correspond exactly
to \(v\in\mathbf Z_\pi\).

Set \(w=-\Delta\), and define
\[
 k=F(5),\qquad r=\frac{(p-25)^2-40q}{8k},\qquad
 u=\frac{a_0^6}{w^3 m^4 k^3},\qquad
 s=-\frac{u^2+qu+r^6}{(p+3r^2)u}
\]
with variable \(a_0\in\mathbf Q^\times\). Modulo \(\pi^3\),
\[
     k\equiv108-3\Lambda\pi^2,\qquad r\equiv1,\qquad
     p+3r^2\equiv-\Lambda\pi^2 .
\]
Thus \(kr(p+3r^2)\ne0\). The map to \(s\) has degree 12, takes both
0 and infinity to infinity, and the composition with \(\Phi\) has a
polynomial tuple of degree 36 after clearing constants. Its denominator
has degree exactly 36 since \(\Phi(\infty)\) is affine.

For every root \(\beta\) of \(F\), put
\[
     d_\beta=\beta^2+5\beta+(p-25)/2,\qquad
     d_\beta^2=k(2r-\beta).
\]
The last equality is **auxiliary** in Lean. Exclude temporarily a finite
set of primes \(E\) containing \(S\), \(\pi\), the primes of \(6nm\Delta\),
the nonunits among the nonzero rational constants in these coordinate
changes, and any primes at which the chart or its changes lose degree or
have a common zero. Include those dividing \(F(r)F(-r)F(2r)\) as well.
These three rational numbers are nonzero by irreducibility. All
exclusions are effective by clearing constants and taking resultants.

Suppose \(\ell\notin E\) divides the denominator of a point in this
family. Then \(a_0\) is a unit there, since reduction to 0 or infinity
would give the integral point \(\Phi(\infty)\). The element
\(\beta=s\bmod\ell\) satisfies \(F(\beta)=0\), so
\[
           u^2+(3\beta r^2-\beta^3)u+r^6=0 .
\]
We have \(\beta^2-r^2\ne0\) and \(d_\beta\ne0\) in \(\mathbf F_\ell\).
Set \(h=(u+\beta r^2)/(\beta^2-r^2)\). Direct multiplication gives
\[
        h^2-\beta h+r^2=0,\qquad h^3=u,\qquad
        k(h-r)^2=-h d_\beta^2 .
\]
Consequently the following elements of the residue field work:
\[
         R=\frac{a_0^2}{wkmh},\qquad
         J=\frac{w^2m^2 k^2 h(h-r)}{a_0^3 d_\beta},\qquad
         R^3=m,\quad J^2=-w=\Delta .
\]
These are **recover** and **split** in Lean, with \(n\) in the latter
lemma denoting the auxiliary integer \(m\).

## 4. Removing the finite exceptions

For each prime of \(E\) other than \(\pi\), take \(a_0\) sufficiently
divisible by that prime. The point then approaches \(\Phi(\infty)\),
which is integral there.

At \(\pi\) let \(\rho^3=m\) and \(\tau^2=w/3\) in
\(\mathbf Z_\pi^\times\). Both exist by the chosen character conditions
and Hensel's lemma. Let \(L=\Lambda/36\) and choose \(A_0\) with
\(A_0^2\equiv-3L\bmod\pi\). This is possible because both \(-3\) and
\(L\) are nonsquares in the residue field. Require
\[
           a_0\equiv18\tau\rho^2(1+A_0\pi)\pmod{\pi^3}.
\]
Since \(18^6=27\cdot108^3\), we get
\[
 \begin{aligned}
 u&\equiv1+6A_0\pi+(15A_0^2+3L)\pi^2,\\
 u^2+qu+r^6&\equiv(36A_0^2+72L)\pi^2,\qquad
 -(p+3r^2)u\equiv36L\pi^2\pmod{\pi^3}.
 \end{aligned}
\]
The local polynomial checks are **local_parameters** and **local_ratio**
in Lean. Dividing by \(\pi^2\) gives \(s\equiv-1\bmod\pi\), so \(v\)
is integral at \(\pi\). This removes the last unwanted prime.

Take an integer CRT class of \(a_0\) satisfying all these requirements.
For clarity about the exact denominator, clear the composed tuple to
integer polynomials \(N_0,N_1,N_2,H\). Enlarge \(E\) initially to include
the primes of the three nonzero resultants of \(H\) and \(N_i\), and of
\(H(0)\ne0\). The resultants are nonzero because the original chart
has no numerator vanishing at a pole and the change of parameter is a
morphism of projective lines. At one integer \(a_*\) in the class let
\(G_0=\prod_{\ell\in E}\ell^{v_\ell(H(a_*))}\). No rational parameter
is a pole. Refine the class to \(a_0=a_*+Bj\), \(j\in\mathbf Z\), with
\(B\) supported on \(E\) and divisible by all
\(\ell^{1+v_\ell(H(a_*))}\) for \(\ell\in E\).
The valuations at \(E\) are now fixed. By local integrality \(G_0\)
divides every coordinate at \(a_*\), hence it divides every polynomial
coefficient after this substitution. Dividing by \(G_0\) gives the
claimed integer polynomials, with the denominator separately coprime to
each numerator on every specialization. Its absolute value tends to
infinity. To avoid additional primes outside \(E\), take \(a_*+Bj\)
zero modulo each, using \(H(0)\) a unit there. This gives pairwise
coprime subsequences.

The tangent images are irreducible plane cubics. Indeed the parametrization
is nonconstant and has degree 3 with no base point, and its general
inverse is projection from the center \(A\). Varying the arbitrarily
large prime \(P\) gives infinitely many different tangent planes, since
the coordinatewise squaring map for their normals has finite fibers.
Each image is therefore a different curve, proving density on the
smooth irreducible surface.

All choices after the two prime-values applications reduce to finite
calculations with rational numbers, local congruences, and CRT. The
two prime-value searches terminate by the cited theorem. No practically
useful height bound for the first output is asserted. Even with
\(m=n,\Delta=-3\), the denominator still has positive degree. A way to
remove its remaining split primes **without introducing new primes**
is missing. The argument gives no representation with \(d=1\).
