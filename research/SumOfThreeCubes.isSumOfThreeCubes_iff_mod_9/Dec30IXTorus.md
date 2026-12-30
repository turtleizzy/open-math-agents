# A local obstruction to uniform two-cube formulas on a Pell orbit

In the [rank-preserving Pell construction](Dec29ICNPell.md),
suppose there is a prime \(p>3\) with \(v_p(n)\in\{1,2\}\) and
\(p\nmid c\), where \(c\) is the chosen seed. Even after passing
to any fixed arithmetic progression of the Pell index, the
equation \(x^3+y^3=n-u^3\) admits no pair of rational functions
of the underlying Pell parameter defined over the splitting
field \(\mathbf Q(\sqrt\Delta)\). The conclusion applies even to
a formula required to work only at infinitely many terms of the
chosen progression. It leaves individual terms open.

This is a local theorem on paper. The Pell identities are
[checked in Lean](Dec30IXTorus.lean). The positive-characteristic
two-cube theorem used in the ramified case has a separate
[proof and Lean verification](Dec30IXArtin.md).

## Statement for a general rational parameter

Let \(p\ne3\) be prime, \(K\) a finite unramified extension of
\(\mathbf Q_p\), and \(v(p)=1\). Take \(n\in K\) of valuation
\(e=1\) or \(2\). Let \(f\in K(T)\) be nonconstant with good
reduction as a map of projective lines. Assume all zeros of
\(\bar f\) over \(k=\overline{\mathbf F}_p\) are simple, finite
and nonzero. Then for **every** integer \(r\ge1\),
\[
         x^3+y^3=n-f(T^r)^3,\qquad x,y\in K(T)
         \tag{1}
\]
is impossible.

Here good reduction means that numerator and denominator,
homogenized to the given degree, have integral coefficients and
no common zero after reduction. Enlarging \(K\) by any finite
unramified extension preserves the hypotheses.

## Application to the Pell orbit

Use \(K_0=4c^6-n^2\), \(d^2=\Delta=3K_0\), and
\[
 \begin{aligned}
    T_0-dS&=(6c^6-2c^3 d)t,&
    T_0+dS&=(6c^6+2c^3 d)t^{-1},\\
    K_0 q&=T_0-6c^6,& 2c^2u&=S-nq .
 \end{aligned}
\]
Then \(D u=A t+B+C/t\) with
\[
 \begin{aligned}
    D&=2c^2 d K_0,& B&=6nc^6d,\\
    A&=-(3c^6-c^3d)(K_0+nd),&
    C&=(3c^6+c^3d)(K_0-nd).
 \end{aligned}
\]
In particular
\[
 \begin{aligned}
    AC&=4 c^6 d^2(n^2-c^6)^2,\\
    B^2-4AC&=4c^6d^2 K_0(4n^2-c^6).
 \end{aligned}
\]
At the prime in the introduction \(d\) lies in an unramified
extension, \(D,A,C\) are units and \(B\equiv0\bmod p\). The
function \(f(T)=(A\eta T+B+C/(\eta T))/D\) thus has the required
good reduction and two simple zeros away from \(0,\infty\) for
every unit \(\eta\). A progression \(t=\lambda^{b+rj}\) with
a Pell unit \(\lambda>1\) corresponds to \(\eta=\lambda^b\),
\(T=\lambda^j\). Any rational formulas in \(T\) valid for
infinitely many terms give (1) identically, since the values of
\(T\) are distinct. The integer \(r\) can be divisible by \(p\).

## Finding a disc with nonconstant residue

Extend \(v\) to \(\overline{\mathbf Q}_p\). On a disc
\(T=t+\rho U\) take the Gauss valuation, the minimum of the
coefficient valuations in \(U\) on polynomials, extended to
fractions. For a nonzero rational function \(P\) its initial
form is its reduction after dividing by a scalar of the same
valuation, defined up to a nonzero factor in \(k\).
We may translate the center within the disc or multiply \(\rho\)
by a unit. In the residue field \(k(U)\) this makes an invertible
affine change of \(U\).

Write \(H=f(T^r)\). The function \(n-H^3\) has simple zeros
over \(\overline{\mathbf Q}_p\). Indeed, for each cube root
\(\theta\) of \(n\), the equation \(f(Z)=\theta\) lifts the
distinct simple zeros of \(\bar f\) by Hensel's lemma and has
no other roots. Each lifted unit has \(r\) distinct \(r\)-th
roots in characteristic zero. Thus (1) forces \(y\ne0\) and
\(W=x/y\) nonconstant.

There is a disc on which \(v(W)=0\) with nonconstant reduction.
To see this, choose an integral scalar \(b\) for which the value
of \(W-b\) at infinity is a pole or a unit. Take a finite zero
\(\tau\) of \(W-b\), and center at \(\tau\). As \(h=v(\rho)\)
decreases from large positive to large negative values,
\(v(W-b)\) is a continuous piecewise affine function of \(h\)
with rational breakpoints, initially positive and eventually
nonpositive. At its first zero the reduction of \(W-b\) cannot
be constant. Otherwise the leading polynomials of numerator
and denominator would be proportional, so their least active
exponents would coincide. The slope for slightly larger \(h\)
would be zero, contradicting first contact. Adding back \(b\)
gives the assertion.

Fix that disc. Both \(x\) and \(y\) have valuation
\(\frac13 v(n-H^3)\), since \(1+\bar W^3\ne0\). After dividing
by a common scalar of this valuation and reducing we get a sum
of two cubes in \(k(U)\) equal to the initial form of \(n-H^3\)
up to scalar, with nonconstant ratio.

We will repeatedly exclude a nonzero constant times a cube
times an integral power of a Möbius coordinate. Indeed, replace
the coordinate by a cube of a new variable, and divide by the
cube on the right. This gives a nonconstant map to the Fermat
cubic \(a^3+b^3=1\). Here is an elementary contradiction. In
a primitive polynomial triple \(A^3+B^3=C^3\) with nonconstant
ratio the three nonzero entries are pairwise coprime. Move a
largest-degree entry to the right by sign changes. Then
\(C^2\mid AB'-A'B\) by differentiation, but the Wronskian
has smaller degree than \(C^2\). Thus \(A'=B'=C'=0\) by
coprimality and \(p\ne3\). Contracting the exponents by \(p\)
gives the same problem in smaller maximum degree.

## Shape of the initial form

Necessarily \(v(H)=e/3\), since a strict inequality gives
an initial constant or cube. By good reduction \(T\) reduces
to a nonzero constant \(\xi\), with \(\bar f(\xi^r)=0\).
There are two cases.

* If the initial form of \(H\) is nonconstant, take \(\lambda\)
  to be the root of \(f(Z)=0\) lifting \(\xi^r\).
* Otherwise the initial form of \(n-H^3\) is constant unless
  \(v(H-\theta)>e/3\) for some cube root \(\theta\) of \(n\).
  In this deeper case take \(\lambda\) to be the root of
  \(f(Z)=\theta\) lifting \(\xi^r\).

In both cases
\[
         H-f(\lambda)=(T^r-\lambda)\cdot\text{unit}
\]
where the unit has constant nonzero reduction, by simplicity of
the zero. In the deeper case the initial form of \(n-H^3\) is
proportional to that of \(T^r-\lambda\), by factoring the other
two terms. Thus \(T^r-\lambda\) has nonconstant initial form in
either case, so by factorization there is a root \(t\) in the
disc. Recenter at \(t\), with \(h=v(\rho)>0\).

Put \(r=p^a m\), \(p\nmid m\). Then
\[
       G=v(T^r-t^r)=\min_{0\le i\le a}(a-i+p^i h).
\]
The initial form is proportional to \(U^{p^i}\) for a unique
minimum at \(i\). At a tie between \(i-1,i\) it is proportional
to \((U^p-bU)^{p^{i-1}}\) with \(b\ne0\), and
\[
     h=\frac1{p^{i-1}(p-1)},\qquad
     G=a-i+1+\frac1{p-1}.
\]
Indeed, start with \((T/t)^m-1\), whose valuation is \(h\)
and initial form linear through zero. Each step
\(V\mapsto(1+V)^p-1\) changes a positive valuation \(g\) to
\(\min(pg,1+g)\). All intermediate binomial terms have strictly
larger valuation. The tie is possible only once, with a
nonconstant binomial initial form, and later steps are linear
on initial forms.

### The case \(G=e/3\)

Here \(G<1\) so \(h=e/(3p^a)\) with initial form of \(H\)
proportional to \(U^{p^a}\). Take a lift \(t_1\) of \(\xi\)
in a finite unramified extension. The root \(\lambda\) also
lies in an unramified extension, so \(v(t_1^r-\lambda)\ge1\).
By the same binomial valuation bound, \(v(t_1-t)>h\). Indeed
at a positive distance valuation at most \(h\) the unique
leading term would give valuation at most \(e/3\).
We may therefore center at \(t_1\).

The expansions of the numerators and denominators of \(x,y\)
about \(t_1\) have integral valuations on all nonzero coefficients.
For a term of active exponent \(j\) the valuation is in
\(\mathbf Z+jh\). Active exponents within a polynomial are
congruent modulo three. For either rational function an active
numerator exponent minus an active denominator exponent is
congruent to \(p^a\bmod3\), since \(v(x)=v(y)=e/3\).
After dividing \(x,y,H\) by \(\theta\), and rescaling \(U\) so
that \(H/\theta\) reduces to \(U^{p^a}\), the two reductions
are \(U^{p^a}x_0(U^3)\), \(U^{p^a}y_0(U^3)\). With \(V=U^3\)
the reduced equation is
\[
       x_0(V)^3+y_0(V)^3=V^{-p^a}-1=(V^{-1}-1)^{p^a}.
\]
The ratio is still nonconstant, contradicting the Möbius
coordinate test.

### The case \(G>e/3\)

Here \(v(n-H^3)=2e/3+G\). A monomial initial form is excluded
by the same test, so there must be a tie.

If \(p\equiv1\bmod3\), rescale \(U\) over \(k\) to make \(b=1\).
The initial form becomes a scalar times
\((U^p-U)^{p^{i-1}}\), impossible by the
[Artin–Schreier calculation](Dec30IXArtin.md).

If \(p\equiv2\bmod3\), the value
\[
             v(y)=\frac13\left(\frac{2e}3+a-i+1+\frac1{p-1}\right)
\]
has reduced denominator divisible by nine. This is impossible
in the field needed to compute the Gauss valuation. To see this,
start with a sufficiently large finite unramified extension
and adjoin \(\theta\), of degree three. Both \(\lambda\) and
\(t^{p^a}\) lie there by Hensel lifting, since \(m\) is prime to
\(p\). Adjoin all \(p^a\)-th roots of unity, an extension of
degree dividing \(p^{a-1}(p-1)\), then \(t\), an extension of
degree dividing \(p^a\) by the root-of-unity action on \(t\).
We have \(a\ge1\) in a tie. The field now has ramification
index divisible by at most one factor of three. It contains a
choice of \(\rho\) of valuation \(h\), namely
\(\zeta_{p^i}-1\) for a primitive \(p^i\)-th root of unity.
Indeed the conjugate differences all have the same valuation
and their product up to sign equals \(p\). Thus its value
group contains the Gauss valuations of all rational functions
in (1). The denominator of \(v(y)\) is a contradiction.

This proves the local theorem. It rules out a uniform formula
for these Pell progressions and gives no obstruction to an
integral pair on any single fiber.
