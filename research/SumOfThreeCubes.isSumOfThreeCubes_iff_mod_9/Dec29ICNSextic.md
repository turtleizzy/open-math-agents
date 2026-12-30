# Two independent integral points from a binary sextic at every level

Fix \(n\ne0\), \(n\not\equiv4,5\bmod9\). Use the smooth projective
models of
\[
 D_m:\ u^3+mv^3=n,\qquad E_m:\ x^3+y^3=m,\qquad
 W_j:\ y(y+j)=x^3.
\]
Ranks refer to the rational points of the Jacobians.

**Theorem on paper.** For all large \(H\), at least
\(\gg_n H^{1/3}\) distinct positive **squarefree** \(m\le H\), of
order \(H\) and coprime to \(3n\), satisfy all of the following.

* The integer \(m\) has two representations
  \[
                  m=nz^3-u^3=ny^3-v^3                          \tag{1}
  \]
  with \((y,z)=(u,z)=(v,y)=1\) and
  \(|z|,|y|\asymp_n H^{1/3}\). The integral points
  \((nuz,nu^3),(nvy,nv^3)\) on \(W_{nm}\) are independent.
* The rational rank of \(D_m\) is at least two. The two points
  \((u/z,1/z),(v/y,1/y)\) have coprime exact denominators.
  At every prime, at least one of them is integral and has
  second coordinate a unit.
* The rational rank of \(E_m\) is positive and odd.
  This equation too has integral points at all primes.
* Every prime \(p\mid m\) admits a cube root of \(n\) in
  \(\mathbf Z_p^\times\). All these primes are \(1\bmod3\)
  except for one fixed prime \(2\bmod3\) when
  \(n\equiv0,2,-2\bmod9\).

The prime restrictions can be strengthened as follows. One can
avoid any fixed finite set \(S\) and insist on any finite set of
prime divisors \(P\) disjoint from \(S\), provided each \(p\in P\)
exceeds seven, is prime to \(n\), and admits a cube root of
\(n\bmod p\). The implied constants then also depend on \(S,P\).
All prime divisors outside \(P\) are \(1\bmod3\), apart from
one fixed prime \(2\bmod3\) if needed to keep the parity of the
number of prime factors \(2\bmod3\) as above.

Write \(n_0\) for the positive cube-free representative of
\(|n|\) modulo rational cubes. If the sign of \(E_{n_0m}\)
is negative, \(D_m\) has odd rank at least three. In particular
for **every cube** \(n=d^3\ne0\) this gives \(\gg_n H^{1/3}\)
squarefree \(m\le H\) of odd rank at least three with two
independent integral representations
\[
                     m=(dz)^3+(-u)^3=(dy)^3+(-v)^3.
\]
For \(3\parallel n\) with an odd number of distinct primes
\(2\bmod3\) in \(n_0\), the rank of \(D_m\) is also at least three.

The geometric part of the proof and the lower bound for
coefficients with two independent integral points do not require
a rank parity theorem. The parity claims use the external
[rank theorem over the rationals](https://math.mit.edu/~drew/openai-bsd/)
and the functional equation as in
[the preceding rank calculation](Dec29ICNRankThree.md).
Our other main inputs on paper are the binary form squarefree
sieve and a theorem counting multiple representations.

Compared with [the circulant construction](Dec29ICNHesse.md), we
use a different degree and number of variables, exploiting a square
in the Eisenstein integers. This gives the squarefreeness, the
integral images, a common numerator one for the second coordinates
of the two marks, and an improved counting exponent. The earlier
construction imposes an additional lower bound on the large primes
of \(m\).

These integral points are on \(W_{nm}\). The map from a pair of
affine points \((u_0,v_0)\in D_m\), \((x_0,y_0)\in E_m\) to the
original three cubes is
\[
                     (u_0,v_0x_0,v_0y_0).
\]
An integral return by this map needs \(u_0\) integral. Because
\(m\) is squarefree, \(v_0\) must then be integral too. The
second and third entries still require divisibility of \(v_0\)
by the denominator of the rational point on \(E_m\). We do not
establish these conditions.

## The sextic

We may negate \(n\) to arrange \(n\equiv0,-1,2,3\bmod9\).
To undo the change, negate \(z,y\) in (1), and negate both
affine coordinates on \(D_m\). On \(W_{nm}\) the transformation
is \((x,y)\mapsto(x,-y)\) with the corresponding sign change of
the coefficient.

Take a prime \(h>17\) to be specified later, and put
\(N=nh^3\), so \(N\notin\{0,1,-1\}\).
For integers \(a,b\) define
\[
\begin{aligned}
 D&=a^2-ab+b^2,&s&=a^2-b^2,&t&=2ab-b^2,\\
 L&=s+t,&T&=s-2t,\\
 X&=ND+L+T,& Y&=ND-T,& Z&=ND-L,\\
 &&A&=NT-D,&B&=NL-D .
\end{aligned}
\]
For \(\omega\) a primitive cube root of unity,
\(s+t\omega=(a+b\omega)^2\). Hence
\(L^2+LT+T^2=3D^2\). We have
\[
\begin{aligned}
 X^3+Y^3+Z^3-3XYZ&=N(3D)^3,\\
 XZ-Y^2&=3DA,& XY-Z^2&=3DB,\\
 Y-Z&=3t,& B-A&=N(Y-Z).
\end{aligned}
\]
The following degree-six binary form will give the coefficient:
\[
 F=NZ^3-A^3=NY^3-B^3,\qquad
                 3D F=(AY)^2+AYBZ+(BZ)^2.                       \tag{2}
\]
All are identities by expansion.
[Lean computation](Dec29ICNSextic.lean)

At \(b=0\), \(Y=Z=A=B=(N-1)a^2\) and \(F=(N-1)^4a^6\).
At \(b=2a\), \(Y=Z=3(N+1)a^2\) and \(F=(N+1)^4(3a^2)^3\).
In particular \(Y,Z\) have no common projective root over
characteristic zero, since \(Y-Z=3b(2a-b)\).
The same holds in characteristic \(p\nmid3(N^2-1)\).
By the minors \(Z,A\) also have no common projective root there.

Over the complex numbers \(F\) factors into the three quadratics
\(\theta Z-A\) as \(\theta^3=N\). Each has leading coefficient
\((\theta-1)(N-1)\) in \(a\) and discriminant
\(-3(\theta-1)^4(\theta+1)^4\). Distinct factors share no
projective root by the assertion on \(Z,A\).
Thus \(F\) is separable. It is positive definite, since the real
factor has no real zero, the nonreal factors are conjugate and
share no root, and \(F(1,0)>0\).

## Fixed prime instructions

Set \(\epsilon=1\) for \(n\equiv0,2\bmod9\) in our choice of
sign, and \(\epsilon=0\) for \(n\equiv-1,3\bmod9\).
Let \(l\) be the product of the primes in \(P\), times a
further prime \(\ell>17\) congruent to \(2\bmod3\) outside
\(S,P\) and prime to \(n\) if needed to ensure that the number
of primes \(2\bmod3\) in \(l\) has parity \(\epsilon\).
The empty product is one.

Choose the prime \(h\) outside \(S\) and prime to \(nl\), with
\[
 h\equiv1\bmod3,\qquad p\parallel N-1\quad(p\mid l),
 \qquad N-1\equiv\pm1,\pm2\bmod7 .
\]
For primes of \(l\), take \(h\) modulo \(p\) inverse to a cube
root of \(n\) and avoid a single lift modulo \(p^2\) using the
nonzero derivative. At seven one can take \(h\equiv1\) or
\(-1\bmod7\) by inspection. The choices are simultaneous by CRT
and Dirichlet's theorem.

In preparation for squarefree values impose the following fixed
congruences.

* At each \(p\mid l\), take \(a=1,\ b=0\bmod p^2\). Then
  \(Y,Z,A,B\) have valuation one. More precisely, write
  \(N=1+pj,\ b=pc\), and let
  \[
       z_0=jD-3ac+3pc^2,\qquad r_0=jT-3ac.
  \]
  Then \(Z=pz_0,\ A=pr_0,\ z_0-r_0=3pc(aj+c)\), and
  \[
             F/p^4=j z_0^3+3c(aj+c)(z_0^2+z_0 r_0+r_0^2).       \tag{3}
  \]
  This is an integer polynomial in \(a,c\) and reduces to
  \(j^4 a^6\ne0\bmod p\) in the prescribed classes.
* At \(h\), choose \(a=1,\ b=b_0\bmod h\) with \(D=0\bmod h\).
  This is possible because \(h\equiv1\bmod3\), and the two
  roots in \(b\) are simple. Then \(L,T\) are both units by
  \(L^2+LT+T^2=3D^2\). Indeed vanishing of either would force
  both to vanish, hence \(t=0\) and \(b=0\) or \(2a\), contrary
  to \(D=0\bmod h\). In particular \(Y,Z\) are units. Write
  \(D=hd\). Then \(A,B\) are divisible by \(h\), and
  \[
                 F/h^3=n Z^3-(nh^2 T-d)^3
                           \equiv nZ^3+d^3\bmod h .              \tag{4}
  \]
  Lift \(b\) modulo \(h^2\) with \(a=1\bmod h^2\) to choose
  \(d\bmod h\) making this nonzero.
* At three and seven take \((a,b)=(1,0)\) modulo nine and seven,
  respectively. At three \(N\equiv n\bmod9\), so
  \(F\equiv1\bmod9\) when \(\epsilon=1\), and
  \(F\equiv-2\bmod9\) when \(\epsilon=0\). At seven \(F\)
  is 1 or 2 modulo seven. At both primes \(Y,Z\) are units.
* At two take \(a=1,\ b=N\bmod2\). This gives \(F\) odd,
  with at least one of \(Y,Z\) odd.
* At all remaining primes in \(S\), dividing \(n(N^2-1)\),
  or at most 17, we have \(p\ge5\). Use \((a,b)=(1,0)\)
  or \((1,2)\) modulo \(p\) with \(N-1\) or \(N+1\) a unit,
  respectively. This ensures \(F,Y,Z\) are units.

[Lean checks of the two normalizations and small primes](Dec29ICNSexticLocal.lean)

## Many distinct squarefree values

Pass to the full-rank lattice \(a=i,\ b=e i+hl j\), with
\(e\equiv0\bmod l\) and \(e\equiv b_0\bmod h\).
On this lattice
\[
                          G(i,j)=F(a,b)/(h^3l^4)
\]
has integer coefficients. Indeed (3) gives divisibility of all
coefficients by \(p^4\) for every \(p\mid l\), while \(D\) has
all coefficients divisible by \(h\), so (4) applies identically.
The lattice contains all pairs satisfying the fixed congruences.
Take one such pair by CRT and retain a fixed progression of
\((i,j)\) through its preimage so all the fixed congruences
persist. The modulus can be taken supported exactly on the
primes already treated. At these primes \(G\) is a unit.
Outside the modulus the transformation is invertible, and
\((a,b)=(1,0)\bmod p\) gives a unit.

The form \(G\) remains positive definite and separable of degree
six. Fix a small smooth open domain of \((i,j)\) whose closure
is in the unit square \([-1,1]^2\) and avoids
\(YZb(2a-b)=0\) and the origin. In the dilate by \(R\),
\[
                  |Y|,|Z|\asymp R^2,\qquad G\asymp R^6 .
\]
By [Greaves's sieve in the form of Lemke Oliver and Thorne,
Lemma 6.2](https://lemkeoliver.github.io/papers/21-RankGrowth.pdf#page=13)
we obtain \(\gg R^2\) pairs in the progression with squarefree
\(G\). The preceding unit checks ensure there is no fixed prime
square. Then \(m=lG\) is squarefree. Choose
\(R=cH^{1/6}\) for sufficiently small fixed \(c>0\)
to have \(m\le H\). Outside the fixed primes the inputs \(a,b\)
are primitive, since a common divisor would give a sixth power
factor of \(G\).

Here are details for counting distinct \(m\), as in the earlier
[sextic count for varying levels](Dec26GCTotal.md#squarefree-levels-and-simultaneous-denominator-control).
Apply [Stewart and Xiao, Lemma 2.6 and (2.42)](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/ontherepresentationofkfreeintegersbybinaryforms.pdf)
to \(G\). The number of represented values up to \(H\) in more
than one rational automorphism orbit is
\(O_\eta(H^{1/(2\sqrt6)+\eta})\). A single orbit has bounded
size since projective automorphisms permute the six distinct
roots with trivial kernel, and the rational scalar kernel is
finite.

Every value occurs at most \(H^{o(1)}\) times in our box.
To see this also for reducible forms, fix an irreducible integer
factor \(g(i,j)\) of degree \(d\) and leading coefficient \(c_1\)
in \(i\). All its projective roots are nonreal, so \(d\ge2\).
The possible \(g(i,j)\) divide the chosen value and number
\(H^{o(1)}\). For a root \(\theta\) of \(g(X,1)\), the algebraic
integer \(c_1(i-\theta j)\) has norm \(c_1^{d-1}g(i,j)\).
The number of ideals of each such norm in absolute value is
\(H^{o(1)}\) by ideal factorization and the divisor bound.
The ratios of generators of one such ideal are units bounded
in every embedding, since every conjugate of the generator
has size \(\asymp R\). There are only finitely many such units
in this fixed field. The generator determines \((i,j)\), proving
the bound. Choosing \(\eta\) small, the exceptional values thus
account for \(o(H^{1/3})\) pairs. This proves the required
\(\gg H^{1/3}\) count.

## Denominator and prime information

Put
\[
                 u=A/(hl),\quad v=B/(hl),\quad
                 z=Z/l,\quad y=Y/l .
\]
All are integral by construction. Formula (2) gives (1) since
\(F=h^3l^3m\). The coprimality of \(y,z\) follows from the
fixed prime instructions and primitivity elsewhere, using the
absence of common projective roots of \(Y,Z\). At every prime
outside \(hl\), the minor identities likewise give
\((u,z)=(v,y)=1\) locally. At primes dividing \(hl\), both
\(y,z\) are units.

If \(p\mid m,\ p\nmid l\), then \(p\nmid 3nh\), and
\(Y,Z,A,B\) are units at \(p\). Indeed \(p\mid Z\) would imply
\(p\mid A\) by (2), hence \(p\mid Y\) by the minor, impossible.
The other assertions follow in the same way. Thus
\(A/(hZ),B/(hY)\) are cube roots of \(n\bmod p\).
They differ since equality would give \(AY=BZ\bmod p\),
contradicting \(3(BZ)^2=0\bmod p\) in (2).
It follows that \(p\equiv1\bmod3\). At primes of \(l\), a cube
root is supplied by \(N\equiv1\bmod p\). All roots here lift
to local units. [Lean field checks](Dec29ICNSexticLabel.lean)

## Three collinear points of equal leading height

Write \([U:V:D_0]\) for the coordinates on the projective model
\(U^3+mV^3=nD_0^3\). The first two points
\([u:1:z]\), \([v:1:y]\) are distinct since
\(3b(2a-b)\ne0\). They lie on
\[
             U=wD_0+IV,\qquad w=nh^2,\qquad I=u-wz=v-wy
\]
by the last difference identity. Its third intersection is
\([u_3:1:z_3]\) with
\[
  C=w^3-n=n(N^2-1)\ne0,\qquad
  z_3=-3w^2 I/C-y-z,\qquad u_3=wz_3+I.
\]
This follows from the sum of roots of
\((wD_0+I)^3+m-nD_0^3\), including multiplicities.
[Lean line and integral images](Dec29ICNSexticLine.lean)

For all three points,
\[
                 h_{\rm abs}(U/D_0)=2\log R+O(1),                \tag{5}
\]
where \(h_{\rm abs}\) is the logarithmic absolute height.
Indeed \(V=1\), and \(CU,CD_0\) are integers of size \(O(R^2)\)
with
\[
                 n(CD_0)^3-(CU)^3=m C^3 .
\]
Their maximum in absolute value is \(\gg R^2\) and their gcd
divides \(C\), by squarefreeness of \(m\). Also \(D_0\ne0\),
since otherwise \(m>1\) would be a rational cube.

Over the algebraic closure use the fixed Fermat cubic
\(x^3+y^3=z^3\), with the flex \([1:-1:0]\) as origin, via
\[
                    [U:V:D_0]\longmapsto
                    [U:\sqrt[3]m V:\sqrt[3]n D_0].
\]
On this cubic the function \(x/z\) has pole divisor a hyperplane
linearly equivalent to three times the origin. Its absolute
height therefore equals three times the canonical height plus
a bounded error on this fixed curve. By (5) the three image
points \(P_1,P_2,P_3\) each have canonical height
\[
                          (2/3)\log R+O(1).
\]
They sum to zero by collinearity. The pairing of the first two
is \(-(1/3)\log R+O(1)\) by polarization. Their height matrix
has determinant \((1/3)(\log R)^2+O(\log R)\), strictly positive
for large \(R\). They are independent modulo torsion.

Now use the rational map
\[
          [U:V:D_0]\longmapsto (n U D_0/V^2,nU^3/V^3)
                      \quad\text{to } W_{nm}.                    \tag{6}
\]
It extends to a nonconstant morphism of smooth projective
curves and takes the chosen geometric origin to
\((0,-nm)\), a flex on \(W_{nm}\). With the usual origin at
infinity this flex has order three. The morphism thus differs
from an isogeny by a torsion translation over the algebraic
closure. It preserves the independence just proved. Its first
two images are the asserted **integral** points, and its
induced map of Jacobians is an isogeny defined over the
rationals.

For \(n=d^3\) the isomorphism to \(E_m\) on this chart is
\((dD_0/V,-U/V)\). It too takes the chosen geometric origin
to a flex, giving the independent integral pairs claimed in
the theorem.

## Parities and integral local points

The standard three-isogeny identifies the ranks of \(E_j\)
and \(W_j\). For positive cube-free \(j\), put
\(\rho(j)=\#\{p:p\mid j,\ p\equiv2\bmod3\}\) and let
\(\delta(j)=1\) if \(j\equiv\pm1\bmod9\) or \(3\parallel j\),
zero otherwise. The [root number formula](Dec29ICNRankThree.md#choosing-the-fixed-coordinate)
for \(E_j\) gives
\[
                       (-1)^{\rho(j)-\delta(j)-1}.
\]
Our \(m\) is \(\pm1\bmod9\) if \(\epsilon=1\), and
\(\pm2\bmod9\) otherwise, since \((hl)^3=\pm1\bmod9\).
Thus \(\delta(m)=\epsilon\) and
\(\rho(m)\equiv\epsilon\bmod2\) by the prime information.
The sign is negative, giving positive odd rank.
For \(D_m\), use (6), replacing \(nm\) by \(n_0m\), which is
cube-free since \(m\) avoids primes of \(n\). The two stated
special cases of negative sign now follow immediately.

For \(D_m\) the local assertion follows from the coprime
denominators. For \(E_m\), a prime dividing \(m\) is different
from three and we can lift \((1,-1)\). At three use the local
cubes consisting of all units congruent to \(\pm1\bmod9\),
together with zero. At seven \(m\equiv\pm1,\pm2\bmod7\)
by the imposed condition on \(F\). These are sums of two cubes
with at least one nonzero term, so we can lift. At primes
\(2\bmod3\) not dividing \(m\), the unit \(m\) itself is a
cube. The remaining primes are at least 13, where the Hasse
bound for the smooth projective reduction supplies a point
away from the at most three points at infinity. This point
lifts as well.

## Verification scope

Four Lean files verify the sextic polynomial identities and
discriminant of each geometric quadratic, the field calculations
for primitive inputs, normalization at the fixed primes, the
small residue choices, the Vieta identity and the integral
images. The sieve, asymptotic count, number-field argument,
elliptic-curve height and isogeny arguments, local lifting,
rank parity and existence theorems used in the proof are on paper.
