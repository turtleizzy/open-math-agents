# Six gradient directions on four lines

Write \(F(U)=\sum_{i=1}^3 U_i^3\) and \(J(U)=(U_i^2)_i\). Use maximum
norms over the reals. For a choice \(U=(U_p)_p\) of integral local
solutions of \(F(U_p)=n\), set
\[
 M(q)=\min\{|T|:T\in\mathbb Z^3,\quad
                  T\equiv U\bmod q,\quad F(T)\equiv n\bmod q^2\}.
\]
An initial representative modulo \(q^2\) always works. The minimizers
form a compatible family over all positive moduli, and \(M(q)\le M(r)\)
whenever \(q\mid r\).

**Theorem.** For every nonzero integer \(n\not\equiv4,5\bmod 9\) there
are choices with **no rational projective gradient at any prime** and
\[
                  \max_{X\le q<2X} M(q)\asymp_n X^{3/2}
                            \qquad (X\ \text{sufficiently large}).        \tag{1}
\]
One can further arrange, with a fixed \(c>0\), that
\[
       \#\{q\in[X,2X):M(q)\ge c q^{3/2}\}\gg_n X/\log X
                             \qquad\text{for arbitrarily large } X .    \tag{2}
\]

The six possible projective gradients are the six intersections of four
lines in general position. They are defined in three quadratic fields.
The affine local points need not be quadratic. The construction differs
in this respect from the [six quadratic points in general
position](Dec29FXGale.md), where the exponent was \(19/12\).
The new exponent is optimal if even one of the irrational projective
gradients has degree two. A more general [obstruction](Dec29FXPlane.md)
concerns irrational local points whose squares are linearly dependent
over the rationals. No integral representation follows here.

## Rational preparation

First remove cube factors away from 3, so that \(v_p(n)\le2\) for
\(p\ne3\). This preserves admissibility since each removed cube is
\(1\) or \(-1\bmod9\). In the construction for the original level,
multiply each local solution by the removed scale. The directions
and the upper bound are unchanged up to constants. All lower-bound
arguments below still apply with the precursor scaled in the same way.

We use a rational triple \((A,B,C)\), \(A^3+B^3+C^3=n\), with common
denominator \(D>1\) satisfying
\[
 \begin{gathered}
  (D,6n)=1,\qquad p\mid D\ \Longrightarrow\ p>1024,\qquad
                (D,(DA)(DB)(DC))=1,\\
                  A\equiv0\bmod p\qquad (p\mid 2n,\ p\ne3).
                                                                  \tag{3}
 \end{gathered}
\]
In particular \(ABC(B^3+C^3)\ne0\), since \(A\) is nonintegral.

Here is the precise input from the [uniform center
construction](prime_progressions_uniform.md#the-global-content).
Take the center itself with control modulus divisible by the primes
up to 1024 and by the primes dividing \(n\). Its denominator has
absolute value greater than one, is coprime to six times the control
modulus and is coprime to each numerator. These properties are in
[HasLocalCenter](UniformLocalCenterCriterion.lean). To see the last
requirement in (3), keep track of the endpoint used in producing the
center. Away from 3 the relevant Richmond coordinates, up to a fixed
permutation and a common scalar, are
\[
 ((s^3+k)H,\ 3ks^6-s^9-k^3,\ 3ks^3(s^3-k),\ d_0s^2H),\qquad
 H=s^6-ks^3+k^2,
\]
where \((d_0,k)\) is \((3,3n)\) or \((1,n/9)\). At every non-3 prime
of \(2n\), \(s,H,d_0\) are units. The third numerator is zero there
modulo the prime, also at 2 when \(k\) is odd. The two-endpoint
construction uses the Richmond endpoint at all these primes since
its denominator is a unit. After content removal it preserves its
affine residues. Call the same permuted third coordinate \(A\)
throughout. This is the endpoint step in
[the seed construction](UniformSeedCenter.lean) and
[the supported splice](UniformSupportedCenter.lean). The additional
coordinate tracking here is on paper. No theorem producing prime
denominators is used.

## A finite-field choice

For \(p>1024,\ p\equiv1\bmod3\) and \(a\in\mathbb F_p^\times\) there
exist \(z,w\in\mathbb F_p\) with
\[
            w^2=2-4z^2,\qquad
                  1-z^3\in a(\mathbb F_p^\times)^3 .                   \tag{4}
\]
Use the quadratic and a nontrivial cubic character \(\chi,\rho\), all
characters extended by zero at zero. For any nontrivial multiplicative
character \(\psi\) and \(c\ne0\),
\[
                  \left|\sum_z\psi(1-cz^3)\right|\le2\sqrt p.
\]
Indeed the number of preimages of \(t=cz^3\) is
\(1+\rho(t/c)+\bar\rho(t/c)\). The constant part sums to zero and
the two other sums are unit multiples of Jacobi sums. For completeness,
if \(\eta,\psi\) are nontrivial, set \(S=\sum_t\eta(t)\psi(1-t)\).
In \(|S|^2\) write the first argument as \(u\) times the second
argument \(v\ne0,1\). At \(u=1\) the inner sum is \(p-2\), and
at \(u\ne0,1\) the ratio \((1-uv)/(1-v)\) covers all values except
\(u,1\). Thus
\[
 |S|^2=p-2-\sum_{u\ne0,1}\eta(u)(\psi(u)+1),
\]
equal to \(p\) or 1.

There are at least \((p-3-4\sqrt p)/3\) values of \(z\) meeting the
cube requirement. This set is stable under multiplication by a
primitive cube root \(\omega\). If the square requirement fails on a
whole orbit, \(s=z^2\) satisfies
\(\chi(1-2\omega^i s)=-\chi(2)\) for all \(i=0,1,2\). The number of
such \(s\) is bounded above by
\[
    \frac18\sum_s\prod_{i=0}^2(1-\chi(2)\chi(1-2\omega^i s))
                          \le\frac{p+2\sqrt p}8.
\]
The three single sums vanish, each pair sum is \(-1\) by the
quadratic character sum with two distinct roots and square leading
coefficient, and the triple uses \(1-8s^3\). The pair identity follows
also by dividing by the square of one linear factor off its zero and
using the resulting fractional linear permutation. There are at most
twice as many bad \(z\), fewer than the cube count. This proves (4).

## The directions and the local points

Put \(m=24|n|D,\ d=m^2+m+1,\ u=\sqrt{-3}\). The positive integer \(d\)
lies strictly between consecutive squares. It is a local square at
every prime of \(6nD\). No prime \(p\equiv2\bmod3\) divides \(d\),
since such a divisor would give a nontrivial cube root of unity. At
all odd primes \(p\equiv2\bmod3\), exactly one of \(d,-3d\) is a
local square. Choose rational \(x,y\ne0\) with \(x^2+dy^2=1\), subject
to the finite local instructions below. Write
\[
 \delta=y\sqrt d,\quad r=x\delta,\quad
 z=(x-\delta)/2,\quad w=1/2-ur/3,\qquad w'=1/2+ur/3 .
\]
The field \(\mathbb Q(r,u)\) has degree four. The six directions, each
displayed with its conjugate understood, are
\[
 \begin{array}{c|c|c}
 &\text{projective gradient after division by } (A^2,B^2,C^2)
          &\text{representative before scaling and squaring}\\ \hline
 E &(1,\omega^2,\omega)&(A,\omega B,\omega^2 C)\\
 D_1&(1,z^2,z^2)&(A,zB,zC)\\
 D_2&(1,w^2,(w')^2)&(A,wB,w'C)
 \end{array}
\]
where \(\omega=(-1+u)/2\) and division in the middle column is
componentwise. In the last two rows one may independently change signs
and multiply by a common nonzero scalar. The square identities are
\[
          z^2=1/4-r/2,\qquad w^2=1/4-r^2/3-ur/3 .
\]
All six are nonrational projectively.

At every prime \(p\equiv1\bmod3,\ p\nmid D\), take row \(E\) in
either embedding. This already has the right level and is integral.
The other cases are as follows.

* At 3 prescribe \(z\) sufficiently close to 1. In the split conic
  \(x^2+\delta^2=1\) the exact value 1 is possible since
  \(x=1+\sqrt{-1/2},\ \delta=x-2\) works over \(\mathbb Q_3\). Then
  \(A^3+z^3(B^3+C^3)\) is so close to \(n\) that their ratio is a
  unit cube. Scale row \(D_1\) by the corresponding unit.
* At the primes \(p\equiv2\bmod3\) of \(2n\), prescribe \(x\) close
  to 1 and \(y\) close to zero. Then \(z\) is a unit for \(p\ne2\)
  and \(v_2(z)=-1\) at 2. The integral vector
  \((A/z,B,C)\) has cube sum \(n+(z^{-3}-1)A^3\). Its valuation is
  \(v_p(n)\) by (3) and the initial cube removal. Every unit at such
  a prime is a cube, so a unit scaling works.
* At a prime \(p\equiv1\bmod3\) of \(D\), take (4) with \(a=n\bmod p\).
  The residue \(z\) is obtained from the split circle by
  \(x-\delta=2z,\ x+\delta=w\), with \(w\) here the finite-field
  variable of (4). Lift this smooth point and prescribe the residue
  on the rational conic. The integral vector \((DA,zDB,zDC)\)
  has cube sum congruent to \((1-z^3)(DA)^3\bmod p\). This is a
  unit in the cube class of \(n\), so again a unit scaling works.
* At every other \(p\equiv2\bmod3\), \(p\) is odd and \(p\nmid n\).
  Use \(D_1\) or \(D_2\) according as \(d\) or \(-3d\) is a square
  locally. Normalize the three entries projectively to an integral
  vector having a unit coordinate. Changing the sign of that coordinate
  changes the cube sum by a unit. Choose the sign with unit cube sum,
  then scale by a unit to reach \(n\).

The finite conditions are open on a conic with rational point
\((1,0)\). Projection parametrizes it by a rational line, so ordinary
weak approximation supplies one pair \(x,y\) meeting them all and
avoiding the finitely many forbidden zeros. This completes the
construction of \(U\).


## The quartic bound

For a vector \(v\), put
\[
        X=v_1/A^2,\qquad
        Y=(v_2/B^2+v_3/C^2)/2,\qquad Z=(v_2/B^2-v_3/C^2)/2 .
\]
The line
\[
        L(r,u)=Y-(1/4-r/2)X+(r-3/2)Z/u=0
\]
contains \(D_1,E\) and the conjugate of \(D_2\) as displayed. The
other three lines are obtained by changing signs independently on
\(r,u\). Each point is on two of these four lines. They are distinct
and no three concur, since their six intersections just listed are
distinct. Take a nonzero integer multiple \(G\) of their product with
integral coefficients. There is no nonzero rational zero of \(G\).
Indeed \(1,r,1/u,r/u\) are linearly independent over the rationals,
so any one line equation on a rational vector gives \(X=Y=Z=0\).
At each of the six projective points \(G\) and all its first partial
derivatives vanish.

Choose primitive integral-local representatives \(P_p\) of the
gradients. For any positive integer \(q\), consider the lattice
\[
      \Lambda(q)=\{v\in\mathbb Z^3:
          v\bmod p^h\in(\mathbb Z/p^h)P_p\text{ for all }p^h\Vert q\}.
\]
Taylor expansion at the corresponding multiples of \(P_p\) gives
\(q^2\mid G(v)\) for every \(v\in\Lambda(q)\), also at bad primes.
Consequently its minimum \(\rho(q)\) satisfies
\[
                              \rho(q)\gg\sqrt q .
\]

For clarity, the [transference argument](Dec29Seven.md#three-lattice-bounds)
is short. The lattice \(L\) cut out by \(P\cdot W\equiv0\bmod q\)
has index \(q\) by primitivity and CRT. If \(W_1,W_2\) are independent
vectors at the first two successive minima of \(L\), then
\(W_1\times W_2\in\Lambda(q)\). This follows at each prime power
by using any unit coordinate of \(P_p\) to solve the linear equation.
Thus the product of the first two minima is \(\gg\rho(q)\). By
Minkowski's second theorem there are three independent vectors of \(L\)
of size \(O(q/\rho(q))\). Subtract integer multiples of \(q\) times
these vectors from an initial representative of \(U\bmod q^2\),
rounding in the basis they span over the reals. The cubic congruence
survives since \(J(U_p)\) is an integral multiple of \(P_p\) and
the quadratic error is divisible by \(q^2\). Hence
\(M(q)\ll q^2/\rho(q)\ll q^{3/2}\).

## Dyadic lower bound for every choice

Use only moduli \(q\) supported on primes where row \(E\) is prescribed.
Let \(K=\mathbb Q(\omega)\), with the embedding at each such prime
fixed by the chosen row. In its ring of integers \(\mathbb Z[\omega]\)
there is an element \(\kappa_q\) of norm \(q\) such that
\(\bar\kappa_q\equiv0\bmod p^h\) in the chosen embedding at every
\(p^h\Vert q\). Indeed the Eisenstein integers are norm Euclidean by
rounding the coefficients in the basis \(1,\omega\), and at each
split prime one chooses the appropriate conjugate of a prime factor.
Write
\[
   P=(A^2,\omega^2 B^2,\omega C^2),\qquad H=D^2(0,-B^2,C^2).
\]
If an initial cube factor was restored, use the correspondingly scaled
\(A,B,C\). The two integral traces
\[
         D^2\operatorname{Tr}_{K/\mathbb Q}(\omega^j\kappa_q P),
                              \qquad j=0,1
\]
have size \(O(\sqrt q)\), are parallel to \(P\bmod q\) locally and
span the fixed rational plane containing \(H\). For the span, the
trace pairing is nondegenerate and the first and second entries of
\(P\) are linearly independent over the rationals. The plane is the
span of the two rational coefficient vectors of \(P\) in the basis
\(1,\omega\).

Whenever \(T,T'\) satisfy the two congruences defining \(M(q)\),
each trace vector \(v\) gives
\[
                           v\cdot(T-T')\equiv0\bmod q^2 .                \tag{5}
\]
Indeed at a prime in this support \(v\) is an integral multiple of
the actual gradient modulo \(p^h\), and Taylor expansion gives
\(3J(U_p)\cdot(T-T')\equiv0\bmod p^{2h}\), with 3 a unit.
In particular if \(q\gg X\) and both triples have size at most
\(c X^{3/2}\) for a small enough fixed \(c\), equality holds in (5).
It follows that \(H\cdot T=H\cdot T'\).

Use the primes \(7,13,19,31\), all available by (3). For each
\(\ell=13,19,31\) consider the moduli
\[
              7^i\ell^{j_i},\qquad
      0\le i\le\lfloor\log_7 X\rfloor,\qquad
             j_i=\lfloor\log_\ell(X/7^i)\rfloor.
\]
They run between pure powers of \(\ell\) and 7, are in
\((X/\ell,X]\), and consecutive terms have gcd greater than
\(X/(7\ell)\). If all the minima on these paths are small as above,
apply (5) at each gcd. All their minimizing triples give a common
integer \(b=H\cdot T\). The algebraic integer
\[
                    D\big(b-H\cdot(A,\omega B,\omega^2 C)\big)
\]
has nonzero norm since
\(B^3+C^3\ne0\). Its norm has size \(O(X^3)\) and is divisible by
the product of the four pure powers, of size \(\gg X^4\). This fails
for all large \(X\). Some modulus on these paths therefore has
minimum \(\gg X^{3/2}\). Its least multiple at least \(X\) is in
\([X,2X)\). Monotonicity proves the lower bound of (1).

## Many large values for one choice

Choose a split prime \(\ell\equiv1\bmod3\) not dividing \(D\) or
the nonzero numerator of \(B^3+C^3\). Such primes are infinite, for
example by taking prime factors of \(t^2+t+1\) with \(t\) divisible
by 3 and every prime to be excluded. Fix all choices away from
\(\ell\). For \(s\in[X/(2\ell),X/\ell)\) supported on row-\(E\)
primes other than \(\ell\), consider the two possible values of
\(M(\ell s)\) for conjugate choices at \(\ell\). If both are at most
\(cX^{3/2}\) with \(c\) sufficiently small, (5) at \(s\) forces
the same \(H\cdot T\) for both. Yet modulo \(\ell\) their difference
is, up to sign,
\[
                   D^2(\omega-\omega^2)(B^3+C^3)\ne0 .
\]
Thus at least one of the choices has a large minimum, also at
\(2\ell s\in[X,2X)\).

There are \(\gg X/\log X\) distinct \(s\) as required. Take norms
of \(a+b\omega\) in that interval with \((a,b)=1\) and
\((a,b)\equiv(1,0)\bmod 3D\ell\). An inert prime dividing the norm
would divide both coordinates. There are \(\gg X\) such pairs.
Indeed first exclude common prime divisors up to a fixed large \(R\)
by CRT in the planar annulus, keeping a lower density bounded below
independently of \(R\) by the convergence of \(\sum_p p^{-2}\).
The remaining bad pairs number \(O(X/R)\) by counting nonzero multiples
in an enclosing box, with the implicit constant allowed to depend on
the fixed data. One may discard zero coordinates. There are only
\(O(X\log X)\) ordered pairs of nonzero Eisenstein integers of the
same norm at most \(X\). Dividing both by their gcd \(g\), the two
coprime parts must be conjugate up to a unit, by unique factorization.
For each \(g\) there are \(O(X/N(g))\) possibilities, and summing
this over \(N(g)\le X\) gives the claim by dyadic decomposition.
Cauchy–Schwarz now gives the required distinct norms.

For each large dyadic \(X\), one of the two orientations at \(\ell\)
works on at least half these \(s\). A fixed orientation does so
infinitely often, proving (2).

## Verification scope

[QuadGeometry](Dec29FXQuadGeometry.lean) uses the coordinates
\((a,b,c)=(4Y-X,2X,2Z)\) and \(D'=r^2\). Its quartic is
\[
 (3a^2+3D'b^2+(4D'+9)c^2)^2-D'(6ab-12c^2)^2 .
\]
It checks the factorization into two quadratic factors over
\(\mathbb Q(r)\), nonvanishing on nonzero rational triples for
positive nonsquare \(D'\), and divisibility by \(q^2\) from the
defining congruences of each pair of intersections with explicit
fixed multipliers. [QuadRows](Dec29FXQuadRows.lean) checks the
entry identities, the circle substitutions, the level formulas
and the sign choice. [QuadTrace](Dec29FXQuadTrace.lean) checks the
two integral trace congruences, their projection combination, exact
scalar and projection equality under explicit size hypotheses, and
the conjugate difference. These files compiled individually with
the listed imports and printed axiom dependencies among the three
standard permitted axioms.

The endpoint tracking, finite-field counts, local choices and
approximations, transference, the use of Eisenstein integers, and
the global estimates (1) and (2) remain paper arguments.
