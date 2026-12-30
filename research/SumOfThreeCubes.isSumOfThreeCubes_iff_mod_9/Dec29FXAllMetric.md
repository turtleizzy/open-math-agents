# An integral test for typical compatible representatives at all moduli

Write \(F(X)=X_1^3+X_2^3+X_3^3\), \(J(X)=(X_1^2,X_2^2,X_3^2)\).
All vector norms in size bounds are maximum norms. Fix a nonzero signed
integer \(n\not\equiv4,5\bmod9\). Give the profinite points \(U\)
with \(F(U)=n\) the independent local law of
[MeshMetric](Dec29FXMeshMetric.md#local-law). At \(p\ge1600,\ p\nmid n\)
this uses the uniform distribution on all solutions modulo \(p\)
with unit coordinates, followed by uniform lifting. Define
\[
 M(q)=\min\{|T|:T\in\mathbb Z^3,\quad T\equiv U\bmod q,\quad
                                  F(T)\equiv n\bmod q^2\}.
\]
The minimum exists by taking any representative modulo \(q^2\).
A minimizing family at all moduli is automatically compatible.

**Theorem.** For every fixed nondecreasing function
\(L:[1,\infty)\to [1,\infty)\), almost surely
\[
 \limsup_{q\to\infty}\frac{M(q)}{q^{5/3} L(q)}
   =
   \begin{cases}
     0,&\displaystyle\sum_{q\ge1}\frac1{q L(q)^3}<\infty,\\
     \infty,&\displaystyle\sum_{q\ge1}\frac1{q L(q)^3}=\infty .
   \end{cases}                                                       \tag{1}
\]
The same holds if the limsup is restricted to squarefree \(q\)
avoiding any fixed finite set of primes, even in any one fixed reduced
residue class. In particular, almost surely
\[
             \limsup_{q\to\infty}
             \frac{\log(1+M(q)/q^{5/3})}{\log\log q}=\frac13 .
\]
For a single outcome the latter follows using a countable set of
logarithmic powers in (1). This behavior differs from
[one chain of moduli](Dec29FXMeshMetric.md) and from
[the special choices with a rational center](Dec29FXCritical.md).
In particular the representatives in the \(7/5\) construction are
exceptional in this product measure. These conclusions do not give
an integral point at level \(n\).

There is also an estimate at a single scale. Write \(\mathcal D\)
for the squarefree moduli with the fixed exclusions in a fixed reduced
residue class. For fixed \(0<\epsilon<1/3\) and \(1\le Y\le X^{1/3-\epsilon}\),
uniformly for large \(X\),
\[
 \Pr\left(\exists q\in\mathcal D\cap[X,2X):M(q)>Yq^{5/3}\right)
                    \asymp_{\epsilon,\mathcal D,n} Y^{-3}.             \tag{1a}
\]
Even the expected number of such \(q\) without any restrictions other
than the size interval is \(O_{\epsilon,n}(Y^{-3})\).

The proof has two features specific to all moduli. In the upper bound
one can average over moduli to eliminate the loss from congruence
conditions at the small primes. In the lower bound most large primes
\(p\equiv2\bmod3\) get many chances, using \(q=pd\) with \(d\) much
smaller than \(p\). A further fixed auxiliary prime converts a short
gradient vector into a lower bound for the representatives.

## The gradient lattice

Let
\[
 \lambda=(U_1^2/U_3^2,U_2^2/U_3^2),\qquad
 \Lambda(q)=\{v\in\mathbb Z^3:(v_1,v_2)\equiv v_3\lambda\bmod q\}.
\]
The third coordinate of \(U\) is a unit at every prime. Write
\(\rho(q)\) for the least size of a nonzero vector in this lattice.
We use
\[
                         M(q)\ll q^2/\rho(q).                          \tag{2}
\]
Indeed the dual of \(\Lambda(q)\) is \(q^{-1}\Gamma(q)\), where
\(\Gamma(q)\) is the lattice perpendicular to \(J(U)\) modulo \(q\).
The covering radius of this dual is \(O(1/\rho(q))\) by the elementary
three-dimensional argument in
[MeshMetric](Dec29FXMeshMetric.md#short-vectors). Reduce a representative
modulo \(q^2\) by \(q\Gamma(q)\), which preserves both conditions on \(T\).

For a good prime, meaning \(p\ge1600,\ p\nmid n\), denote the density
of \(\lambda\bmod p\) relative to uniform probability by \(f_p\).
It has mean one and satisfies \(0\le f_p\le24\).
Given this first digit the further digits are uniform. These statements
follow from the unit count and simple-root lifting in
[Mesh](Dec29FXMesh.md#the-local-choices), or from the unit Jacobian
in the stated local law. At the finitely many remaining primes the
densities at all powers are bounded by fixed constants, by the same
local law. Consequently for \(v_3\) coprime to \(q\),
\[
      \Pr(v\in\Lambda(q))\ll_n
            \frac1{q^2}\prod_{\substack{p\mid q\\p\ {\rm good}}}
                      f_p(v_1/v_3,v_2/v_3).                           \tag{3}
\]

## Averaging the small-prime factors

Fix \(0<\xi<1/3\), allowing constants to depend on \(\xi\)
in this section. Let \(Q\ge2\) and \(Q^\xi\le R\le Q\).
For \(Q\le q<2Q\) take the
distinct good prime factors of \(q\) in increasing order, retaining the
longest initial segment whose product \(d\) is at most \(R\).
Let \(r(q)\) be the number of omitted distinct good prime factors.
We claim
\[
          \sum_{Q\le q<2Q}24^{r(q)}\ll Q, \qquad
   \sum_{Q\le q<2Q}
     \Pr(\exists v\in\Lambda(q): |v|\le R,\ (v_3,q)=1)
                    \ll_n R^3/Q .                                     \tag{4}
\]

For the first estimate let \(k\ge 4/\xi\) be integral,
\(y=(2Q)^{1/k}\). If \(r(q)\ge k\), then \(y\ge2\), the first omitted
prime is at most \(y\), \(d>R/y\), and
\[
                 S_y(q)=\sum_{\substack{p\le y\\p\mid q}}\log p
                                \ge \tfrac{\xi}2\log Q
\]
for all sufficiently large \(Q\). For any fixed \(\theta>0\), expanding
the product into a nonnegative divisor sum gives
\[
 \begin{aligned}
 \frac1{2Q}\sum_{q\le 2Q}\exp(\theta S_y(q)/\log y)
     &\le\prod_{p\le y}\big(1+(p^{\theta/\log y}-1)/p\big)\\
     &\le\exp\left(\frac{e^\theta-1}{\log y}
                                \sum_{p\le y}\frac{\log p}{p}\right)
       \ll_\theta 1 .
 \end{aligned}
\]
We used convexity and the ordinary Chebyshev bound by partial
summation. Thus the number with \(r(q)\ge k\) is
\(O_\theta(Q e^{-\theta \xi k/4})\). Choosing \(\theta>4\log(24)/\xi\)
proves the first estimate.

For the second, use (3), bound the omitted factors by \(24^{r(q)}\)
and relax coprimality to \((v_3,d)=1\).
The factor remaining after \(24^{r(q)}q^{-2}\) is periodic modulo
\(d\) in all three coordinates and has mean at most one, by CRT
and the mean of \(f_p\) for each unit choice of \(v_3\).
Tiling the box by complete periods, including all cells meeting
its boundary, gives a sum \(O(R^3)\), since \(d\le R\).
Use the first estimate to conclude (4).

## The one-scale upper bound

In \(X\le q<2X\), if \(M(q)>Y q^{5/3}\), then by (2) there is a
nonzero \(v\in\Lambda(q)\) of size at most \(R=C X^{1/3}/Y\)
with an absolute constant \(C\ge1\). Put \(g=(v_3,q)\), so that
\(g\) divides every coordinate of \(v\), and write \(q=gd\).
Then \(1\le g\le R\) and \(w=v/g\) belongs to \(\Lambda(d)\),
with \((w_3,d)=1,\ |w|\le R/g\).

For \(g\le X^{\epsilon/2}\) use (4) with \(Q=X/g\), radius \(R/g\),
and \(\xi=\epsilon/2\). It applies since \(R\ge X^\epsilon\).
The cost for each such \(g\) is \(O_{\epsilon,n}(R^3/(Xg^2))\).
For the remaining \(g\le R\), bound all the local factors in (3)
by \(24^{\omega(d)}\ll_\epsilon X^{\epsilon/4}\), where
\(\omega\) counts distinct primes. This inequality follows by
using \(24\le p^{\epsilon/4}\) outside a fixed finite set.
The resulting cost for each \(g\), on summing over \(O(X/g)\)
values of \(d\) and \(O((R/g)^3)\) possible vectors, is
\(O_{\epsilon,n}(X^{\epsilon/4}R^3/(Xg^2))\).
The sum in both ranges is \(O_{\epsilon,n}(R^3/X)\).
This proves the expected count assertion and the upper bound in (1a).

## The convergence half

Fix \(C>0\). Take dyadic \(Q\) and
\[
 R=\max\{Q^{1/4},\, C(2Q)^{1/3}/L(Q)\},
\]
so \(R\le Q\) eventually. The second estimate of (4) is summable
over these dyadic scales under the convergence assumption, by
monotonicity of \(L\). Almost surely there are therefore only
finitely many \(q\) with a vector of size at most
\(C q^{1/3}/L(q)\) and \((v_3,q)=1\).

To remove the unit restriction, if a nonzero \(v\in\Lambda(q)\)
has this size, put \(g=(v_3,q),\ d=q/g\). All entries are divisible
by \(g\), and \(w=v/g\in\Lambda(d)\) has \((w_3,d)=1\) and
\[
                       |w|\le C d^{1/3}/(g^{2/3}L(d)).
\]
Bounded \(d\) and unbounded \(g\) are impossible.
Thus almost surely \(\rho(q)>C q^{1/3}/L(q)\) eventually.
Taking every positive integer \(C\) and using (2) proves the upper half
of (1).

## A uniform sign count outside a sparse set of primes

Here we give an elementary estimate that allows the short vectors
to have size as small as an arbitrary fixed positive power of the
prime. Fix \(0<\tau<1/3\), put \(a=\tau/10\), and fix \(c_0>0\).
Except for a set of primes having \(O_\tau(P^{1-\kappa})\) members
in \([P,2P)\) for some \(\kappa=\kappa(\tau)>0\) and sufficiently
large dyadic \(P\) depending also on \(c_0\), the following holds.
Uniformly for
\[
           c_0 p^\tau\le H\le p^{2/5},\qquad
           d\le p^a,\qquad b\bmod d ,
\]
each Legendre sign occurs on \((1/2+o(1))H/d\) integers
\(1\le t\le H,\ t\equiv b\bmod d\).

To prove this, take fixed \(H,d,b\) in the enlarged ranges
\[
       c_0 P^\tau/2\le H\le 2(2P)^{2/5},\qquad d\le(2P)^a .
\]
For the progression \(\mathcal I\) in \([1,H]\) expand
\[
 \sum_{\substack{P\le m<2P\\m\ {\rm odd}}}
         \left|\sum_{t\in\mathcal I}(t/m)\right|^2
       = \sum_{t,u\in\mathcal I}
                  \sum_{\substack{P\le m<2P\\m\ {\rm odd}}}(tu/m)
       \ll P H\log(2H)+H^4 .                                          \tag{4a}
\]
We use the ordinary Jacobi symbol. There are \(O(H\log(2H))\)
pairs even in the full interval with \(tu\) square, by writing
them with the same squarefree part \(k\) and summing \(H/k\).
Otherwise the symbol as a function of odd \(m\), extended by zero
at even \(m\), is a nonprincipal character modulo \(8tu\).
Indeed use quadratic reciprocity and the supplementary law at 2.
One can make the symbol negative by choosing an odd unit \(m\)
congruent to 1 modulo 8, nonsquare at just one odd prime appearing
to odd order in \(tu\), and square at all other odd prime factors.
If the squarefree part is 2 take \(m\equiv5\bmod8\) square at
all the odd prime factors. The incomplete sum therefore costs
at most \(8tu\) by period summation, proving (4a).

Use a geometric grid in \(H\) of ratio \(1+1/\log P\),
with \(O_\tau((\log P)^2)\) points covering the original range.
By (4a), for each grid point and progression at most
\[
          O\big((P\log(2H)/H+H^2)d^2(\log P)^2\big)
\]
primes have absolute character sum exceeding \(H/(d\log P)\).
The union over the grid and all \(d,b\) therefore costs
\[
        O_{\tau,c_0}\big((P^{1-\tau}+P^{4/5})
                                      P^{4a}(\log P)^5\big).
\]
Both exponents are strictly below one by the choice of \(a\).
Take any sufficiently small \(\kappa>0\) and absorb the fixed constants
by increasing the starting \(P\). Between grid points sandwich
the count of each sign by its counts at the two endpoints.
This proves the assertion.

## Many different short vectors at a large prime

Fix a finite set \(S\) of primes to avoid, including all nongood primes.
Fix the reduced progression \(b_0\bmod m\) required of the final
modulus, including every prime divisor of \(m\) in \(S\).
Choose a good prime \(\ell\notin S\), and keep it fixed for now.
Use \(\tau,a\) as in the preceding section, and a fixed \(K\ge1\).
We shall use \(q=pd\) and \(\ell q\), with \(p\equiv2\bmod3\)
a sufficiently large good prime outside \(S\cup\{\ell\}\) and
outside the sparse exceptional set of the sign count for
\(c_0=1/K\). Require \(d\) squarefree, \(d\le p^a\), prime to
\(S\cup\{\ell\}\), with \(d\equiv b_0/(\ell p)\bmod m\).
Use any parameter
\[
                    1\le L_p\le p^{1/3-\tau}.                          \tag{5}
\]
Condition on **arbitrary** local choices at all primes below \(p\)
other than \(\ell\).

We claim that with conditional probability
\[
                      \gg_{S,m,\ell,K,\tau}\frac{\log p}{p L_p^3}              \tag{6}
\]
some such \(q\) has a primitive integer vector \(v\in\Lambda(q)\)
with
\[
                             0<|v|\le q^{1/3}/(K L_p).                 \tag{7}
\]
Here primitive means that the three ordinary integers have gcd one.

To prove this, take \(D\) running over powers of \(512\) with
\(p^{a/2}\le D\), \(2D\le p^a\). There are \(\gg\log p\) such
choices. Put \(H=(pD)^{1/3}/(K L_p)\). For each permitted \(d\)
in \([D,2D)\) count vectors satisfying
\[
 \begin{gathered}
  v_i\in[1,H]\cap\mathbb Z,\quad |v|>H/4,\quad (v_3,d)=1,\qquad
                (v_1,v_2)\equiv v_3\lambda\bmod d,\\
              (v_1/p)=(v_2/p)=(v_3/p),\qquad \gcd(v_1,v_2,v_3)=1 ,
 \end{gathered}                                                         \tag{8}
\]
where the three parentheses with denominator \(p\) are Legendre
symbols. We show that the number is \(\gg \varphi(d)H^3/d^3\),
uniformly in all the conditioned data.


For each unit residue \(v_3\bmod d\), all three coordinates
are independently restricted to one progression each. We have \(p^\tau/K\le H\le p^{2/5}\).
Each sign therefore occurs on a proportion \(1/2+o(1)\) of each
progression, uniformly, by the sign count. Thus the common
sign condition retains \((1/4+o(1))\varphi(d)H^3/d^3\) before imposing
primitivity and the lower size cutoff.

Even ignoring signs, a common divisor \(j\ge2\) must be prime to
\(d\). Dividing the vector by \(j\) preserves the linear congruences
and the unit condition. For \(j\le H/d\) the count lost is at most
\(\varphi(d)(H/(jd)+1)^3\) for each \(j\). For \(H/d<j\le H\)
there is at most one vector per unit residue of the divided third
coordinate, again for each \(j\).
Thus the loss is at most
\[
 \frac{\varphi(d)H^3}{d^3}
        \left(\sum_{j\ge2}j^{-3}+O(d/H+d^3/H^2)\right).
\]
Here \(d^3/H^2=o(1)\) uniformly. The sum is less than \(21/100\)
by summing through 4 and bounding the remaining tail by the integral
from 4 to infinity. The lower size cutoff costs at most another
\((1/64+o(1))\varphi(d)H^3/d^3\), leaving the asserted positive
proportion.

We record the elementary averaging facts over \(d\) used next.
\[
       \sum_{d}\frac{\varphi(d)}{d^3}\gg_{S,\ell}\frac1D,\qquad
       \sum_{d,d'}\frac1{\operatorname{lcm}(d,d')^2}\ll\frac1D.         \tag{9}
\]
In the first estimate the permitted squarefree numbers have
positive lower density in \([D,2D)\). Use the specified reduced progression and require avoidance of
the other fixed primes and of prime squares up to a fixed bound
by CRT. There are only finitely many reduced progressions modulo
\(m\), so all estimates are uniform in this choice. Then use
the union bound \(D\sum_{r>Y}r^{-2}+O(\sqrt D)\) for squares
with \(r>Y\). The finite products are bounded below by a positive
constant as \(Y\) grows. Also
\[
   \sum_{d\le2D} d/\varphi(d)
        \le 2D\prod_p(1+1/(p(p-1)))\ll D
\]
by expanding over squarefree divisors. Hence a positive proportion
of permitted \(d\)'s have \(\varphi(d)/d\gg_{S,\ell}1\).
In the second estimate drop the restrictions except
\(D\le d,d'<2D\), bound the summand by \((d,d')^2/D^4\),
and use at most \((2D/g)^2\) pairs of gcd \(g\), \(1\le g\le2D\).

The total number of incidences of \(v\) with \(d\) in (8) is
\(\gg_{S,\ell}H^3/D\). A vector counted for both \(d,d'\)
satisfies the same congruences and unit test at
\(e=\operatorname{lcm}(d,d')\le 4D^2<H\), by compatibility.
There are \(O(H^3/e^2)\) such vectors, by summing over \(v_3\bmod e\)
and again dropping signs. The second moment of the multiplicities
is \(O(H^3/D)\) by (9). Cauchy–Schwarz thus gives
\(\gg_{S,\ell}H^3/D\) distinct vectors. The real height bands
\((H/4,H]\) for different \(D\)'s are disjoint. Together we have
\[
                \gg_{S,\ell,K} p(\log p)/L_p^3
\]
distinct primitive vectors, with each of them paired with at least
one eligible \(d\) for which the size requirement (7) holds.

These vectors give distinct projective directions modulo \(p\).
Indeed \(2\max H^2<p\) for large \(p\), so coincidence forces
the ordinary two-by-two minors to vanish. Primitivity and positivity
then give equality. Each direction occurs as the gradient at
some all-unit solution of \(F=n\bmod p\). Take
\(r_i^2=v_i/v_3\bmod p,\ i=1,2\). The common sign allows these
square roots. Choose signs so that
\(1+r_1^3+r_2^3\ne0\), possible already by changing the first sign.
Since \(p\equiv2\bmod3\), solve
\[
                  u^3(1+r_1^3+r_2^3)=n\bmod p .
\]
The triple \((u r_1,u r_2,u)\) works. The number of all-unit solutions
modulo \(p\) is at most \(p^2\) by the cube bijection. Thus the
conditional probability of one of the required directions is
bounded below as in (6). At such a direction the vector lies in
\(\Lambda(pd)\), proving the claim. Throughout these estimates
constants can also depend on \(m,\tau\).
The same proof for **one** real \(D\) satisfying
\(p^{a/2}\le D,\ 2D\le p^a\), using \(D\le d<2D\), gives
the lower bound \(c/(pL_p^3)\), with the same dependencies of
the positive constant.

## Passing to infinitely many primes

Take \(\tau=1/4\) and \(L_p=L(\ell p^{1+a})\), using only the
primes satisfying (5). Under the divergence assumption of (1),
\[
             \sum_{\substack{p\equiv2\bmod3\\p\ {\rm as\ in}\ (5)}}
                         \frac{\log p}{p L_p^3}=\infty .               \tag{10}
\]
In fact \(\sum_{j\ge1} L(2^j)^{-3}=\infty\) by the integral test.
This still holds with \(L(\ell\, 2^{(1+a)(j+1)})\) in place of
\(L(2^j)\) by monotonicity and bounded gaps of the rounded exponents.
By the [prime number theorem for fixed progressions](https://ford126.web.illinois.edu/Anatomy_lectnotes.pdf#page=8)
the sum of \((\log p)/p\) on \(2^j\le p<2^{j+1}\), \(p\equiv2\bmod3\),
is bounded below for large \(j\). Finally primes failing the upper
bound on \(L_p\) contribute a convergent sum, even over all integers.
The exceptional primes of the sign count
also contribute a convergent sum by the power saving in each
dyadic interval.

Work in the product space omitting \(\ell\), revealing primes in
increasing order. The lower bound (6) holds for every history.
The probability of missing all the indicated events in a finite
interval of primes is therefore at most the product of one minus
the lower bounds, by successive conditioning. By (10) the product
tends to zero with the upper endpoint. Almost surely in this product
there are infinitely many successes. At each success choose the first
pair \(q,v\) in a fixed ordering of the finite lists. The moduli tend
to infinity. Neither the choices nor the set of success indices
depend on the omitted prime data.

## A second modulus removes the scalar obstruction

Given \(C\ge1\), use \(K=12C\ell^2\) in (6)–(7).
On all the selected \(q\), take a minimizing representative
\(T=T(q)\) by a fixed tie rule. It only uses data outside \(\ell\).
Suppose that on the squarefree moduli avoiding \(S\) in the given
reduced progression,
\[
                         M(r)\le C r^{5/3}L(r)                         \tag{11}
\]
for every sufficiently large \(r\).
Take also a minimizing \(T'=T(\ell q)\). For large selected \(q\),
\(T'=T+q w\) with integral \(w\). Expanding the cubics gives
\(q\mid 3J(T)\cdot w\). Since \(q\) avoids 3 and \(v\) is in the
gradient line modulo \(q\),
\[
                            q^2\mid v\cdot(T'-T).
\]
Write \(b_q\) for the representative in
\([-q^2/2,q^2/2)\) of \(v\cdot T\bmod q^2\), fixed before
revealing the data at \(\ell\). On the other hand
\(L(\ell q)\le L_p\), so (7), (11), applied only at \(\ell q\)
which lies in the given progression, give
\[
             |v\cdot T'|\le
                    3 C\ell^{5/3} q^2/K<q^2/2 .
\]
It follows that \(v\cdot T'=b_q\), so (11) forces
\[
                      v\cdot U_\ell\equiv b_q\bmod\ell                  \tag{12}
\]
at all sufficiently large successes.

Conditional on the data outside \(\ell\), each test (12) has
probability at most \(6/\ell\). Indeed \(v\) is primitive, so it
specifies an affine plane modulo \(\ell\). The polynomial \(F-n\)
restricted to this plane is nonzero. After eliminating one variable
its degree-three part is
\(X^3+Y^3+(aX+bY)^3\), nonzero by inspecting the mixed and pure
terms since \(\ell\ne3\). There are at most \(3\ell\) zeros by
the polynomial zero bound, whereas there are at least \(\ell^2/2\)
all-unit solutions by Mesh. No independence across the tests is
needed. The event that all sufficiently late tests hold also has
probability at most \(6/\ell\), by taking the increasing union of
the events that every test after a fixed index holds.

It follows that (11) has probability at most \(6/\ell\) without
conditioning. We may use arbitrarily large \(\ell\) in this
argument for the same event (11). Its probability is zero.
Taking all integer \(C\ge1\) proves the divergence half of (1),
including the restriction on the moduli. Enlarging any requested
finite set of excluded primes to include the nongood ones was harmless.

## The one-scale lower bound

Fix \(0<\epsilon<1/3\). Keep \(S,m,\ell\) as above. Take
\(\tau=\epsilon/2,\ a=\tau/10\), and \(K=12\ell^2\).
Put \(R=X/\ell\) and choose fixed exponents
\[
          \frac1{1+a}<b<c<\frac1{1+a/2}.
\]
For each sufficiently large \(X\) take the indicated good primes
\(p\equiv2\bmod3\) between \(R^b\) and \(R^c\) outside the
exceptional set for the sign count. For each such \(p\) we can
use the single interval with \(D=R/p\). Indeed \(p^{a/2}\le D\)
and \(2D\le p^a\). Set \(L_p=Y\). The upper bound
\(Y\le X^{1/3-\epsilon}\) ensures (5), since
\(X\le\ell p^{1+a}\) and
\((1+a)(1/3-\epsilon)<1/3-\tau\).
All the resulting \(\ell q\) lie in \(\mathcal D\cap[X,2X)\).

The sum of \(1/p\) over this set of primes is bounded below by
a positive constant for large \(X\), by the same progression theorem
and sparse exception estimate as in (10). Thus successive conditioning
outside \(\ell\), now with the single-interval estimate following (9),
gives probability at least
\(1-\exp(-c_1/Y^3)\gg Y^{-3}\) of some success, for a fixed
\(c_1>0\). Choose the first success without using any data at \(\ell\).
Exactly as for (12), if \(M(\ell q)\le Y(\ell q)^{5/3}\), then
the test (12) must hold. With conditional probability at least
\(1-6/\ell\) it fails. This proves the lower bound in (1a).

## Verification scope

Five Lean modules were checked in the following import order. The
reported axioms for their stated results lie in
`propext`, `Classical.choice`, and `Quot.sound`.

* [AllScalar](Dec29FXAllScalar.lean) proves the divisibility
  \(q^2\mid v\cdot(T'-T)\) and the version with both vectors short.
* [AllDirection](Dec29FXAllDirection.lean) proves injectivity of the
  reduction of the short primitive directions using Bézout witnesses
  for primitivity. It gives the cube root in the prime field
  and realizes the required squared ratios as a gradient direction,
  given the two square roots.
* [AllOverlap](Dec29FXAllOverlap.lean) proves the finite
  Cauchy–Schwarz incidence bound from the first moment and the
  intersections, including the application to their scaled bounds.
* [AllMoment](Dec29FXAllMoment.lean) proves the finite prime-product
  majorant for the average over integers through \(N\), with arbitrary
  nonnegative weights, as used in the exponential estimate for (4).
* [AllResidue](Dec29FXAllResidue.lean) proves (12) assuming the small
  size condition just at the second modulus. It also checks the
  nonvanishing of at least one of the two pure cubic coefficients or
  the first mixed coefficient on the eliminated plane.

The local laws, character sums, estimates on the vector counts,
probability arguments, transference and conclusions (1) and (1a)
are on paper.
