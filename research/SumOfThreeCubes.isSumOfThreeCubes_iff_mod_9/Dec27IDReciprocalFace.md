# The same leading pair at the two ends of a reciprocal family

Let $L\in\mathbb Q^\times$, $e>0$, $3\nmid e$. Suppose three rational
functions satisfy
\[
    x^3+y^3+z^3=L/t^e,\qquad S=x+y+z\in\mathbb Q[t].
    \tag{1}
\]
This is the shape of the [reciprocal total problem](Dec26RSGapTotal.md)
with an arbitrary polynomial total. Even one such triple would give
rational points with integer total at every nonzero integer level.
Indeed choose rational $t_0,w_0\ne0$ with $n t_0^e/L=w_0^3$,
possible by Bézout for $3,e$, then take $t=t_0 k^3$ and multiply all
coordinates by $w_0 k^e$ for sufficiently divisible positive integers $k$.
There are only finitely many poles to avoid. This does not assert
integrality of the three coordinates.

**Necessary conditions.** The same two coordinates have the largest
poles both at zero and at infinity. Permute so they are $y,z$.
Then $S\ne0$. Put $m=\deg S$, $A=y+z$, $W=y-z$, and use the
following reduced expressions with polynomials over $\mathbb Q$.
\[
 A=\frac{t^h P R^2}{Q},\qquad
 W=\frac{D}{t^b Q R}.
 \tag{2}
\]
Here $P,Q,R,D$ are nonzero at zero, $(Q,PR)=1$, $(D,QR)=1$.
Write $p,q,r$ for the degrees of $P,Q,R$. Then
\[
 2b=e+h,\qquad b>e/3,\qquad
 h+p+2r-q=m-2l,\quad l\in\mathbb Z_{\ge1}.
 \tag{3}
\]
At the 3-adic weight $\rho$ where $3v_\rho(S)=v_3(L)-e\rho$,
let $j$ be the largest active exponent of $S$. At least $e+3j$
**distinct** geometric nonzero roots of $PQ$ have valuation $\rho$
and odd multiplicity in $PQ$. If $j<m$ there is an additional
nonzero root of $PQR$ at a strictly smaller valuation. In particular
\[
  2q\ \ge\ 2b + 2l + 3j - m + r + \mathbf 1_{j<m}.
 \tag{4}
\]
There is a slightly stronger term $2r$ in place of $r$ when $j=m$.
Here the denominator $Q$ is that of the pair sum $A$ away from zero.

A useful special case is when **one coordinate is polynomial**. It must
be $x$. Then $A$ is polynomial, no monomial times a square can serve
as $A$, and necessarily
\[
 \deg S\ge\deg A+2,\qquad
 \deg A\ge e+h+3j+1,\qquad
 \deg S\ge 2\lceil e/2\rceil+3 .
 \tag{5}
\]
In particular, none of the affine through quartic polynomial totals can
give (1) with one polynomial coordinate, irrespective of the number
of poles of the other two. The square obstruction includes attempts
with $A=B^2$ and $BW$ a Laurent polynomial.

These are paper results. The characteristic-three polynomial
[derivative test](Dec27IDReciprocalFace.lean) and the local
[polynomial descent](Dec27IDFace.lean) have Lean proofs. The Gauss
valuation arguments and passage to roots on small discs are on paper.

## Selecting the pair

Use $v=v_3$, $v(3)=1$, and the multiplicative Gauss valuations
$v_u(\sum_i a_i t^i)=\min_i(v(a_i)+i u)$ on $\mathbb Q_3(t)$,
extended by subtraction on quotients. At $u=a/c$ in lowest terms
substitute $t=\pi^a T$ with $\pi^c=3$ and divide by the corresponding
power of $\pi$ before reducing. The initial forms are rational
functions over $\mathbb F_3$. These assertions follow from
multiplicativity of leading forms. The weight functions are continuous
piecewise linear with finitely many breaks and integral slopes and
intercepts wherever linear.

For each of the three pair sums $A_i$, with $A=y+z$ as one possible
choice, we have
\[
 A_1+A_2+A_3=2S,\qquad
 3 A_1 A_2 A_3=S^3-U,\qquad
 \frac34 A W^2=U-S^3+3A(S-A/2)^2,\quad U=L t^{-e}.               \tag{6}
\]
No pair sum vanishes identically since $U$ is not a cube in $\mathbb Q(t)$.
At every weight, writing $s=v_u(S)$ and $\nu=v_u(U)$, we have
$v_u(S^3-U)=\min(3s,\nu)$. Indeed the initial forms cannot cancel,
since $\nu$ comes from a monomial whose exponent is prime to three.
Allow $s=+\infty$ if $S=0$ for now.

If $w$ is the least pair-sum weight, then $1+3w\le\min(3s,\nu)$,
so $w<s$ and at least two pair sums have weight $w$. We claim the
inequality is strict. If there were equality, all three pair sums
would have weight $w$. It suffices to rule this out at rational weights,
since equality of the three weights is a finite union of intervals and
points with rational finite endpoints. There are three cases.

* If $\nu=3s$, the denominator of $u$ divides $e+3i$ for an active
  coefficient of $S$ in degree $i$, so is prime to three. Hence
  $s-w=1/3$ is impossible.
* If $\nu<3s$, the last equation of (6) reduces after scaling to
  \[
             (\bar W/\bar A)^2=1+c_0 T^{-e}/\bar A^3,
             \qquad c_0\ne0 .                                     \tag{7}
  \]
  Here a bar denotes reduction at the indicated weight, with the
  corresponding scale. The right side is not a square. In general
  for a nonzero rational $H$ in characteristic three and $3\nmid i$,
  the rational function $1+T^i H^3$ has a simple zero over the
  algebraic closure away from zero and infinity. Indeed $T^i H^3$ has
  nonzero order at each end and is nonconstant. At any preimage of
  $-1$ its logarithmic derivative $i/T$ is nonzero.
* If $\nu>3s$, the reduction instead reads
  \[
              (\bar W/\bar A)^2=1+c_0(\bar S/\bar A)^3,
              \qquad c_0\ne0.                                   \tag{8}
  \]
  Write $u=a/c$ as above. Since $s-w=1/3$ we have $3\mid c$.
  The surviving exponents of each polynomial are congruent modulo
  $c$, and the same assertion for rational functions means a monomial
  times a rational function of $T^c$. Thus
  $\bar S/\bar A=T^b H(T^c)$ with $ab\equiv c/3\bmod c$. In particular
  $b=(c/3)i$ with $3\nmid i$. In the variable $V=T^{c/3}$ this is
  $V^i H(V^3)$, a monomial times a cube. Consequently
  $1+c_0^{1/3}\bar S/\bar A$ has a simple nonzero root in $V$.
  Substitution $V=T^{c/3}$ multiplies its multiplicity by a power of
  three, and cubing multiplies it by three again. So (8) too is
  impossible.

There is a unique pair sum $A$ with weight $a_0>w$ and this choice is
locally constant, hence constant on the real line. The other pair sums
are opposite to leading order. Their difference $W$ has weight $w$.
Thus $y,z$ have weight $w$, while $x=S-A$ has strictly larger weight.
In particular at either end where $w$ gives a pole, precisely $y,z$
share this largest pole. The identity
\[
                 1+a_0+2w=\min(\nu,3s)                         \tag{9}
\]
also shows $1+3a_0>\min(\nu,3s)$.

## Orders at both ends

At zero write $h=\operatorname{ord}_0 A$ and $-b=\operatorname{ord}_0 W$.
Equation (9) for large positive weights gives $h-2b=-e$ and $h>-e/3$.


If $S=0$, substitute $t=T^3$ in (1) and multiply the three functions by $T^e$.
The sum-zero identity gives $3XYZ=L$ for the scaled functions
$X,Y,Z$ with $X+Y+Z=0$. They therefore define a map from the projective
line to the smooth cubic $-3XY(X+Y)=L Z_0^3$. Smoothness follows by
partial derivatives and $L\ne0$. A rational map of nonsingular curves
from the projective line to a smooth plane cubic is constant by
Riemann–Hurwitz. A nonzero constant $T^e x(T^3)$ is impossible since
$3\nmid e$. Hence $S\ne0$.

For large negative weights we now have
$d+2w_\infty=3m$ with $d<w_\infty$.
Thus $w_\infty=m+l$ and $d=m-2l$ for an integer $l\ge1$.
Since $m\ge0$ this proves the pole assertion at infinity as well.
Expression (2) follows directly from (6). Away from zero every pole
of $A$ of order $a$ is a pole of $W$ of the same order by the term
$3A^3/4$, and no other poles of $W$ are possible except above zeros
of $A$, there of order at most half the zero multiplicity. This gives
(2) with the claimed coprimalities. In particular
\[
 d=h+p+2r-q,\quad \deg D=b+q+r+m+l.
\]

## The transition weight and the other roots

There is a unique weight $\rho$ with $3v_\rho(S)=\nu$ since $S$ is
polynomial and the right side is strictly decreasing. For
$u\ge\rho$, equation (6) has initial equation
\[
       \bar P\,\bar D^2
       = c\, \bar Q^3
       \begin{cases}
          1 &u>\rho,\\
          1+c'\,T^e\bar S^3&u=\rho
       \end{cases}                                             \tag{10}
\]
for nonzero constants $c,c'$ and bars on the unshifted polynomials
of (2). Indeed the correction $3A(S-A/2)^2$ is strictly higher by
$a_0>w$ and $s>w$. The factor $1+c'T^e\bar S^3$ has degree $e+3j$
and nonzero constant. By the derivative test above, all its roots
are simple. Equation (10) forces $\bar P\bar Q$ to have odd order
at each of these nonzero roots. Factoring a polynomial over the
algebraic closure and normalizing each linear factor for weight $\rho$
shows that each such odd multiplicity is the sum of the multiplicities
of roots of the original polynomial with that residual value. Thus one
gets at least $e+3j$ distinct roots of $PQ$ of odd multiplicity
and valuation $\rho$.

Suppose $j<m$ but there is no nonzero root of $PQR$ of valuation below
$\rho$. The degrees of $\bar P,\bar Q$ at $\rho$ are then $p,q$
respectively, by the same linear factor test. By (10) the degree of
$\bar D$ there is $(3q+e+3j-p)/2$. But
$2\deg D=3q+e+3m-p$ by (3). Hence $D$ has a root $\alpha$ at a
smaller weight $u=v(\alpha)<\rho$. On the open disc
$t=\alpha(1+v_0)$, $v(v_0)>0$, all factors of $A$ therefore have
constant absolute value.

We give the local contradiction, adapting the
[simultaneous break argument](Dec27IDWeights.md#a-root-at-a-break).
Put $F=W/A,\ Z=x/A,\ V=U/A^3,\ Z_0=Z(\alpha)$ and
$n_0=v_u(V)=\nu-3a_0$. On the disc
\[
       3 F^2+4 Z^3+1=4V,\qquad
       3F^2+4B^3+12 Z_0 B^2+12 Z_0^2 B=4(V-V(\alpha)),
       \quad B=Z-Z_0.
\]
At every positive weight $c$ on $v_0$ the right hand side of the
second equation has weight $n_0+c$ with linear initial term. Indeed
$A/A(\alpha)=1+E$ where the coefficients of $E$ are integral with
zero constant. Its cube differs from one in weight at least
$\min(1+c,3c)>c$. The coefficient of $v_0$ in $(1+v_0)^{-e}$ is a
unit. Denominators of the functions involved have constant reductions
at positive weights, so the initial forms are polynomials.

Let $\beta=v(Z_0)$, allowing $+\infty$. We have
$3\beta\ge\min(0,n_0)$ by the first equation at $\alpha$. As
$c\downarrow0$, the quantity $1+2v_c(F)$ tends to
\[
   M=1+2(w-a_0)=3(s-a_0)<n_0,\qquad M<1.
\]
Translation of a Gauss variable by a unit preserves its weight-zero
norm, giving the stated limit also for rational functions. Thus $M$
is strictly below $3/2+3\beta$. For large $c$, the same quantity
has slope at least two since $F(\alpha)=0$. By continuity some positive
rational $c$ gives
\[
           \Lambda=1+2v_c(F)=\min(n_0+c,3/2+3\beta).
\]
Now $v_c(B)\ge\Lambda/3$ since otherwise its cube is uniquely
smallest. The quadratic term in $B$ has weight strictly greater
than $\Lambda$. Reducing at $\Lambda$ gives
\[
         a E_1^2=b' E_2^3+c' E_2+d' V_0,\quad
         ab'\ne0,\quad (c',d')\ne(0,0).
\]
Here $E_1$ is a nonconstant polynomial with zero constant term from
$F$, and $V_0$ is the rescaled disc variable. The polynomial $E_2$
from $B$ may be zero. The displayed equation is impossible by
[IDFace.constant](Dec27IDFace.lean). This proves the extra root claim.

Counting degrees yields $p+q+r\ge e+3j+\mathbf 1_{j<m}$, with the
term $r$ on the left unnecessary when $j=m$. Substitution into (3)
gives (4). If $x$ is polynomial, $A$ is polynomial and $q=0,h\ge0$.
The inequality $m>d=h+p+2r\ge e+3j$ implies $j<m$, so (5) follows
by parity and the extra root. The odd roots in (10) preclude $A$
being a monomial times a square. These restrictions leave open the
existence of families (1) and of isolated integer triples.

## A rank test with residue classes of roots

A further application of the same leading pair works without assuming
a polynomial coordinate. Put
\[
      G=t^e S^3-L,\quad H=t^e S^3-9L,\quad k=\mathbb Q(\sqrt{-3}).
\]
Let $E$ denote the total-plane elliptic curve over $\mathbb Q(t)$.
Here $S$ is any nonzero polynomial. We give a computable upper
bound for its rank by refining the
[three-isogeny test](Dec26RSReciprocalTotal.md#the-independent-three-isogeny-test).

Let $G_i$ be the distinct monic irreducible rational factors of $G$.
Define a subspace $\mathcal V_G$ of vectors $a=(a_i)$ modulo three.
We impose the following restrictions.

* $\sum_i a_i\deg G_i=0\bmod3$ and $\prod_i G_i(0)^{a_i}$ is a rational
  cube.
* At every 3-adic weight $u$ and every geometric nonzero residue
  $\eta$, impose
  \[
         \sum_i a_i\operatorname{ord}_{T=\eta}\bar G_{i,u}=0\bmod3 .
  \]
  As before a bar means normalized reduction after substituting
  $t=3^u T$. Only the finitely many root valuations of $G$ contribute.
  One can equivalently count roots with valuation $u$ in each fixed
  nonzero residue class after scaling, counting multiplicities of
  each $G_i$.

Thus any $G_i$ containing even one root at $\rho$ has $a_i=0$,
by the simple roots of the reduced factor in (10).

Let $H_j,\overline H_j$ be the pairs of distinct monic irreducible
factors of $H$ over $k$ interchanged by conjugation, one index for
each pair. Here the bar denotes conjugation. Let $\mathcal W_H$ be
the subspace of vectors $b=(b_j)$ modulo three satisfying
\[
             \prod_j\big(H_j(0)/\overline H_j(0)\big)^{b_j}
                         \in k^{\times3}.
\]
Then
\[
              \operatorname{rank} E(\mathbb Q(t))
              \le \dim\mathcal V_G+\dim\mathcal W_H.                \tag{11}
\]
In particular zero on the right excludes (1). Even when both
polynomials factor, this can sometimes decide the section test.

To prove it let $K=G/(3t^e)$. The two descent maps for the dual
three-isogenies, as in the linked argument, use the curve
$y^2=x^3+(Sx+K/2)^2$ and its partner
$y^2=x^3-3(Sx+H/(18t^e))^2$. The first map on a triple is
the [ordinate class](Dec27IDTotalAny.md#independence-on-the-common-sum-plane)
$-B^2C$ in $\mathbb Q(t)^\times/\mathbb Q(t)^{\times3}$ where
$A,B,C$ are the complementary coordinates. Up to sign and inversion
this is the usual completed-square descent function. One can choose
$A$ to be the unique pair sum with larger weight for every weight,
by cyclically rotating the coordinates. Each cyclic rotation changes
the class only by a power of $K$, since $ABC=K$. The boundary classes
are also generated by $K$.

For this choice we have $\bar B=-\bar C$ with the same scale at
every weight. Hence $-B^2 C$ has cube initial form at every weight.
At zero and infinity its leading Laurent coefficients are cubes and
its orders are multiples of three. Every other possible order
nonzero modulo three lies at a zero of $G$. At integral places off
$G$ all complementary coordinates must be units, and if any has a
pole, exactly two have equal pole order $l$ and the third has zero
order $2l$ by their sum and product. The order of $-B^2 C$ is then a
multiple of three in every case. Thus the class is represented by
$\prod_i G_i^{a_i}$, with no extra scalar by the cube at infinity.
The leading term at zero and all the initial forms give precisely the
necessary conditions above. This first descent image therefore has
dimension at most $1+\dim\mathcal V_G$.

On the partner the class of
$y-\sqrt{-3}(Sx+H/(18t^e))$ over $k(t)$ changes to its inverse
under conjugation. Away from zero and infinity it is supported on
$H$ by the same product-of-conjugates argument as in the linked test.
Infinity contributes no order modulo three after scaling $x,y$ by
$t^{-2m},t^{-3m}$. Every fixed prime of conjugation, in particular
zero, has order divisible by three. Thus only the factors indexed by
$j$ can occur and the exponents in each pair are opposite.

The leading coefficients of the partner descent class at infinity
and zero are cubes. At infinity the specialized partner has no
affine rational point. Indeed its dual isogeny takes rational points
to rational points on the level-zero curve of total $s_m$, where
all rational points are the three boundary points. The image of the
dual lies in the kernel of the original descent map on that fiber.
The nonidentity boundary points have nontrivial class
$s_m^3/3$ or its inverse. The kernel of the dual itself has no
nonidentity rational point since its two affine points have
$x=0$ and nonrational ordinate. Hence a rational point on the
partner specializes to the origin. For a nonidentity point this
gives a pole of the rescaled abscissa and the leading coefficients
satisfy $y_0^2=x_0^3$ there, so the leading ordinate is a cube.

At zero put $a=\lceil e/3\rceil$ and scale $x,y,S,H/(18t^e)$
by $t^{2a},t^{3a},t^a,t^{3a}$ respectively. The last term now has
order $l=3a-e=1$ or $2$. If the rescaled $x$ has order at most zero,
the leading terms again satisfy $y_0^2=x_0^3$. For positive order
of $x$, order one with $l=2$ would make the cubic term uniquely
dominant of odd order three, impossible. Otherwise the two factors
of the cube have orders $l$ and $3\operatorname{ord}(x)-l$, both
nonzero modulo three, impossible at the fixed place zero. These
arguments give the scalar normalization and the condition defining
$\mathcal W_H$. Restriction from the rational field to $k(t)$
does not lose a descent class since the extension degree is two.

Composition of the two isogenies bounds the dimension of
$E(\mathbb Q(t))/3E(\mathbb Q(t))$ by the sum of the two image
dimensions. The rational boundary subgroup contributes one dimension
to this quotient by finite generation, giving (11). Rank zero
excludes an affine point by the same good specialization at infinity
as in the [wild inertia argument](Dec27IDReciprocalChart.md).

### A consequence for the affine total

For $e=1,S=1+t$, put $g=t(1+t)^3$. Any affine section requires at
least one of the following two events.

* $g-L$ has a **rational root**.
* Some root $\alpha$ of $g-9L$ satisfies
  $\sqrt{-3}\in\mathbb Q(\alpha)$.

Indeed, if the first event fails, $G$ is either irreducible or a
product of two irreducible quadratics, counted with multiplicity.
The residue test at $\rho$ kills at least one coordinate of
$\mathcal V_G$, and the degree test then kills any remaining
coordinate. If the second event fails, every irreducible rational
factor of $H$ stays irreducible over $k$, so $\mathcal W_H=0$ as well.
This refines the reducibility requirement in the
[reciprocal total theorem](Dec26RSReciprocalTotal.md). In particular
when $L>0$ and $H$ is irreducible over $\mathbb Q$, it has a real
root, which rules out the second event.

### An example with a reducible quartic

Take $e=1$, $S=1+t$, $L=-1728/49$, and use $v=1+t$ as the
polynomial variable in this example. Then
\[
 49G=(7v^2-28v+48)(7v^2+21v+36),\qquad
 49H=49v^4-49v^3+15552 .
\]
Both quadratic factors are irreducible over $\mathbb Q$ by negative
discriminant. Here $v_3(L)=3$ and $\rho=3$, $j=0$. The simple
residue root kills the coordinate of one quadratic in $\mathcal V_G$.
The degree condition kills the other.

The polynomial $H$ is irreducible over $k$. To verify irreducibility
over $\mathbb Q$, its monic reduction modulo 11 is $v^4-v^3+4$.
The remainder of $v^{121}-v$ is $4v^3+v^2+3v-2$, coprime to it, so
there is no factor of degree one or two. If $H$ split over $k$ it
would split into two conjugate monic quadratics after scaling. But
the monic reduction modulo five is
\[
             (v+1)(v^3-2v^2+2v-2).
\]
The cubic is irreducible by testing the five residues and remains so
over $\mathbb F_{25}$. The monic quadratic factors would be integral
at the primes above five and would retain their degrees, which is
impossible. Thus $\mathcal W_H=0$ and (11) excludes any rational
section. The earlier test requiring irreducibility of both quartics
does not apply to $G$, and the leading-monomial criterion likewise
does not apply because $v_3(L)>1/2$.

This example extends to infinitely many parameters. Choose any integer
$a\ge3$ with $a\equiv3\bmod495$, and set
\[
 b=\frac{a^2(1+a)}{1+2a},\qquad c=\frac{a(1+a)^2}{1+2a},
 \qquad L=-bc.
\]
Then $G=(v^2+av+b)(v^2-(1+a)v+c)$. Both discriminants are negative
by $a\ge3$, and $v_3(L)=3$ since $a\equiv3\bmod9$. The two modular
tests for $H$ are unchanged because $1+2a$ remains a unit at five
and eleven and $a\equiv3$ at both primes. Thus the rank again
vanishes. The absolute values of these $L$ grow without bound.
