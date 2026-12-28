# Even arbitrary rational rescaling of a direction misses almost all levels

For a triple $P=(x,z,y)$ write $F(P)=x^3+z^3+y^3$ and let
$D(P)=(x+z,y)$. The entries of each triple may be ordered independently.

**Theorem on paper.** Let $X\ge2$. There are
$$
                       O_\epsilon(X^{19/20+\epsilon})
$$
ordered pairs of integral triples $P,P'$ with
$$
    0<|F(P)|\le X,\qquad F(P')=27F(P),\qquad
    D(P')=rD(P),\qquad r\in\mathbb Q,\quad r\ne3.                   \tag{1}
$$
There is no height condition on the triples or on $r$. In particular
the bound applies to the number of distinct levels $n=F(P)$.

At $r=3$ and $x+z\ne0$ the only possibilities are the scaled triple
$3P$ and its swap in the first two entries, since the sum and sum of
cubes determine the product. A vanishing pair sum forces $n$ to be a
cube. Hence on the hard classes $n\equiv\pm3\bmod9$ this proves that
a transfer from a primitive source must change direction, outside a
set of zero density. It gives no obstruction to changing direction
and no disproof of the integer three-cubes conjecture.

[Dec28GRMoving.lean](Dec28GRMoving.lean) and
[Dec28GRResultant.lean](Dec28GRResultant.lean) verify the two
integer equations, the allocation of factors, the divisor identities
and the exceptional cubic calculation used below. The printed axioms
are subsets of propext, Classical.choice and Quot.sound.
The estimates and the final theorem are on paper.
For a fixed scalar there is a [stronger bound](Dec28GRRay.md),
and [exact primitive examples](Dec28GRZero.md) exist at scalar one.

## Counting tools

Write $\ll_*$ to allow a factor $C_\epsilon X^\epsilon$ for every
$\epsilon>0$. All integers that occur below have size $X^{O(1)}$.
The same convention for a rational coefficient bounds its numerator
and denominator. We use the elementary divisor bound $\tau(n)\ll_*1$
for $n\ne0$ and the following consequences.

* A quadratic norm equation $x^2-Dy^2=N$ with $DN\ne0$, even with
  rational coefficients, has $\ll_*1$ integral solutions in these
  size bounds. Clear denominators by a square, absorb square factors
  into $y$ and divide out the common divisor of the resulting pair.
  This costs at most $\ll_*1$ choices. With $D$ squarefree and a
  primitive pair, $x/y$ modulo $|N|$ is a square root of $D$.
  There are $\ll_*1$ such residues, using one class for $|N|=1$.
  A unit has at most four roots at each prime power, and a prime
  dividing $D$ contributes one at exponent one and none higher.
  Within each class the quotient of two elements $x+y\sqrt D$
  is an integral norm-one unit, by multiplying by the conjugate.
  In the real nonsquare case its absolute value, when greater
  than one, is at least two by the even integral trace. Both
  embeddings of each element are polynomially bounded, and their
  product has absolute value at least one. This leaves $O(\log X)$
  sizes and two signs. Negative $D$ gives finitely many units and
  $D=1$ is a product of two integer factors.

* For a rational polynomial $f$ of degree at most three that is not
  a cube in $\mathbb Q(t)$, the number of integral points
  $y^3=f(t)$ with $t$ in an interval of length $V\ge1$ is
  $\ll_* V^{1/3}$. Here a nonzero constant which is not a cube
  gives no points. To include quadratics with repeated roots, the
  following argument uses only classes where $y$ is a unit.
  Discard the at most three points with $y=0$. For every point left,
  choose a prime $p\le X^\delta$ not dividing $3y$ or a common
  denominator of $f$, with $\delta>0$ arbitrarily small. Such a
  prime exists for sufficiently large $X$. In fact if $G$ is the
  product to be avoided then inclusion-exclusion gives
  $X^\delta\varphi(|G|)/|G|+O(\tau(|G|))$ integers in this interval
  coprime to $G$. Use $|G|/\varphi(|G|)\le\tau(|G|)$ and take
  a prime divisor of one of the integers greater than one.

  For a fixed $p$, translate the interval by an integer and use the
  $s=3j$ monomials $t^i y^l$ with $0\le i<j,\ 0\le l\le2$,
  where $j$ is a large fixed constant. The determinant at any $s$
  points has absolute value at most
  $s!(2V)^{3j(j-1)/2} X^{O(j)}$. Choose $M$ the least power of $p$
  with $M^{s(s-1)/2}$ larger than this bound. Then
  $M\ll_j p V^{1/3}X^{O(1/j)}$.
  There are at most $3M$ classes of points modulo $M$ with $y$ a
  unit. In one such class expand each monomial as a power series
  in the change in $t$ from one point, with coefficients integral
  at $p$. The equation determines the coefficients of $y$
  successively by division by $3y_0^2$, a unit. Truncation
  at order $k-1$ agrees modulo $M^k$ since the difference quotient
  in the dependent variable is a unit. Thus the determinant is
  divisible by $M^{s(s-1)/2}$, because surviving exponents must be
  distinct and the changes in $t$ are divisible by $M$.
  Every such determinant vanishes. In each class there is a
  nonzero linear combination of the monomials vanishing on the
  points. Its norm modulo $y^3-f$ is a nonzero polynomial in $t$
  of degree $O(j)$ since $y^3-f$ is irreducible over $\mathbb Q(t)$.
  This bounds the points in the class by $O(j)$. Summing over the
  small primes proves the estimate by taking $\delta$ small
  and $j$ large.

## Two norm equations and three factors

Write $n=F(P)$ and $r=p/q$ in lowest terms. Both $p,q$ are nonzero
since the levels are nonzero. There are integers $a,Y$ with
$$
 D(P)=(-qa,qY),\qquad D(P')=(-pa,pY).
$$
Let $d,e$ be the first entry minus the second of $P',P$, respectively.
Put
$$
 R=4Y^3-a^3,\qquad h=(3q)^3-p^3,\qquad J=(3q)^3+p^3 .
$$
Then $h\ne0$. Since $p,q$ are coprime the integer $m=108n/(pq)$
is defined, and
$$
       p^2R-3ad^2=qm,\qquad 27q^2R-81ae^2=pm .                       \tag{2}
$$
Indeed the equations before division express $108n$ as $p$ times
the first left side and $q$ times the second.
Set $b=pe-qd,\ c=pe+qd$. Multiplication, subtraction and addition give
$$
    hm=81abc,\qquad
    108p^2q^2R=81a(b^2+c^2)+2mJ .                                  \tag{3}
$$
All of $a,b,c,m$ are nonzero, and $R\ne0$ since four is not a
rational cube. Change the sign of $d$ if needed to have $|b|\ge|c|$,
at a cost of at most two. All coordinates are polynomially bounded.
Indeed $|pq|\le108X$, (3) bounds $a,b,c$, and then (2) bounds $Y$.

Allocate factors of $h$ among $81a,b,c$ to obtain nonzero integers
$$
 h=fgk,\quad m=\alpha\beta\gamma,\quad
 81a=f\alpha,\quad b=g\beta,\quad c=k\gamma .
$$
For fixed $p,q$ the number of choices of $f,g,k$ is $\ll_*1$.
Equation (3) now gives
$$
 108p^2 q^2 R
    =\alpha(fg^2\beta^2+2J\beta\gamma+fk^2\gamma^2).                 \tag{4}
$$
All these implications through (4) are included in the Lean
verification.

Denote by $z,w$ the two numbers $p,3q$, in either order so
$|z|\ge|w|$. Fix the ordering, and take dyadic ranges
$$
 |z|\asymp H,\quad |w|\asymp L,\quad
 |\alpha|\asymp A,\quad|\beta|\asymp B,\quad|\gamma|\asymp C,\quad
 T=HLABC\ll X.
$$
Every range starts at least at one. We prove a bound
$\ll_* T^{19/20}$ in each box.

## Large factors of the level

For fixed $p,q,f,g,k$ and two of $\alpha,\beta,\gamma$,
the equation for $Y^3$ in (4) is a noncube polynomial in the third
variable. In $\beta$ or $\gamma$ it is a genuine quadratic.
In $\alpha$ it is a cubic plus a nonzero linear term, since the
parenthesis in (4) is nonzero when there is a solution. The cubic
count applied to the longest side gives
$$
                   \ll_* T/\max(A,B,C)^{2/3}
$$
rows. Indeed $d,e$ are recovered from $b,c$ once $p,q$ are known.
This suffices if $\max(A,B,C)\ge T^{3/40}$. Henceforth suppose
$$
         A,B,C<T^{3/40},\qquad HL\ge T^{31/40}.                     \tag{5}
$$
Fix $w,\alpha,\beta,\gamma$. We need at most $\ll_* Z$ choices
of $z$, where $Z=H T^{-1/20}$. Once $z$ is fixed the factors of $h$
cost only $\ll_*1$ and $Y$ is determined by its cube. In other
parts of the proof one can instead fix $a,Y$. Then (2) is a
quadratic norm equation for $z$ and one of $d,e$ with nonzero
coefficients and right side, so this too costs only $\ll_*1$.

## Small remainder

Suppose $|R|\le Z^3$. The useful divisor is
$$
        a\mid w^3\big((12wY^3)^3-m^3\big).                          \tag{6}
$$
Indeed $zm\equiv12w^2Y^3\bmod a$ by (2), in either ordering,
and $z^3m\equiv w^3m\bmod a$ by (3). Cube the former and use
the latter. For $|a|\le Z$ one has $|Y|\ll Z$. Each $Y$ gives
$\ll_*1$ choices of $a$ by (6), except possibly one $Y$ for which
the integer on the right is zero. That exception costs $O(Z)$.

For $|a|\asymp A_0>Z$ take $\xi=4^{-1/3}$. One has
$$
                |Y-\xi a|\ll Z^3/A_0^2
$$
by factoring the difference of cubes. Put $D=A_0/Z>1$.
Choose coprime integers $u,v$ with
$$
           1\le v\ll D^2,\qquad |v\xi-u|\ll D^{-2}.
$$
This follows by placing the fractional parts of multiples of $\xi$
into $\lceil D^2\rceil$ equal intervals and reducing the resulting
fraction. Also $v\gg D$ since $1\le |4u^3-v^3|\ll v^2|u-v\xi|$.
Consequently the integer $i=vY-ua$ has size $O(Z)$ and
$$
             a\mid w^3\big((12w i^3)^3-(m v^3)^3\big).              \tag{7}
$$
This is (6) multiplied by $v^9$ and reduced modulo $a$.
Every $i$ except possibly one gives $\ll_*1$ choices of $a$ and
hence of $Y$. At the exception $ua\equiv-i\bmod v$, giving only
$O(1+A_0/v)=O(Z)$ choices. Thus (2) bounds the number of possible
$z$ by $\ll_* Z$ as required.

## Large remainder

Now $|R|>Z^3$. Put $W=fk^2\gamma$. Multiplying (4) by $W\beta$
gives
$$
     12z^2 w^2 W\beta R
       =m\big(\beta^2(z^3-w^3)^2+2\beta W(z^3+w^3)+W^2\big).         \tag{8}
$$
Also
$$
     W\mid\gamma(z^3-w^3)^2,\qquad z\mid3(W+\beta w^3).              \tag{9}
$$
For the congruence, multiply $p\mid b+c,\ q\mid b-c$ by $fk$.
Use the first when $z=p$ and the second when $z=3q$.
Since $|b|\ge|c|$ one has $|W|\le|\beta h|\ll|\beta|H^3$.
Thus by (8) and (5),
$$
           |W|\ll\frac{|m\beta|H^4}{L^2 |R|}
                   \ll H T^{9/20}/L^2 .                            \tag{10}
$$

If $L\ge T^{1/4}$ there are only $O(Z)$ possible $W$.
For each, (9) gives $\ll_*1$ choices of $z$ provided
$W+\beta w^3\ne0$. The zero case will be covered below with $\ell=0$.
For $L<T^{1/4}$ one has $H\ge T^{21/40}$ by (5).
Use the integer
$$
             \ell=3(W+\beta w^3)/z .
$$
Here $|\ell|\ll T^{9/20}+T^{33/40}/H\ll Z$ by (10).
Cubing $\ell z\equiv3\beta w^3\bmod W$ and using (9) gives
$$
                  W\mid\gamma w^6(27\beta^3 w^6-\ell^3)^2.         \tag{11}
$$
Unless $\ell=3\beta w^2$, this gives $\ll_*1$ choices of $W$
for each $\ell$. If $\ell\ne0$ then $z$ follows immediately.
If $\ell=0$, (9) alone does not determine $z$. In this case
$W=-\beta w^3$ and the following additional argument applies.

### The zero quotient

Because $k\mid h$ and $(p,q)=1$, one has $(k,w)\le27$.
In the zero case $k^2\mid\beta w^3$, hence $k^2\le27^3|\beta|$.
Fix such a $k$. The integer $f=W/(k^2\gamma)$ is fixed and
so is $a$. In (8) the right parenthesis is
$\beta^2 z^3(z^3-4w^3)$.
After cancelling $z^2$, the equation for $Y^3$ is a cubic in $z$
plus a nonzero linear term and a constant. This polynomial is
not a cube, since it has no quadratic term and its linear term
does not vanish. The cubic estimate yields
$\ll_* B^{1/2} H^{1/3}\ll_* Z$ choices even after summing over $k$,
using $H\ge T^{31/80}$. This covers either range of $L$.

### The exceptional quotient

It remains to treat $\ell=3\beta w^2$ for $L<T^{1/4}$. Then
$$
   W=\beta w^2(z-w),\qquad
   12w^4 R=m(z^3+z^2w+3zw^2-w^3).                                  \tag{12}
$$
The second identity follows by substitution in (8), using
$W\ne0$. Since $(k,w)\le27$, the divisibility $k^2\mid W$
gives $k^2\ll B H$. Fix $k$. Then
$$
           a=\frac{\alpha\beta w^2}{81 k^2\gamma}(z-w).
$$
In $t=z-w$, the polynomial in (12) is
$t^3+4wt^2+8w^2 t+4w^3$. Adding a multiple of $t^3$ does not
make it the cube of a linear polynomial, even over an algebraic
closure. For a cube the square of the linear coefficient would
equal three times the constant times the quadratic coefficient.
Here these two expressions are $64w^4$ and $48w^4$.
Thus (12) again gives a noncube polynomial of degree at most three
for $Y^3$. Summing its estimate over $k$ gives
$$
                  \ll_* H^{5/6}T^{3/80}\le H T^{-1/20}=Z
$$
by $H\ge T^{21/40}$.

This completes the large remainder case. The two divisors (6) and
(7), the identities (8) and (9), and the eliminations (11) and
(12) are covered by the Lean modules. Finally sum the bound
$\ll_* Z$ over the $O(LABC)$ fixed parameters in (5).
The dyadic subdivisions and orderings cost only the allowed losses,
which proves the theorem.
