# Few levels allow cancellation in a common direction

Write $F(x,z,Y)=x^3+z^3+Y^3$. Choose the order of each triple
independently. Its direction here is the pair $(x+z,Y)$. This
note counts integral transfers that preserve this pair up to a
rational scalar.

## A bound for moving scalars

For $0<|n|\le X$ consider triples $P=(x,z,y)$ and $P'=(x',z',y')$
of integers with
$$
 F(P)=n,\qquad F(P')=27n,\qquad
        (x'+z',y')=\frac pq(x+z,y),                                \tag{1}
$$
where $pq\ne0$ and $|p|,|q|\le H$. Exclude the scalar $3$.
For $H\ge1$, $X\ge2$, the number of such levels is
$$
             O_\epsilon\big(H^{11}(H^6 X)^{9/19+\epsilon}\big).     \tag{2}
$$
For a fixed scalar the exponent of $X$ is strictly below $1/2$
for small $\epsilon$. Even the union over all scalars of height
up to $X^{1/27}$ costs $O_\epsilon(X^{506/513+\epsilon})$ levels.
The exponent remains below one for any fixed power less than
$10/263$.

At scalar three the pair sum either vanishes, forcing $n$ to be a
cube, or $P'$ is the scaled triple $3P$ up to exchanging its first
two entries. Indeed the sum and sum of cubes of two numbers give
their product when the sum is nonzero. A hard level $n\equiv\pm3$
modulo nine is never a cube.

This excludes a transfer of this kind from a primitive source on a
positive proportion of the hard levels when the scalar has small
height. It leaves changes of direction or larger scalars open.

## Exact algebra and a finite test

Fix integers $K,J$ with $KJ(K-J)\ne0$ and put $h=K-J$,
$S=\max(|K|,|J|)$. First consider two triples with the same
direction $(-a,Y)$, the first at level $Kn/J$ and the second
at $n$. Write $d,e$ for the respective differences of the first
two entries. The exact conditions are
$$
 J(4Y^3-a^3-3ad^2)=4Kn,\qquad
 4Y^3-a^3-3ae^2=4n,\qquad
 d\equiv e\equiv a\pmod2 .                                         \tag{3}
$$
They give
$$
\begin{aligned}
 3Ja(e-d)(e+d)&=4hn,\\
 h(4Y^3-a^3)&=3a(Ke^2-Jd^2),\\
 4h^2(4Y^3-a^3)&=3a(L^2-4KJc^2),\\
 b=e-d,\quad c=e+d,\qquad L&=hb+(K+J)c .
\end{aligned}                                                       \tag{4}
$$
Here $abc\ne0$ and $4Y^3\ne a^3$ for $n\ne0$, the latter since
four is not a rational cube. The product gives $|a|,|d|,|e|\le
|4hn|$ and the second equation in (3) gives $|Y|\le|4hn|$ as
well. Thus this restricted problem has a finite test at each level.

We prove the following count for (3), uniformly in $K,J$.
$$
          \#\{0<|n|\le X:\text{(3) holds}\}
            \ll_\epsilon S^3(SX)^{9/19+\epsilon}.                   \tag{5}
$$
Then multiply $P'$ in (1) by $q$ and $P$ by $p$. Use
$K=27q^3,\ J=p^3$, and replace $n$ by $p^3 n$ in (3).
Now $S\le27H^3$ and the new level has absolute value at most
$H^3 X$. Summing over $O(H^2)$ choices proves (2).

[Dec28GRRay.lean](Dec28GRRay.lean) checks the exact algebra,
the finite test, the scaling implication and the assertion at
scalar three. The axiom checks give only propext, Classical.choice
and Quot.sound. The counting proof below is on paper.

## Three elementary counting estimates

Throughout, let $T=2SX$. Write $\ll_*$ to allow a factor
$C_\epsilon T^\epsilon$ for every $\epsilon>0$. All integers used
in the estimates have size $T^{O(1)}$. The same convention for a
rational coefficient bounds its numerator and denominator.
We use the divisor bound $\tau(m)\ll_*1$ for nonzero such integers.
For example $j+1\le p^{\delta j}$ for all sufficiently large
primes, and each of the finitely many other primes costs only
a constant using $\sup_j(j+1)p^{-\delta j}<\infty$.

**Quadratic norms.** The number of solutions to $x^2-Dy^2=N$
is $\ll_*1$ with nonzero integer $D,N$. The same follows for
rational $D,N$ by clearing denominators by a square. To see the
integer statement, absorb a square into $y$ so $D$ is squarefree,
then remove the common divisor of $x,y$. Its square divides $N$.
For the resulting primitive equation, $y$ is invertible modulo
$|N|$, and $x/y$ is a square root of $D$ there. Use one residue
class for modulus one. The number of such roots is $\ll_*1$.
Indeed at each prime power a unit has at most four square roots
by factoring a difference of squares. A prime dividing the squarefree
$D$ gives one root at exponent one and none at higher exponents.

For each fixed residue the quotient of any two elements $x+y\sqrt D$
of that class is an integral norm-one unit in $\mathbb Z[\sqrt D]$.
This follows by multiplying by the conjugate and using the residue
twice. For $D<0$ there are boundedly many such units. For $D=1$
use the two factors of $N$ directly. For $D>1$, an absolute value
greater than one of a norm-one unit is at least two, since its sum
with its reciprocal is an even integer greater than two. Both
embeddings are bounded by $T^{O(1)}$, and their product in absolute
value is at least one. Only $O(\log T)$ distinct absolute values
can occur, each with at most two signs.

**Cubics over an interval.** Suppose $y^3=f(t)$ with $f$ a separable
quadratic over $\mathbb Q$. In an integer interval of length $B_0$
for $t$, with the preceding polynomial size bounds on coefficients
and coordinates, the number of points is
$\ll_* (1+B_0)^{1/3}$. Here is a determinant proof of the uniformity.
Translate the interval by an integer and set $H_0=2+B_0$.
Take the $n_0=3r$ monomials $t^i y^j$ for $0\le i<r,\ 0\le j\le2$,
with $r$ a large constant. On any $n_0$ points their determinant
has absolute value at most
$$
       n_0!\,H_0^{3r(r-1)/2}\,T^{O(r)}.
$$
Let $G\ne0$ be the product of 3, a common denominator and the
nonzero leading coefficient and discriminant of the cleared
quadratic. Choose an integer $M$ coprime to $G$ with $M^{n_0(n_0-1)/2}$
larger than this determinant bound and $M\ll_* H_0^{1/3}$.
Indeed the exponent of $H_0$ required is $(r-1)/(3r-1)<1/3$
and that of $T$ tends to zero. For every fixed $\delta>0$ an
interval of $O_\delta(T^\delta)$ consecutive integers contains
an integer coprime to $G$. Inclusion-exclusion counts such integers
in an interval of length $V$ by $V\varphi(|G|)/|G|+O(\tau(|G|))$
and $|G|/\varphi(|G|)\le\tau(|G|)$.

There are $\ll_* M$ classes of points modulo $M$. At each
$p^k\parallel M$ there are at most $3p$ classes modulo $p$,
all smooth, with $p^{k-1}$ lifts per class. On points in any one
class modulo $M$, the determinant is divisible by
$M^{n_0(n_0-1)/2}$. For each $p^k$ expand each monomial at a
point in the class as an integral power series in the change of
one of the coordinates. This is possible since one partial derivative
is a unit at $p$. Explicitly, solve the equation successively for
the coefficients of the dependent coordinate by dividing by that
unit. A truncation at order $m-1$ agrees with the dependent coordinate
modulo $p^{km}$ for changes divisible by $p^k$, by the unit
difference quotient in the dependent coordinate. In the determinant
expansion, the surviving powers have distinct exponents and hence
sum at least $n_0(n_0-1)/2$. This proves the divisibility.

Thus the determinant vanishes. On each class there is a nonzero
polynomial relation of the indicated degrees, also when there are
fewer than $n_0$ points. The relation does not vanish identically
on the cubic since $f$ is not a cube in $\mathbb Q(t)$. Indeed
for $P_0+P_1 y+P_2 y^2$ the nonzero norm
$P_0^3+fP_1^3+f^2P_2^3-3fP_0P_1P_2$ has degree $O(r)$.
This gives $O(r)$ points per class, proving the assertion.

**Near squares.** For integers $z\asymp Z>0$, suppose
$F(z)=\lambda z^{3/2}\asymp N$ with $\lambda>0$ and
$1\ll Z\ll N$. The number of these integers for which $F(z)$
lies within $\delta$ of an integer is
$$
             \ll_* (NZ)^{1/3}+\delta Z^{5/3} N^{-1/3}.             \tag{6}
$$
The trivial bound suffices for $Z^2\le N$. Otherwise take
$H_1=\lfloor (Z^2/N)^{1/3}\rfloor$. Consecutive hits separated
by more than $H_1$ cost $O(1+Z/H_1)$. For each smaller gap
$j\ge1$, the difference $F(z+j)-F(z)$ has positive derivative
of size $jN/Z^2$ and ranges over an interval of length $O(jN/Z)$.
For it to be within $2\delta$ of an integer there are at most
$$
             O\big((1+jN/Z)(1+\delta Z^2/(jN))\big)
$$
possible $z$. One may assume $\delta\le1$ since larger values
give (6) trivially. Summing over $j\le H_1$ proves (6).

## The boxes

Order $|b|\ge|c|$ by changing the sign of $d$ if necessary.
Use dyadic ranges
$$
 |a|\asymp A,\qquad |b|\asymp B,\qquad |c|\asymp C,\quad
          1\le C\le B,\qquad ABC\ll T.
$$
Write $|a|=s t^2 u^3$, with $s,t$ squarefree and coprime, and
use further dyadic ranges $s\asymp S_0,\ t\asymp T_0,\ u\asymp U_0$.
Put
$$
 D=stu\asymp D_0=S_0T_0U_0,\qquad
 M=D^3/|a|=s^2t,\qquad D_0\ll A,\qquad D_0^2\ll A S_0 .
$$
There are $O(D_0)$ choices of $a$. By (4), $a\mid4hY^3$.
Comparing prime powers gives $D\mid4hY$, since the exponent of a
prime in $D$ is the ceiling of one third its exponent in $a$.

Set $Z=4hY/D$. By (4) again,
$$
        0<|4Z^3-(4ha/D)^3|\ll S^3 AB^2/D_0^3 .
$$
This difference is an integer, so the right side is bounded below
by a positive constant. The possible integers $Z$ number
$O(S A^{1/3} B^{2/3}/D_0)$, by $|v-w|^3\le4|v^3-w^3|$.
For fixed $a,Y$ use the quadratic norm count on
$Ke^2-Jd^2=h(4Y^3-a^3)/(3a)\ne0$. This gives a first bound on
the number of rows in the box,
$$
                  \ll_* S A^{1/3}B^{2/3}.                        \tag{7}
$$
For a second bound, fix the sign of $a$ and fix $t,u,c$.
Now $a/D=\pm tu^2$ is independent of $s$. Thus the same bound
for the number of $Z$ holds while varying $s$. For each such $Z$
the quotient $Y/a$ is fixed, and the last equation in (4) gives
$$
          L^2-\frac{4h^2}{3}\big(4(Y/a)^3-1\big)a^2=4KJc^2 .
$$
Both the quadratic coefficient and the right side are nonzero.
The norm count determines $L,a$ up to $\ll_*1$ choices, hence
also $b$. This gives
$$
                  \ll_* S C A^{1/3}B^{2/3}/S_0.                  \tag{8}
$$

## Using a congruence inside a cubic

For fixed $a,c$ the equation in $b,Y$ is
$$
       3aL^2=16h^2Y^3+4a(3KJc^2-h^2a^2).                         \tag{9}
$$
First remove $3KJc^2=h^2a^2$. There are at most two such $c$
for each $a$, and $C\gg A/S$. In this case $L^2$ is a fixed
nonzero rational times $Y^3$, so there are $O((SB)^{1/3})$
possibilities for $L$ including zero. Indeed the prime valuations
of a nonzero $L$ are prescribed modulo three. This contributes
$O(A(SB)^{1/3})\ll S(ABC)^{4/9}$ using $C\le B$.

For all remaining $a,c$, the right expression for $Y^3$ in (9)
is a separable quadratic in $b$. Substitution for $Y$ gives
$$
             M\mid12h(L^2-4KJc^2)
$$
since $M\mid a^2$. Put $M'=M/\gcd(M,12h)$. The number of
possible classes of $b$ modulo $M'$ is
$\ll_* S^2\gcd(c,M')$. To see this, the number of square roots
of $w$ modulo $p^j$ is at most $4\sqrt{\gcd(w,p^j)}$.
If $p^j\mid w$ this is immediate. Otherwise remove the even
valuation of $w$ and count unit square roots. Apply this to
$w=4KJc^2$, then use that solving the linear congruence for $b$
costs at most $|h|$. Summing $\gcd(c,M')$ over nonzero $|c|\ll C$
costs $\ll_* C$ by summing over divisors.

Within each class use the cubic estimate on the new integer
parameter of length $O(1+B/M')\ll S(1+B/M)$. After summing, the
number of remaining rows is
$$
               \ll_* S^3 C\big(D_0 + A^{1/3}B^{1/3}\big),         \tag{10}
$$
since $D_0/(S_0^2 T_0)^{1/3}\asymp A^{1/3}$. Combine (8) and
(10) using
$$
 \min(D_0,A^{1/3}B^{2/3}/S_0)\ll A^{4/9}B^{2/9},
$$
which follows by raising the first argument to power $2/3$ and the
second to $1/3$. If $A>B$, interpolate this result with (7) in
proportions $1/3$ and $2/3$, respectively. This gives
$\ll_* S^3 C^{1/3} A^{10/27} B^{14/27}
\ll_* S^3 (ABC)^{4/9}$. If $A\le B$, we retain the two bounds
$$
                 \ll_* S^3\min(U,V),\quad
 U=A^{1/3}B^{2/3},\qquad V=C A^{1/3} B^{1/3}.                       \tag{11}
$$

## A third bound for the unbalanced boxes

For $A\le B$ set
$$
 W_1=A^{7/9} B^{5/9},\qquad W_2=A^{7/3}B^{-2/9},\qquad
 W_3=C^2 A^{1/3} B^{-2/9}.
$$
We claim a bound $\ll_* S^3(W_1+W_2+W_3)$. If $B\ll S(A+C)$
then $S^2(W_2+W_3)\gg U$ and (7) suffices. Otherwise assume
$B$ exceeds a sufficiently large absolute constant times $S(A+C)$.
Then $|L|\asymp |h|B$ and (9) gives
$\operatorname{sgn}(Y)=\operatorname{sgn}(a)$ and
$|Y|\asymp A^{1/3}B^{2/3}$. For fixed $a$, put
$$
      z=|4hY|/D\asymp Z_0=|h|A^{1/3}B^{2/3}/D_0,\quad
      N=|h|B,\quad
      F(z)=\sqrt{16h^2 |Y|^3/(3|a|)} .
$$
Here $F(z)$ has the shape in (6), $Z_0\ll N$ and $F(z)\asymp N$.
The distance from $F(z)$ to the integer $|L|$ is
$O(S^2(A^2+C^2)/N)$ by (9). Each $z$ gives $\ll_*1$ possibilities
by the first norm count. Apply (6) and sum over $a$. The two terms
are bounded, up to the allowed losses, by
$$
 |h|^{2/3}A^{1/9}B^{5/9}D_0^{2/3},\qquad
 S^2|h|^{1/3}(A^2+C^2)A^{5/9} B^{-2/9}D_0^{-2/3}.
$$
Using $A^{1/3}\ll D_0\ll A$ proves the claim.

Finally bound $\min(U,V,W_i)$ by the following weighted products.
$$
\begin{aligned}
 U^{4/19}V^{9/19}W_1^{6/19}&=(ABC)^{9/19},\\
 U^{23/48}V^{22/48}W_2^{3/48}&=(ABC)^{11/24},\\
 U^{10/13}W_3^{3/13}&\le(ABC)^{6/13}.
\end{aligned}
$$
All exponents on the right are at most $9/19$. This deals with the
sum of the three $W_i$ by summing the three minima. Each row gives
one $n$ and the dyadic subdivisions cost only logarithmic factors.
This proves (5) and hence (2).
