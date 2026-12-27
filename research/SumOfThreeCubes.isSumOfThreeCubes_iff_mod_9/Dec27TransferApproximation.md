# Primitive approximation on the three-cube surface

For every nonzero integer $n$ outside $4,5\bmod9$ one can choose
$\sigma=\pm1$ so that the following holds for **every** prime cutoff
$P$ and positive modulus $M$. There exists a fixed positive integer $d$
such that for all $T\ge1$ and $L$ there are integers $Y>L,X,Z$ with
$$
\begin{aligned}
 Y^3-\sigma n &= dN,\quad N=X^2-XZ+Z^2,\\
 X+Z &\equiv d\pmod M,\qquad T^2(X+Z-d)^2\le N,\\
 \gcd(X,Z)&=1,\qquad \gcd(d,N)=1 .
\end{aligned}
$$
Every prime of $Y^3-\sigma n$ is greater than $P$ and is one modulo
three. See [primitive_approximation](Dec27TransferApproximation.lean)
for the full statement in Lean, in the namespace `ThreeCubesResearch.ResidualTransfer`.

This strengthens [the modular transfer](Dec27Transfer.md). The crucial
order is that $d$ is chosen **before** the height and accuracy. For the
signed triple $(\sigma Y,-\sigma X,-\sigma Z)$ the [exact error](Dec27Transfer.lean)
is $\sigma (X+Z-d)N$. Divisibility by $MN$ and an upper bound of
$N^{3/2}/T$ would force it to vanish if $N<M^2 T^2$. There is no such
upper bound on $N$ in this proof.

## A finite supply with disjoint prime factors

Write $b=\sigma n$, $C=X+\omega Z$, $\ell(C)=X+Z$. As in the modular
transfer, a positive integer is good above $Q$ if all of its prime
divisors exceed $Q$, split, do not divide $b$, and admit a cube root of
$b$. Call an Eisenstein integer primitive here when it is coprime to
its conjugate. This implies coprimality of its two coordinates.

First enlarge $M$ as in the modular proof to include 2. A class
modulo $M$ is abundant if it contains a primitive representative with
norm good above *every* threshold, allowing a new representative for
each threshold. Abundant classes are closed under multiplication.
Indeed the second representative can avoid all prime divisors of the
first norm, so their product remains primitive.

There is a single threshold above which every good-norm element has
abundant class. For each nonabundant class choose a bound precluding
primitive representatives of that kind and take the maximum of those
finitely many bounds. Every element of good prime norm beyond this
maximum is already primitive. Every element of good norm factors into
such elements times a unit, by [prime extraction](Dec27TransferPrimitiveNorm.lean).
Apply multiplicativity. This is the [stabilization step](Dec27TransferStable.lean).

Use a larger cutoff $Q$ and a multiple of $M$ with prime support
exactly the primes up to $Q$ for the local lifting. Retain the original
modulus $M$ for the corrections. For every abundant class pick one
primitive representative $U$ good above $Q$, with the norms pairwise
coprime, using successively increasing thresholds. Write $K$ for their
product of norms. See [the reserve](Dec27TransferReserve.lean).

Choose any primitive $B$ with good norm above $Q$ coprime to $K$.
The [strengthened split specialization](Dec27CRSharp.lean) supplies
arbitrarily large $Y$ for which
$$
 Y^3-b=K N(B) W,\qquad W\equiv1\pmod{K N(B)}
$$
with good residual, including the required local conditions at the
primes of $b$, at 3 and at 7. Choose $V$ of norm $W$ primitive, possible
by using one conjugate for each whole prime power. Correct $BV$ modulo
$M$ with the chosen $U$ as in the [earlier argument](Dec27Transfer.md).
Then $d=K/N(U)$ and $C=BVU$ satisfy the modular statement, and all four
numbers $d,N(B),N(V),N(U)$ are pairwise coprime.
Consequently [primitivity and coprimality](Dec27TransferClean.lean)
hold simultaneously. The choice of $K$ is independent of $B$.

## A path with small steps

The [simpler rotation proof](Dec27TransferNear.lean) uses repeated
copies of the same factor. Conjugating some of the copies can introduce
a common divisor of the coordinates, since $V\bar V=N(V)$. Instead,
build $B$ from mutually coprime factors and switch each one just once.
Fix $c=8T+1$. The factors have the form $H=u+v\omega$, with
$$
 H\equiv1\pmod M,\qquad v>0,\qquad cv\le u\le3cv.
$$
They can have good norms above any threshold. First choose a
[primitive factor](Dec27TransferNarrow.lean) with $u/v$ sufficiently
large, from the cubic difference construction. The resultant that
excluded inert primes there also excludes every prime common to the
two coordinates. Repeated squaring replaces the ratio $x=u/v$ by
$(x^2-1)/(2x-1)$. For $x>3c$ this is at least $c$ and at most $2x/3$.
Thus [a suitable power](Dec27TransferSector.lean) works. Its
primitivity follows from that of the original factor.

For each conjugation $C=HA\to C'=\bar H A$, let $a=\ell(C)$,
$g=X-Z$, and use primes on these variables for the new point. The
norm $N$ stays fixed. We have
$$
 T^2(a'-a)^2\le N,\qquad (2u-v)(g'-g)=v(a+a').
$$
The inequality follows from $\ell(E)^2\le4N(E)$ and
$12T^2 v^2\le N(H)$. Both the congruence and the coprimalities persist.

Take more than $24cT$ steps. If every $|a|$ exceeded $\sqrt{N}/T$,
all signs would be the same by the first inequality. Negating the
sequence if needed, take them positive and write $m$ for their minimum.
Each step would give $6c(g'-g)\ge m$. But every $|g|\le 2\sqrt{N}<2Tm$,
so the total increase cannot reach $4Tm$. This [finite argument](Dec27TransferPathNear.lean)
yields $T^2 a^2\le N$ at some point.

There are only finitely many choices for $d\mid K$. By requiring
both the tolerance parameter and the lower height bound to increase,
[one fixed choice](Dec27TransferCleanNear.lean) works at arbitrarily
high accuracy and height. Finally $a$ is odd by the congruence modulo
two, since $d$ is good. In particular $|a-d|\le(d+1)|a|$. Apply the
estimate at tolerance parameter $(d+1)T$ to conclude.
