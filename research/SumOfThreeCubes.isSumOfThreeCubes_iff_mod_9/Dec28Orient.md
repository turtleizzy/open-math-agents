# Prescribing both coordinates of a norm representation

Let $Q(x,z)=x^2-xz+z^2$. Take a nonzero integer $n$ with residue
other than four or five modulo nine. Call a positive integer
[eligible above $P$](Dec27TransferGood.lean) if each prime $p$
dividing it exceeds $P$, is one modulo three, does not divide $n$,
and admits a cube root of $n$ modulo $p$. This condition is invariant
under changing the sign of $n$.

## A simultaneous theorem

There is a sign $s$ such that for every positive modulus $M$ and
cutoff $P\ge0$, one can choose $d>0$ and $R\ge P$ as follows.

* Let $m$ be any eligible integer above $R$. There is a positive
  multiple $J$ of $m$.
* For every $j,T\ge1$ there are arbitrarily large positive $Y$ with
  $Y^3-sn=dH$, where $H>0$, $\gcd(d,H)=1$, and $dH$ is eligible above
  $P$. Moreover $H=Jw$ with $\gcd(m,w)=1$.
* For this **one** $H$, take any $a,c$ with $\gcd(m,a+c)=1$ and
  $Q(a,c)\equiv H\bmod m^j$. For any $u,v\in\mathbb Z$ there exist
  coprime integers $X,Z$ with

$$
\begin{aligned}
 Q(X,Z)&=H,\qquad X+Z\equiv d\pmod M,\\
 (X,Z)&\equiv(a,c)\pmod {m^j},\\
 3T^2(uX+vZ)^2&\le H(u^2+uv+v^2).
\end{aligned}
$$

[Lean theorem simultaneous_pairs](Dec28OrientAll.lean) uses $j=k+1$.
This strengthens the [theorem on $X+Z$](Dec27TransferSimultaneous.md).
In particular the valuations of $H$ at the primes of $m$ are fixed
before the precision is chosen.

## How the two coordinates are recovered

Use $C=X+\omega Z$ and $D=a+\omega c$ in the Eisenstein integers.
Write $S=X+Z$ and $A=a+c$. Suppose we have prescribed
$S\equiv A\bmod m^j$. The norm condition leaves an ambiguity between
the two roots modulo each prime of $m$. To select a root, require
[$C\bar D=0$ modulo $p$](Dec28OrientAlign.lean) for all $p\mid m$.
In particular $aZ-cX\equiv0\bmod p$. Since $A$ is a unit this gives
$X\equiv a\bmod p$. We have $a\ne c\bmod p$ because otherwise
$Q(a,c)\equiv0\bmod p$ would force $a=c=0\bmod p$. Now

$$
 3(X-c)(X-a)=Q(X,Z)-Q(a,c)-(S-A)(S+A-3X).
$$

Since $3(X-c)$ is a unit modulo $m$, the right-hand side being zero
modulo $m^j$ gives the required congruences for both coordinates.
[Lean proof](Dec28OrientRecover.lean)

## Building the simultaneous choices

Work first at an auxiliary modulus $M'$ divisible by $M$ and a
multiple $q$ of $m$ supported on eligible primes. In the construction
$M'$ is coprime to $q$. We can choose a primitive Eisenstein element
of norm $q$, selecting its orientation at each prime of $q$.
When $p$ divides $Q(a,c)$, select a factor whose product with
$\bar D$ vanishes modulo $p$. This choice survives multiplication by
any further factor. [Prime powers and products](Dec28OrientPrimitive.lean)

Take $E=((M')^2)!$. Every such element raised to $E$ equals one
modulo $M'$, by [repetition and cancellation](Dec28OrientPeriod.lean)
among the powers. Hence we can change the orientation of the factor
of norm $q^E$ while preserving the congruences modulo $M'$.
[Exchange](Dec28OrientFactor.lean)

A separate factor, coprime in norm to this one, controls the sum and
the real direction. After choosing the orientation, apply the
[sum construction](Dec27TransferAimSupply.lean) on this second
factor. The first choice still holds. The remaining factors supplied
by the [residual construction](Dec28OrientSupply.lean) have norm
coprime to $q$. This gives the same $Y,H$ for every requested
orientation, unit sum and direction.
[Combined choices](Dec28OrientFan.lean)

The possible cofactors $d$ lie in a fixed finite set. At each $q$
take a cofactor that works for unbounded precisions and heights. One
of the cofactors must work for a multiple of every $m$. Otherwise
choose one excluded $m$ per cofactor and take their product, a
contradiction. This [selects $d$](Dec28OrientChoose.lean) before $m$.
Lift unit sums from $m^j$ to $q^j$ and restrict the chosen orientation
to $m$ to finish. [Restriction](Dec28OrientHit.lean) ·
[Coordinate statement](Dec28OrientPairs.lean)

## Application to the three quadratic divisors

For $j=1$ split $m=abc$ into pairwise coprime positive factors, after
choosing $Y,H$. We may prescribe $X+Z\bmod a$, $X\bmod b$ and
$Z\bmod c$ independently as units. Indeed, start with a primitive
pair of norm $m$. Both coordinates and their sum are units modulo
$m$, since a common prime divisor of the norm and a coordinate or
the sum would divide both coordinates or be three. Multiply the pair
by a unit selected by the Chinese remainder theorem.
[Scaling](Dec28OrientThree.lean) · [Lifting](Dec28OrientClasses.lean)

Take $t\ge1$, $T=20t$, $u=v=1$ and $Y$ sufficiently large to have
$400t^2d^2\le H$. Prescribe
$$
  X+Z\equiv d\bmod a,\qquad X\equiv-Y\bmod b,\qquad Z\equiv-Y\bmod c.
$$
For $B=Q(-Z,Y)$ and $C=Q(-X,Y)$ this gives
$$
 \begin{aligned}
 b&\mid B,\quad b\mid(-X)^3-sn,\quad \gcd(b,C)=1,\\
 c&\mid C,\quad c\mid(-Z)^3-sn,\quad \gcd(c,B)=1 .
 \end{aligned}
$$
For example $B\equiv Q(X,Z)\bmod b$, while $C\equiv Y^2\bmod b$.
These conclusions hold together with $X+Z\equiv d\bmod M$.
[Lean proof](Dec28TriShares.lean)

The [three quadratic divisors](Dec28Tri.md) $H,B,C$ have no common
prime, since $\gcd(X,Z)=1$. Thus $\gcd(H,B)\gcd(H,C)\mid H$. If
necessary interchange $X,Z$ and $b,c$ together so that
$g=\gcd(H,B)\le\sqrt H$.
[Choice of test](Dec28TriLight.lean) · [Supply](Dec28TriSupply.lean)

For every integer $w$ with $1\le|w|\le t$, **one test is exact** on
these rows.
$$
  B\mid w\big((-X)^3-sn\big)
  \quad\Longleftrightarrow\quad
  n=(-sX)^3+(-sZ)^3+(sY)^3.
$$
Indeed put $E=d-X-Z$. Then
$(-X)^3+(-Z)^3+Y^3-sn=EH$ and $B\mid(-Z)^3+Y^3$.
The test implies $B\mid wEH$ and hence $B\mid wEg$.
The [direction estimates](Dec28TriClose.lean) give
$|wE|\le\sqrt H/10$ and $B\ge H/8$. Thus $|wEg|<B$ and $E=0$.
The converse follows from the same two-cube divisibility.
[Lean proof at level $sn$](Dec28TriCandidate.lean)

Only a prescribed part of the test is automatic. For example, taking
$b,c$ both large ensures a large divisor passes whichever order is
chosen. We have no estimate making this sufficient for the whole of
$B$. With $d$ fixed, equality would require
$4(Y^3-sn)=d^3+3d(X-Z)^2$, a further integral equation. The
existence of arbitrarily large candidates makes no claim of
arbitrarily large exact triples, or even one exact triple.
