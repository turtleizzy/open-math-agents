# Integral planes with controlled coefficient primes

For each signed target $n$ and each $j\in\mathbb Z$ put
\[
 T=n(798j)^3,\quad a=2268T,\quad b=114^3T^2-1.
\]
In particular $a,b$ are coprime, $a$ is even and $b$ is odd. The
following plane gives an integral binary cubic in the parameters $c,d$.
\[
\begin{aligned}
 X&=ad-cb^2,&Y&=-ad-cb^2,&Z&=bd+ca^2,\\
 m&=bd-ca^2,&X^3+Y^3+Z^3&=m^3+2(a^6-b^6)c^3 .
\end{aligned}
\]
The [identity](Dec28SixBase.lean) is valid for arbitrary integers
$a,b$. For the chosen parameters it gives the [plane](Dec28SixPlane.lean) above and a
[primitive triple](Dec28SixPrimitive.lean) when $c,d$ are coprime.
Conversely any common divisor of the inputs divides the triple.

**Theorem.** Fix $n$ and $j$. For every $M>0$ and every $H$ one can
choose coprime integers $c,d>H$ with $X^3+Y^3+Z^3\equiv n\bmod M$
if and only if all three conditions hold.

* $n\not\equiv4,5\bmod9$.
* $4\nmid n$ and $9\nmid n$.
* At each prime $p\ge5$ dividing $n$, the number $2$ is a cube modulo $p$.

The criterion is independent of $j$. In particular it holds for
$3p$ with any prime $p>3$ that is $2\bmod3$, by bijectivity of
cubing on the nonzero residues. The plane misses primitive
representations of $21$ for every $j$, since two is a noncube
modulo seven. The two extra conditions are specific to this family.
[Lean statement and proof](Dec28SixClosure.lean), theorem
`ThreeCubesResearch.Sixth.covers_iff`.

The plane keeps the same coefficients for every modulus. An exact
integer point on one of these planes would be enough at that level.
No passage from congruences to an exact point is proved.

## Why the new prime divisors work

A necessary condition for an exact point is that $n$ be a cube modulo
$a^6-b^6$. The relation $m=bd-ca^2$ gives the additional requirement
$n\equiv(ca^2)^3\bmod b$ by the [same identity](Dec28SixBase.lean).
The substitution for $a,b$ makes $n$ a unit cube at every prime
dividing $W=b(a^6-b^6)$, for arbitrary $n,j$. More generally $n$ is
a cube modulo any positive integer supported on those primes.
[Prime divisors](Dec28SixRow.lean) · [Prime powers and CRT](Dec28SixLift.lean)

Here is the construction of the quadratic used in the proof. Over a
field write $H_r(u)=u^3-3ru$. If $v^2-H_r(u)v+r^3=0$ then $v$ is a
cube. Indeed
\[
 (v+ru)^3-(u^2-r)^3v=(v^2-H_r(u)v+r^3)(v+u^3).
\]
If $u^2=r$ then $v=(-u)^3$ by the quadratic itself. For $r=-114$ one
has
\[
 H_r(6)=2268,\qquad H_r(12+18w)=2268w\quad(w^2+w+1=0).
\]
Oddness extends this to every $w$ with $w^6=1$.
[Trace calculation](Dec28SixTrace.lean)

Take $p\mid W$. The identity $b+1=331955736336\,n j^3 a$ implies
$p\nmid a$, so all of $114,798,j,n$ are units. If $p\mid b$ then
$T=(114T)^3$ in the residue field. Otherwise $w=b/a$ satisfies
$w^6=1$ there, and $v=114^3T$ satisfies the quadratic above.
In either case $T$ is a cube, hence so is $n$.
[Field calculation](Dec28SixField.lean)

## The remaining conditions

At $p\mid b$ set $d=0$. The form is $(a^6-2b^6)c^3$, with both
coefficient and target nonzero cubes modulo $p$. At $p\mid a^6-b^6$
take $c=0$. Both cases lift by a simple root.
[Moving primes](Dec28SixMarked.lean)

When $p\nmid b$, one may choose $m,c$ freely modulo any power of $p$
and recover $d$. Modulo any divisor of $252n$ the form is
$m^3-2c^3$. The [necessity proof](Dec28SixNecessary.lean) checks the
small moduli and recovers a cube root $m/c$ of two at primes dividing
$n$. There $c$ is a unit for any primitive local solution, since
$b\equiv-1\bmod p$. For sufficiency at such primes above three take
$c=1$ and lift the root in $m$. At two one can remove one factor of
two if needed. At three the starting residues modulo nine lift in
the unit variable $c$. For other primes use a smooth solution of the
binary equation over the residue field, with direct finite checks at
five and seven.
[Axis residues](Dec28SixAxis.lean) · [Target primes](Dec28SixTarget.lean) ·
[Two](Dec28SixTwo.lean) · [Three](Dec28SixThree.lean) ·
[Ordinary primes](Dec28SixOrdinary.lean)

Finally [combine by CRT](Dec28SixClasses.lean). Take $c$ large and
positive in its class. Then choose $d$ large in its class avoiding
all primes of $c$ outside $M$. At primes of $M$ the local construction
already excludes a common prime. [Coprime inputs](Dec28SixPair.lean)
