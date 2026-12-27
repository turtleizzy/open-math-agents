# A ruled quadric gives two-thirds power bounds at every admissible residue

Fix $M>0$ and $n\not\equiv\pm4\bmod9$. For arbitrarily large positive $H$
there are integral triples $(x,y,z)$ whose level $m=x^3+y^3+z^3$
satisfies
$$
         m\equiv n\pmod M,\quad m\ge H,\qquad
                     |m|^3\le G(x+y)^2 .
$$
The same holds with $m<-H$. The constant $G$ and the individual
coordinate classes modulo $M$ are common to all $H$ and both signs.
All three coordinates and all three pair sums are comparable in absolute
value to $s=x+y\ge H$.

This improves the exponent $5/6$ of [the previous crossing](Dec26GUNear.md)
to $2/3$ when the residue of the level is prescribed. The earlier result
also allows arbitrary prescribed triples of residue classes. Here the
construction chooses the coordinate classes.

The precise statement is
[Line.all_moduli](Dec27CRNear.lean) in namespace
`ThreeCubesResearch.CubicReturn`. With $a\ge10$, $u,r>0$ obtained from
[Line.seed](Dec27CRSeed.lean) and $C=(a^6-1)u^2$, it gives
$$
 \begin{aligned}
 G&=(4+560M)^3 C^2,\\
 H&\le w\le s,\qquad z=w-a^2s,\qquad
 4a^2s\le x-y\le 2a^3 s,\\
 4m&=4w^3-Cs,\\
 2x&\equiv u+2ar-a^3u,\quad 2y\equiv u-2ar+a^3u,\quad
 z\equiv r-a^2u\pmod{20M}.
 \end{aligned}
$$
In particular $x\ge 2a^2s$, $y\le (1-2a^2)s$ and
$-a^2s\le z\le (1-a^2)s$, proving the comparability assertion
together with the upper bound on $x-y$.

## Choosing a line

Write $d=x-y$, $A=4a^6-1$ and
$$
 Q=3d^2-As^2+12a^4sw-12a^2w^2 .
$$
The [basic identities](Dec27CRLine.lean) give $4m=4w^3+sQ$.
For odd $a$ the line $s=u,\ d=2aw-a^3u$ belongs to $Q=-C$
and gives integral coordinates at all integer $w$.
At $w=r$ its level satisfies $4m=4r^3-(a^6-1)u^3$.

**A finite field observation.** Every element of every prime field is a
cube plus twice a cube. When two is a nonzero cube, use
[the two-cube theorem](Dec26MAHallSum.lean), whose exceptional prime
seven has two a noncube. At two and three cubing is the identity.
When two is a noncube the three classes of nonzero elements are cubes
and $2,4$ times cubes. It suffices to represent four. Suppose it has
no such representation. If $v-2,v$ are cubes, so is $v+2$. Indeed,
if $v+2=2b^3$, then $4=2b^3-(v-2)$ works. If $v+2=4b^3$ and
$b\ne0$, then $4=(v+2)/b^3$ works. Starting with $-1,1$ proves
that every odd integer reduces to a cube, which would make the
residue two a cube in this odd prime field. [Lean proof](Dec27CRWeight.lean)

**Lifting.** At a prime $p\ge5$ and $n$ a unit, set $a=0$ locally
and solve $4r^3+u^3=4n$ by the observation with $u=2b$.
One of the two partial derivatives is nonzero. When $p\mid n$ and
$p=5$, the pair $r=u=1$ works modulo five and lifts in the same way.
At other primes $p\ge5$ with $p\mid n$, take $r=0,u=1$ and lift
$a^6=1-4n$ from $a=1$.

At three, if $9\mid n$, use the same sixth power with $a=1+3j$,
dividing the equation by nine. Otherwise, set $a=0$ and choose
$r,u\in\{0,\pm1\}$ with $4r^3+u^3\equiv4n\bmod9$.
Lift a unit among these two variables. At two take $r\equiv n\bmod2$,
$u=1$ and $a^6=1+4(r^3-n)$. Its right side is one modulo eight.
Use $a=1+4j$ and divide the equation by eight.

The [integer lifting lemma](Dec27CRLift.lean) and
[local solutions](Dec27CRLocal.lean) supply the required prime powers.
[Chinese remaindering](Dec27CRSeed.lean) gives
$20M\mid 4(r^3-n)-(a^6-1)u^3$ with odd $a$ divisible by five.
The latter condition keeps $3A$ nonsquare.

## Crossing the threshold

At fixed $w$, the quadratic form can be written
$$
   (As-6a^4w)^2-3A d^2=-A Q-12a^2(a^6-1)w^2.
$$
Take positive $k,v$ divisible by $20M$ with
$P=1+Ak,\ P^2-3Av^2=1$. Multiplication by the corresponding unit
sends the original line into
$$
 s=cu+jw,\quad
 c=P-3a^3v>0,\quad j=6a(v-a^3 k)\ge k .
$$
[Large solutions](CubicGapPell.lean) permit arbitrarily large $k$.
The [transformed line](Dec27CRFire.lean) retains the level and
coordinate congruences for $w\equiv r\bmod20M$.

Fix $H>0$ and start sufficiently far along that positive progression,
then choose $k$ large enough that $4w^3-C(cu+jw)<-4H$ at the start.
The cubic tends to positive infinity. At a first crossing of either
threshold $\pm4H$, with consecutive arguments $w,w+20M$, the increase
is at most $560M w^2$ since the linear term decreases. Before the
crossing $w^3\le Cs$, by taking the start at least $2H$. Consequently
the lower and upper neighboring levels satisfy the claimed bound.
Take the lower neighbor at $-4H$ and the upper one at $4H$.
[Crossing inequalities](Dec27CRCross.lean) · [Final bounds](Dec27CRNear.lean)

An exact return to $n$ would need equality at a progression point.
The estimate has a constant depending on the modulus. Increasing the
modulus in this construction does not force that equality.
