# Prescribing the sum at a divisor of the norm

### What is proved

For each nonzero integer $n$ away from $4,5\bmod9$ there is a sign
$s$ with the following property. Fix a lower cutoff $P$ for primes
and any positive modulus $M$. There are a **fixed** $d>0$ and a
threshold $R\ge P$.

Choose any $m>0$ all of whose prime factors $p$ satisfy
$p>R$, $p\equiv1\bmod3$, $p\nmid sn$ and $x^3\equiv sn\bmod p$
for some $x$. This is the condition [Good](Dec27TransferGood.lean).
Choose integers $j,T\ge1$ and any lower bound $L$.
There are $Y>L$ and $H$ such that

$$
  Y^3-sn=dH,\qquad m\mid H,\qquad \gcd(d,H)=1.
$$

All prime factors of $dH$ are above $P$ and are one modulo three.
For **every** $t$ coprime to $m$ and **every** $u,v\in\mathbb Z$,
there are coprime integers $X,Z$ with

$$
\begin{aligned}
 X^2-XZ+Z^2 &= H,\\
 X+Z&\equiv d\pmod M,\qquad X+Z\equiv t\pmod{m^j},\\
 3T^2(uX+vZ)^2&\le H(u^2+uv+v^2).
\end{aligned}
$$

The [Lean theorem simultaneous_sums](Dec27TransferSimultaneous.lean)
uses $j=k+1$. A primitive representation of $H$ implies $H>0$. Only the
representative $X,Z$ depends on $t,u,v$.
With $m$ fixed in advance, [all_powers](Dec27TransferAllPowers.lean)
even allows $m$ coprime to $H/m$ and a prescribed primitive divisor
of norm $m$. The cofactor in this variant can depend on that choice.

### The missing equality

We can take $t=d$, since $m\mid H$ and $(d,H)=1$. Taking $u=v=1$
then gives $T^2(X+Z)^2\le H$. The [signed triple](Dec27Transfer.lean)
$(sY,-sX,-sZ)$ has deficit $sH(X+Z-d)$ from $n$. As $m$ is coprime
to $M$ by construction, the deficit is divisible by $H M m^j$.
The inequality $\sqrt H/T+d<Mm^j$ would force equality.
The simultaneous family faces the height obstruction below.

### A local rotation at an arbitrary norm divisor

Put $C=X+\omega Z$ in the Eisenstein ring, with $N(C)=H$ and
$\ell(C)=X+Z$. Suppose $m\mid H$ and $(m,3t)=1$. If $C$ is
primitive, $a=\ell(C)$ is prime to $m$. Take $U=aC+t\bar C$.
The [identities](Dec27TransferAxis.lean) are

$$
\begin{aligned}
 N(U)&=at(2X-Z)^2+(a-t)^2 H,\\
 \ell(C\bar U^2)-tN(U)&=H(a^2-t^2)(t+X-2Z).
\end{aligned}
$$

Here $N(U)$ is prime to $m$ since $(2X-Z)(2Z-X)=a^2-3H$.
Repeat with $C\bar U^2,tN(U)$. Each step gains a factor of $m$
in the sum error. Thus for each $j$ there is an [iterated multiplier](Dec27TransferPivot.lean)
$U$ of norm prime to $m$ satisfying
$\ell(C\bar U^2)\equiv t N(U)\pmod{m^j}$.

### An integral choice after fixing the norm

It is important that $\bar U/U$ can have a denominator.
We arrange to implement this rotation *modulo* $m^j$ by exchanging
integral factors of $C$ with their conjugates.

At each prime of $m$, [two cubic differences](Dec27CRField.lean)
give any desired residue. A further [cube of a unit](Dec27TransferUnitLift.lean)
gives all higher digits by lifting, as the derivative is invertible.
[Patch](Dec27TransferUnitPatch.lean) these local choices with the
identity at every other small prime. Then [lift](Dec27TransferUnitSupply.lean)
to a primitive representative of each unit class $U\bmod m^j$.
These representatives equal one modulo $M$, have good norm with
respect to $sn$, and can avoid any finite set of primes.

Use a product $V$ of such representatives with pairwise coprime norms
as one of the factors on the norm side in the [primitive transfer](Dec27TransferApproximation.md).
If $C=VA$ and we want the rotation $\bar U/U$, conjugate just the
factor representing $U$. The resulting [choice of $W$](Dec27TransferSwitch.lean)
has $N(W)=N(V)$, $W\equiv V\bmod M$ and $WU\equiv V\bar U\bmod m^j$.
Hence [the sum of $WA$](Dec27TransferOrient.lean) has the desired class.

We use separate factors for the [steps in angle](Dec27TransferAimSupply.lean)
that preserve both congruences. To approximate the direction given by
$u,v$ apply the angular argument to products with
$D=(2u+v)+(u-v)\omega$, using
$\ell(CD)=3(uX+vZ)$ and $N(D)=3(u^2+uv+v^2)$. Only the choice of
which factors to conjugate depends on the target and direction.

The [first construction](Dec27TransferSpectrum.lean) uses a fixed
finite reserve $K$ with $d\mid K$. It applies to any good $m$
coprime to $K$. Choose $R$ large enough to guarantee this. At each
$m$ one choice of $d$ works at all powers, accuracies and heights
by passing to an unbounded subsequence. One of these $d$ then
[works on multiples](Dec27TransferDirect.lean) of every requested $m$.
Otherwise each candidate has a counterexample and their product rules
out every candidate. Unit classes lift from divisors, so the result for
a multiple implies the [required result](Dec27TransferFuture.lean)
for $m$. This last step retains divisibility by $m$ and allows higher
exponents than those specified.

### A lower bound using three classes

Let $p>3$ be prime with $p\mid H$, $H>0$, and set $G=p^r$ for $r\ge1$.
Suppose the same $H$ has representations as above with $T^2(X+Z)^2\le H$
in the three classes
$$
 X+Z\equiv 1+iG\pmod{pG},\qquad i=0,1,2.
$$
Then [three_classes](Dec27TransferThreeClasses.lean) gives
$$ H\ \ge\ 36 T^4 G^2. $$
Indeed put $a=X+Z$ and $x=|X-Z|$. We have $a^2+3x^2=4H$,
so $x\ge\sqrt H$. The three $a^2$ are [distinct](Dec27TransferArc.lean),
and the three $x^2$ equal the same unit modulo $G$. Hence two of the
$x$ [agree modulo $G$](Dec27TransferCompare.lean). For this pair the
absolute difference between their squares is at least $2G\sqrt H$.
Three times that difference is at most $H/T^2$, proving the [bound](Dec27TransferArchGap.lean).

For $m=p$ and $j=r+1$, the desired upper bound
$\sqrt H/T+d<MpG$ therefore fails whenever $6T\ge Mp$.
This prevents one way of deriving equality from uniform control of the
sum classes. It leaves open a construction specialized to the single
class $t=d$ and the three-cubes conjecture itself.
