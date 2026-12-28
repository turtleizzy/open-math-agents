# Removing a term from a four-cube identity

The construction starts from $(-C,-C,P,Q)$ and ends at
$(R-C,-R-C,Z)$. The following two equations suffice.
\[
 Q^2Z=P^3+Q^3,\qquad 6CR^2=Z^3-P^3-Q^3.
\]
Indeed both sums of cubes equal $P^3+Q^3-2C^3$ by expansion.
The first equation selects a subfamily. The second proves the identity
on its own. [Lean formulation](Dec28CompressLink.lean)

There are two different ways to distribute the factors in the second
equation. The first gives a family whose primitive triples meet every
admissible congruence class. A divisibility argument proves that it
misses some exact levels. The second gives an exact example beyond
that obstruction. A uniform way to reach a prescribed admissible
integer is still missing.

## First family

For integers $a,b,j$ put
\[
 v=abj^2,\quad L=1+v^3,\quad
 6C=aL(L+1),\quad R=ab^3j^3,\quad Z=bL,\quad P=bv,\quad Q=b.
\]
Use only parameters for which $C$ is integral. The shared level is
\[
                 N=b^3L-2C^3 .
\]
This follows from $L^3-L=v^3L(L+1)$.
[Identities](Dec28CompressBase.lean)

For an integer $n$ the following are equivalent.

* $n\not\equiv 4,5\bmod9$.
* For every modulus $M>0$ and integer $H$, some $a,b,j>H$ in this
  family give $N\equiv n\bmod M$ and
  $\gcd(R-C,-R-C,Z)=1$.

In fact one can fix $a,b>H$ first and allow $j$ throughout a whole
progression modulo $(108M)^4$.
[Equivalence](Dec28CompressClasses.lean) ·
[Progression](Dec28CompressDensity.lean)

### Prime powers

Work with the polynomial
\[
             108N=108b^3L-(aL(L+1))^3.
\]
A congruence to $108n$ modulo a multiple of $108$ already forces
$6\mid aL(L+1)$. The final [cancellation](Dec28CompressCancel.lean)
uses the modulus $(108M)^4$.

For $p\ge5$ away from $n$ take $j=0,\ a=3c$. The level reduces to
$b^3-2c^3$. The finite-field binary cubic theorem and simple-root
lifting work for $p\ge11$, with small cases at five and seven.
For $p=2$ and $4\nmid n$ use odd cube roots after extracting the
factor two when necessary. For $p=3$ and $9\nmid n$, first solve the
binary equation modulo nine with $c$ a unit, then lift.
[Ordinary cases](Dec28CompressRegular.lean)

For the other cases use $b=j=1$ and the substitutions in the table.
After cancellation of the stated power of $p$ the polynomial is
$d x+pH(x)$ for an integral polynomial $H$. Since $p\nmid d$ this
function reaches every residue class modulo every power of $p$.

| Hypothesis | $a$ | Polynomial to lift | $d$ |
|---|---|---|---|
| $4\mid n$ | $4x-1$ | $108N/16$ | $81$ |
| $9\mid n$ | $3x-1$ | $108N/243$ | $4$ |
| $p\ge5,\ p\mid n$ | $px-1$ | $108N/p$ | $324$ |

[Elementary lift](Dec28CompressRay.lean) ·
[Three substitutions](Dec28CompressExceptional.lean)

Combine the parameters by [CRT](Dec28CompressCRT.lean). At every
prime $p\mid108M$ with $p^2\mid n$ the [extra conditions](Dec28CompressPin.lean)
ensure $p\nmid abj$, and at two also $4\mid L$. Thus an odd such $p$
cannot divide both first entries, whose difference is $2R$.
At two $C$ is even and $R$ odd. A prime with $p^2\nmid n$ cannot
divide all three entries by the level congruence. Outside the modulus
any common prime divides both $a$ and $b$. After fixing $a\ne0$,
choose $b$ to exclude these finitely many extra primes.
[Primitivity proof](Dec28CompressPrimitive.lean)

## Why an exact target can be missed

Suppose $3\mid N$, $9\nmid N$ and $v\ne0$. Cubes modulo nine give
$3\mid v$, hence $|v|\ge3$. Factor
\[
 108N=L B,\qquad B=108b^3-a^3 L^2(L+1)^3.
\]
The divisor $v^2-v+1$ of $L$ is greater than one and prime to $324$.
Also $|B|>324$ by $|b|\le|v|$ and the sizes of $L,L+1$.
[Factor](Dec28CompressHard.lean) · [Bound](Dec28CompressSize.lean)

If $N\mid3p^k$ with $p$ prime, then $p\mid v^2-v+1$ and $p\nmid324$.
Consequently $p\mid L$ and $p\nmid b$, so $p\nmid B$. But
$B\mid324p^k$ would now force $B\mid324$, a contradiction.
[Prime-power obstruction](Dec28CompressPrime.lean)

At $N=21$ even the degenerate case $v=0$ fails. Seven dividing
$b^3-2C^3$ forces seven to divide both $b,C$, hence its cube divides
the level. Yet $21=16^3-14^3-11^3$. The
[separation theorem](Dec28CompressSeparation.lean) checks the
representation, all the simultaneous congruences, and the exclusion
from the first family.

## Second family

Put $F=(6a)^3+b^3$ and $G=F+b^3$. Take
\[
 P=6ab^2Ft^2,\quad Q=b^3Ft^2,\quad C=4a^3G,\quad
 R=3F^2t^3,\quad Z=F^2t^2 .
\]
Now $F^2-b^6=216a^3G$ gives the same pair of equations, with
\[
                        N=F^4 b^6t^6-2C^3 .
\]
[Proof for all integers $a,b,t$](Dec28CompressLink.lean)

At $(a,b,t)=(1,1,13)$ this gives
\[
\begin{aligned}
 N&=3\cdot3567613024046131\\
  &=220038^3+36673^3-2\cdot872^3\\
  &=310362727^3-310364471^3+7958041^3.
\end{aligned}
\]
Lean checks the [Lucas certificate](Dec28CompressLucas.lean) for
the prime, both formulas and the [exclusion from the first family
with $v\ne0$](Dec28CompressEscape.lean). The example shows why
distributing the factors matters even when the ratio $P/Q$ is
integral.
