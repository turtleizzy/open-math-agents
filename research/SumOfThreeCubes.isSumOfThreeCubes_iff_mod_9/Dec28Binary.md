# A local cube condition and an obstruction to integer roots

Let $n\ne0$ be an integer. The following is an exact characterization of
$n\not\equiv4,5\pmod 9$ by a family of local conditions. It also gives
a counterexample to using those conditions alone to infer the required
integer cube. It leaves the three-cubes conjecture open.

## The identity

Put
\[
 U=q^2+qr-r^2,\qquad H=r^3-3qr^2+5q^3,
 \qquad R_\ell=H-3\ell U^2-3\ell^2r^3U-\ell^3r^6.
\]
For every integer $\ell$,
\[
 q^5(q+3r)=(U+\ell r^3)^3+r^3 R_\ell.
\]
Thus if $n=t^3+b^3q^5(q+3r)$ and $R_\ell=w^3$ in $\mathbb Z$,
the required triple is $(t,b(U+\ell r^3),brw)$.
[Identity and sufficient condition](Dec28BinaryBase.lean)

## What can be imposed simultaneously

For each $M>0$, take a positive $m$ obtained by deleting the powers
of three from $M$. Given an admissible $n$, one can choose $b$ with
$|b|$ an arbitrarily large prime congruent to two modulo three.
Keeping $b$ fixed, one can choose $q$ of arbitrarily large absolute
value in **either** of these ways.

* $q>0$, with all prime divisors congruent to one modulo three.
* $|q|$ a prime congruent to two modulo three.

For each choice the construction gives a full progression of $t$
modulo $9mb^4q^6$. For every such $t$ there is an integer $r\ne0$
with
\[
 n=t^3+b^3q^5(q+3r),\qquad (mbq,r)=1,\qquad r\equiv-1\pmod{bq}.
\]
There is a full progression of shifts $\ell$ modulo $9mbqr$
for which $R_\ell$ is a unit cube in $\mathbb Z_p$ for **every**
$p\mid 3Mbqr$. The primes in $r$ enter only after $t$ is chosen.
The same $R_\ell$ works at all of them. The quantifier on $M$ is
outside the construction, so this does not provide a fixed nonzero
$R_\ell$ that is a unit cube at all primes.

[Lean theorem supply_iff](Dec28BinaryProgression.lean) proves both
directions, using a cover of the primes of $M$ away from three.
Its converse follows by testing the identity over $\mathbb Z_p$
with $M=p$ and then using [local solubility](LocalSolutions.lean).
The construction actually takes $m=M/3^{v_3(M)}$ in the
[cover lemma](Dec28BinaryCover.lean).

## Construction

At $p\mid m$ choose $a$ a unit and $t$ with $n=t^3-2a^3$ or,
when $p\ne5$, $n=t^3$ in the residue field. At three use the
first relation modulo nine if $9\nmid n$ and $n=t^3+a^3$ modulo
nine otherwise. The [finite choices](Dec28BinaryFinite.lean) can
be [combined](Dec28BinaryJoin.lean). Use primes in arithmetic
progressions to take [a signed prime](Dec28BinaryInert.lean)
$b\equiv a\pmod{9m}$ away from $n$.

Choose $q\equiv1\pmod{9mb}$ for which any integer congruent to $n$
modulo $q$ has cube roots modulo every power of $q$. The second type
of $q$ uses bijectivity of cubing modulo $|q|$ and lifting at a unit.
For the first type take arbitrarily large multiples $d$ of $9mb$ and
\[
 q=1+1728n^2d^6,\qquad x=-12nd^2.
\]
Then $x^3=n(1-q)$, and $3x$ is a unit modulo $q$. All prime
divisors of $q$ split because $q=1+3(24nd^3)^2$ is prime to six.
[Split root](Dec28BinarySplit.lean) · [Both choices](Dec28BinaryBoth.lean)

Keeping $t$ modulo $9m$, require
\[
 t^3\equiv n-b^3q^5(q-3)\pmod{b^4q^6}.
\]
The [lift](Dec28BinaryPrepare.lean) and the condition at three give
the [integral quotient](Dec28BinaryQuotient.lean) and
[the residue classes for $r$](Dec28BinaryMark.lean).

Take $\ell$ divisible by $mbq$ with $q\ell\equiv2\bmod r$.
Require $9\mid\ell$ if $3\nmid r$, and $9\mid q\ell-2$ otherwise.
These [simultaneous conditions](Dec28BinaryFit.lean) give the
following [unit cubes](Dec28BinaryUnit.lean), read in the residue
field away from three.

* At $p\mid r$ use $R_\ell\equiv(-q)^3$.
* At $p\mid q$ use $R_\ell\equiv r^3$.
* At $p\mid mb$ either $r\equiv-q$ and $R_\ell\equiv q^3$,
  or $3r\equiv-q$, $p\ne5$ and $27R_\ell\equiv125q^3$.

At three one obtains $R_\ell\equiv q^3$ or $(-q)^3$ modulo nine.
[Local lifting](Dec28BinaryLocal.lean) gives the claimed roots.
If $9\nmid n$, $H$ itself is a unit cube at all $p\mid3Mbq$.
This last statement omits the additional prime divisors of $r$.

## Why the local construction does not finish the proof

If $|q|$ is prime congruent to two modulo three, **no** shift can
give an integer cube for $q\nmid r$. Indeed $q^5(q+3r)=Y^3+Z^3$
would force [three powers of $q$ in $Y+Z$](Dec27CRBinaryPower.lean).
The [resulting bounds](Dec27CRBinarySize.lean) with $Y=U+\ell r^3$
reduce to $|q|=2$ and $|Y|,|Z|\le9$. The
[final finite check](Dec27CRBinaryInert.lean) uses kernel reduction.

There is a separate restriction even for split $q$. Suppose
$|b|\ge4$, $q>\max(64|b|,|n|)$ and $r\equiv-1\pmod{bq}$.
The [gap between cubes](Dec28BinaryMinus.lean) rules out $r=-1$.
Indeed for $C=q^2-q-1$ that value gives
\[
 0<|(bC)^3+t^3|=|n+b^3(5q^3-3q-1)|\le6|b|^3q^3,
\]
whereas any nonzero sum of those two cubes has absolute value at
least $3(bC)^2/4$. Thus $|r|\ge3q$. For $\ell\ne0$, one has
$2|Y|\ge |r|^3$, incompatible with $3Y^2\le4q^5|q+3r|$.
[Height bound](Dec28BinaryHeight.lean)

Finally $\ell=0$ cannot satisfy $r\mid q\ell-2$. The
[Lean theorems no_marked_shift and local_without_cube](Dec28BinaryStop.lean)
give the obstruction for this whole choice of shifts and examples
for every admissible nonzero $n$ and every $M>0$ even when $q$ has
only split prime factors. The case $\ell=0$ outside the selected
progression and other classes of $r$ require different arguments.
