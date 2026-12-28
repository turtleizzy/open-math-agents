# Three quadratic divisibilities and one power of two

Write
\[
 Q(x,y)=x^2-xy+y^2,\quad W=Q(x,y)Q(y,z)Q(z,x),\quad
 R=x^3+y^3+z^3-m .
\]
Order the coordinates by $|z|\le |y|\le |x|$ with $y\ne0$.
Assume $\gcd(x,y,z)=1$ and $|m|\le3|x|^3$. Take $k$ to be the
least natural number with $2^k y^2\ge86x^2$.

**Theorem.** Under these conditions, $x^3+y^3+z^3=m$ if and only if
\[
\begin{aligned}
 z^3&\equiv m\pmod {Q(x,y)},\\
 x^3&\equiv m\pmod {Q(y,z)},\\
 y^3&\equiv m\pmod {Q(z,x)},\\
 x^3+y^3+z^3&\equiv m\pmod {2^k}.
\end{aligned}
\]
In particular one may use the fixed modulus $512$ whenever
$|x|\le2|y|$. The three quadratic moduli may have large pairwise
common factors. [Lean proof](Dec28TriExact.lean)

For an arbitrary signed noncube target $n$, one may take any $d>0$
and $m\in\mathbb Z$ with $n=d^3m$. The existence of one such choice
and a triple passing the test is equivalent to the existence of an
integer representation of $n$. This includes the case $3\mid d$.
Indeed an exact representation can be put in this form by
[sorting and removing common factors](Dec28TriSort.lean). A noncube
level ensures that the second coordinate in the ordering is nonzero.
In reverse multiply all three coordinates by $d$.
The [criterion in Lean](Dec28TriRow.lean) is pointwise at each
noncube and also stated as an equivalence for the universal problem.
It uses $86x^2\le 2^k y^2<172x^2$, which selects precisely the least $k$.

## Proof of the size bound

Each quadratic modulus divides the sum of the corresponding two cubes,
so the first three tests just say that each modulus divides $R$.
No prime divides all three moduli. For an odd prime, the sums of any
two cubes would all vanish modulo the prime. Thus all three coordinates
would vanish, contradicting primitivity. At two, $Q(x,y)$ even forces
both coordinates even, so in fact **at most one** quadratic modulus
is even. [Lean proof](Dec28TriBase.lean)

For integers $A,B,C$ with no common prime divisor, if all three
divide $R$ then $ABC\mid R^2$. Write $1=uA+vB+wC$ and multiply by
$R^2$, using two divisibilities in each term.
Apply this to the three quadratic moduli. At two we may include a
further factor $2^k$, since at most one quadratic modulus can account
for any of that prime in $R^2$, and $2^k\mid R$.
Thus $2^k W\mid R^2$.
[Product](Dec28TriProduct.lean) · [Power of two](Dec28TriDyadic.lean)

Completing a square gives $4Q(x,y)\ge3x^2$ and similarly with $y$.
The [bounds](Dec28TriHeight.lean) are
\[
 64W\ge27x^4y^2,\qquad R^2\le36x^6 .
\]
As $27\cdot86>64\cdot36$, we have $2^k W>R^2$ and $R=0$.
The forward implication follows from the sum of two cubes identity.

## Allowing missing factors

In the first three tests it suffices to multiply the differences by
positive integers $a,b,c$ respectively, provided $2^k y^2\ge86abc\,x^2$
and the last test holds for this $k$. Indeed use the product argument
with the three gcds of $R$ and the quadratic moduli. Now $Q(x,y)$
divides $a\gcd(R,Q(x,y))$, and likewise at the other two moduli.
Consequently $2^k W\mid abcR^2$.
[Weighted divisibility](Dec28TriWeight.lean) · [Exact conclusion](Dec28TriExact.lean)

The existence of simultaneous solutions of these congruences for
each admissible noncube is open. In particular the quadratic moduli
depend on the sought integers. Solving congruences for a prescribed
finite collection of primes does not supply them.
