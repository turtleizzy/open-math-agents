# Exact cancellation at total zero

The [common direction bound](Dec28GRRay.md) leaves room for
infinite families. Here is an exact two-parameter family in which
the pair sum and remaining coordinate stay equal, and both triples
have sum zero. For integers $u,v$ put
$$
\begin{aligned}
 a &= u^2-2uv-26v^2,\\
 x &= v(u+26v),\quad z=u(v-u),\\
 X &= 27uv,\qquad Z=(v-u)(u+26v).
\end{aligned}
$$
Then $X+Z=x+z=-a$, while $XZ=27xz$. Thus
$$
     n=x^3+z^3+a^3=3axz,\qquad 27n=X^3+Z^3+a^3 .
$$
If $u\equiv1,\ v\equiv2\bmod3$, then $n\equiv3\bmod9$.
If also $(u,v)=(u,26)=1$, both triples are primitive.
Indeed $(27uv,a)=1$, so $(X,Z)=1$ and the product relation
forces $(x,z)=1$. Changing all signs gives the other hard class.

## Inverse

Every nonzero simultaneous pair with total zero and the same remaining
coordinate arises by rational scaling. Given such $X,Z,x,z,a$,
$$
 X(x-X)=z(27x-X),\qquad 27x-X\ne0 .
$$
Substitute $u=26X,\ v=27x-X$ in the formula. The output is the
given pair scaled by $702(27x-X)$.

Reduce $u,v$ to coprime integers, adjusting the rational scale
accordingly. At coprime parameters the common divisor of $27uv$
and $a$ divides $702$. Indeed $(v,a)=1$, so the common divisor
divides $27u$ and then $702v^2$ by the formula for $a$.
Thus to obtain integral coordinates the scaling factor must have
the form $k/702$ with $k$ integral.

The identities, the primitive and congruence assertions, the inverse
before reducing $u,v$, and the divisor bound are checked in
[Dec28GRZero.lean](Dec28GRZero.lean). The axiom checks give only
propext, Classical.choice and Quot.sound.

## Counts on paper

For $0<|n|\le B$ this construction gives at least
$\gg_\epsilon B^{1/3-\epsilon}$ distinct hard levels with primitive
source, and the total number of levels with a common third coordinate
and total zero at both levels is $O(B^{1/3}\log(2B))$.
Requiring primitive source removes the logarithm in the upper bound.

For the lower bound take $R$ a small constant times $B^{1/6}$.
Use $2R\le u\le3R,\ R\le v\le 11R/10$ with $u\equiv1\bmod78$
and $v\equiv2\bmod3$. Then $0<n\ll R^6$.
There are $\gg R^2$ coprime pairs in these progressions. For example,
exclude any simultaneous factor $j\ge5$ coprime to 78. Its cost is
the product of the two expected counts at fraction $1/j$, with
error $O(R/j+1)$. The sum of $1/j^2$ for $j\ge5$ is below one
and the summed errors up to $3R$ are $O(R\log R)$. A given nonzero
$n$ permits at most $\tau(|n|)^2$ positive pairs since both
parameters divide $n$.

For the upper bound let $F(u,v)=3axz$ be the displayed sextic.
There are $O(W^{1/3})$ integer pairs with $0<|F|\le W$.
Indeed it has six distinct real linear factors up to a constant,
four rational and the two factors $u-(1\pm3\sqrt3)v$.
In a dyadic height range $\max(|u|,|v|)\asymp H$ at most one
factor can be smaller than a sufficiently small constant times $H$.
The smallest has size $O(W/H^5)$ and at least a constant times
$1/H$, by integrality for the rational factors and by the nonzero
integral product for the quadratic pair. Thus $H\ll W^{1/4}$.
Heights up to $W^{1/6}$ contribute $O(W^{1/3})$ directly.
At larger heights the thin strips given by the small factor contain
$O(H+W/H^4)$ pairs in a dyadic range, by fixing one coordinate.
Summing gives the claimed bound.

By the inverse, sum this estimate for $W=702^3 B/|k|^3$ over
$1\le|k|\le702 B^{1/3}$. For a primitive source $|k|\le702$
already. This proves the upper bounds. The family is restricted
to a zero total and gives no guarantee for a prescribed level.
