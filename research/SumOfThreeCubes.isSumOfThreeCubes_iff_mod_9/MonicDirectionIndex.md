# An exact index test at a prescribed three-cube level

Fix integers $n,r,v$. Put $u=rv$, $A=n-3u(r+v)$ and $Q=A^2-32u^3$. An integer root of $T^3-6uT=A$ gives the ordered triple $(T-r,T-v,r+v-T)$ of level $n$. In the unbounded chamber $Q>0$, factor $Q=d m^2$ with $d>0$ squarefree and $m>0$. There is an integer root if and only if

$$m=d b^3+6u b\quad\text{for some positive integer } b.$$

The real equation for $b$ has a unique positive root, and it satisfies $d b^3\le4m$. In particular, testing $d>4m$ immediately rules out a root. Throughout the range $m<2d$, the criterion reduces to the single equality $m=d+6u$. These tests apply to every integer $n$, including even levels, without a local-solubility or class-number assumption. [Lean proof of the equivalence, bound and critical range](MonicDirectionIndex.lean) · [The original monic pencil](monic_line_cubic_fields.md)

## Proof and recovery

At an integer root write $q=T^2-8u$, $a=T^2-2u$. Expansion gives $Q=q a^2$. Since $Q>0$, we have $q>0$ and $4a=q+3T^2>0$. As $d$ is squarefree, $a^2\mid d m^2$ implies $a\mid m$, prime by prime. With $b=m/a>0$ we have $q=d b^2$ and $a=q+6u$. This gives the equation for $b$.

Conversely, for such a $b$, set $q=d b^2$. We have $q>0$ and $q+6u=m/b>0$, so $q+2u>0$. The identity

$$A^2=q(q+6u)^2+32u^3=(q+2u)^2(q+8u)$$

shows that $q+2u$ divides $A$, by taking the valuations of the integer squares. The reconstructed integer $T=A/(q+2u)$ satisfies $T^2=q+8u$ and $T(T^2-6u)=A$. The function $b\mapsto db^3+6ub$ is strictly increasing on the positive interval where it takes positive values. For $u<0$ this interval begins at $\sqrt{-6u/d}$; for $u\ge0$ it begins at zero. Its range there is all positive reals. The same identity for any positive real solution implies $q+8u\ge0$. Now

$$4m-d b^3=3b(q+8u)\ge0.$$

If $m<2d$, every positive integer solution must be $b=1$. More generally $b$ divides $m$ and satisfies $6ub\equiv m\pmod d$. If $\gcd(d,6u)=1$, the candidates lie in a single class modulo $d$ below $(4m/d)^{1/3}$.

With $n=105,r=1,v=-11$ we obtain $Q=97\cdot31^2$. Here $31=97+6rv$, and reconstruction gives $T=-3$ and $105=(-4)^3+8^3+(-7)^3$. The constant four in $d\le4m$ is sharp even on positive hard levels. Take $r=1$, $v=-V$, $T=-3$ with $p=9+8V$ a prime congruent to $1\pmod{24}$. There are infinitely many such primes by Dirichlet's theorem. The three coordinates are all $-1\pmod3$, and $n=3V^2-21V-27>0$ for large $V$. Since $q=p$ is squarefree, the ratio $d/m=(9+8V)/(9+2V)$ tends to four.

## Consequences for discriminant averages at a fixed level

Every successful positive discriminant obeys $d^3\le16Q$, or equivalently $m\ge (Q/4)^{1/3}$. At most $O(D^{2/3})$ integers up to $D$ can satisfy this, by summing $\sqrt{D/d}$ over $d\le(16D)^{1/3}$. There is a further restriction for $u\ne0$. At a root, $a>6u$ if $u>0$ by $q>0$, while $a\ge2|u|$ if $u<0$. Hence $m\ge a\ge2|rv|$. In particular a positive squarefree **input** $Q$ never gives an integer root off the coordinate axes. In the varying-level class-number results, squarefreeness was imposed on $q=T^2-8rv$, with the large square $a^2$ still present in $Q$. [Varying-level class-free result](MonicDirectionSquarefreeDensity.md)

For a fixed hard $n$ and fixed finitely many local tests as in the class-group reduction, restrict $(r,v)$ to any fixed compatible two-dimensional CRT box with $|r|,|v|\le H$. There are $\asymp H^2$ lines. Outside a bounded set $Q>0$ for $rv\ne0$. Indeed $Q\le0$ forces $u>0$ and $|n-3u(r+v)|\le4\sqrt2\,u^{3/2}$, whence $|u(r+v)|\le(3+2\sqrt2)|n|$. The axes give no roots on a hard level since $n$ is a noncube. For any root, $|T|=O_n(H)$ follows from $T^3-6rvT=n-3rv(r+v)$. All three coordinates are thus $O_n(H)$. Given $z$, the nonzero integer $n-z^3$ has $O_{n,\epsilon}(H^\epsilon)$ signed divisors $x+y$. Each divisor leaves at most two possibilities for the ordered pair $(x,y)$, since $xy=((x+y)^3-(n-z^3))/(3(x+y))$. The map from ordered triples to the parameters is unique. Hence only $O_{n,\epsilon}(H^{1+\epsilon})$ lines in the box can be reducible.

Every remaining line in that CRT family forces a nontrivial cubic quotient of its quadratic resolvent class group after the prescribed localizations. Consequently the mean size of the localized $3$-torsion is at least $3-O_{n,\epsilon}(H^{-1+\epsilon})$. The constant may depend also on the fixed tests and the progression. A mean bounded away below three, such as the ambient Davenport–Heilbronn mean two, is incompatible with this family even if $n$ has an integral representation. An exact alternative in the positive chamber is the small integer test above. Forcing that test for some pair at every $n$ remains open. [Unramified quotient on irreducible lines](monic_line_cubic_fields.md) · [Davenport–Heilbronn's ambient theorem](https://www.math.utoronto.ca/~ila/DH2.pdf)
