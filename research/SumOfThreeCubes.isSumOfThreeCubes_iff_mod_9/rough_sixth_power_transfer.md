# Sixth-power cancellation on multiples of 72

Write $I(n)$ for integer representability by three cubes. The original conjecture is equivalent to the conjunction of the following statements.

1. For every $n$ outside $4,5\bmod9$, $I(6^3 n)$ implies $I(n)$.
2. There is a bound $B$ such that, for every prime $p>B$, integer $m$ divisible by $72$ and coprime to $p$, and integer $e\ge0$, $I(p^{6e}m)$ implies $I(m)$.

The second statement by itself is equivalent to representability of every multiple of $72$. Both transfer statements remain open. The equivalences, the construction below and the original modulus-nine obstruction are verified with the pinned Lean kernel. [Lean proof](RoughSixthPowerTransfer.lean)

## Avoiding prescribed primes with an elementary identity

For any integer $n$, put $K=648n-a^3$ and $L=aK$. The cube sum of
$$
 K^3+12a^3K^2+36a^6K+24a^9,\qquad
 -12a^3K^2-36a^6K-24a^9,\qquad
 -K^3-12a^3K^2-12a^6K
$$
is $6^6L^6n$. For every $M\ge1$ there exists $1\le a\le M$ such that $(M,L)=1$. At each $p\mid M$, use $a=1$ unless $648n\equiv1\pmod p$, in which case $a=-1$ gives $K\equiv2\pmod p$; this case only occurs for odd $p$. The choices combine by CRT. The Lean proof gives a single integer selector $2(648n-1)^{(M+2)!}-1$, followed by reduction to the least positive residue.

In particular, when $n\ne0$ take $M$ divisible by $6|n|$ and by all further primes to be avoided. The integer $L$ is nonzero and coprime to $M$, with $|L|\le M(648|n|+M^3)$. The displayed coordinates divided by $(6L)^2$ give a representation of $n$ whose common denominator is exactly $(6L)^2$. Indeed the first numerator is a unit at every prime of $6L$. At a prime of $6a$ it reduces to the unit $K^3$, and at a prime of $K$ it reduces to the unit $24a^9$. This gives an explicit polynomial bound in the modulus and the target. At $a=1$, each of the three individual reduced denominators is also known. [Single-specialization denominator proof](universal_exact_square_denominator.md)

A sharper construction reaches all multiples $72h$ with an unrestricted modulus $M$. Take $k=h-a^3$ and replace $K$ by $k$ in the three displayed numerators. Their cube sum is $72h(ak)^6$. At odd primes use the same two signs to make $a$ and $k$ units. At two an even $h$ gives odd $a,k$. For odd $h$ one can first negate the level so $h\equiv1\pmod4$, then impose $a\equiv-1\pmod4$. Now $k=2j$ with $j$ odd, and all three numerators are divisible by four. Dividing them by four leaves cube sum $72h(aj)^6$, with $aj$ odd and coprime to the prescribed odd primes. This supplies $I(72h d^6)$ with $d>0$ and $(d,M)=1$ for every $h$. [Lean construction at 72](SquareAvoidAt72.lean)

For the transfer take $M$ divisible by $B!\cdot|72h|$ when $h\ne0$. Each prime of $d$ exceeds $B$ and is coprime to $72h$. Remove the entire sixth power of its contribution to $d$ before going on to the next prime. Every intermediate level is divisible by $72$. This proves $I(72h)$ under statement 2. In particular $h=3n$ gives $I(6^3n)$, and statement 1 then gives $I(n)$ for admissible $n$. Conversely, representability of every multiple of $72$ gives statement 2 directly. The original conjecture would give both statements since all those multiples are admissible.

If analytic input is allowed, one can restrict to $e=1$ in statement 2. On the progressions for $72h$, the quartics $a(h-a^3)$ and $a(h-a^3)/2$ have squarefree values of positive density for fixed $h\ne0$. After imposing the avoidance congruences, every remaining prime $p\ge5$ has at most four forbidden roots, and the polynomial is separable with factors of degrees at most three. In particular all residual primes can occur to exactly the sixth power in the integer representation. The almost-prime bounds below also bound their number. The Lean proof above needs only the elementary argument with arbitrary $e$. [Squarefree theorem and quantitative refinements](square_denominator_local_support.md)
