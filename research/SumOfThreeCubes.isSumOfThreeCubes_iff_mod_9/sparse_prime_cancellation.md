# How many prime cancellations must fail at one unrepresented target?

Fix an admissible nonzero integer $n$. Let $E_n$ contain every prime $p>\max(3,|n|)$ for which there is a squarefree positive $q$, coprime to $pn$, whose prime divisors are all less than $p$, such that $p^3q^3n$ has an integral three-cube representation and $q^3n$ has none. Write $E_n(t)$ for the number of such primes at most $t$.

If $E_n(t)=o(t^{2/3})$, then $n$ has an integral representation. Thus an unrepresented fixed target would satisfy $\limsup_{t\to\infty}E_n(t)/t^{2/3}>0$. The sufficient sparsity condition remains unproved. The following argument establishes the implication on paper.

Assume that $n$ has no representation. Take the integral tangent pencil with irreducible binary cubic denominator $F(u,v)$, coprime endpoint coefficients, and an integral representation of $F(u,v)^3 n$ for every pair of integers. Changing signs of all three numerators gives the same conclusion with $D=|F(u,v)|$. If $D$ is squarefree and all its prime divisors exceed $B>\max(3,|n|)$, then $D$ has a prime divisor in $E_n$. Indeed, choose the least divisor $d\mid D$ such that $d^3n$ is represented, and let $p$ be the largest prime factor of $d$. The integer $d$ exceeds 1. Its cofactor $q=d/p$ has the required properties, and minimality gives failure at $q^3n$. [Tangent pencil](PrimeDenominatorForms.lean) · [Largest-prime reduction](SquarefreeCancellationWindow.lean)

For fixed $B$, sieve the square $[X,2X)^2$ by all primes at most $B$. Write $g(p)$ for the proportion of roots of $F$ modulo $p$. The Chinese remainder theorem gives, as $X$ tends to infinity with $B$ fixed,
\[
X^2\prod_{p\le B}(1-g(p))+O_{F,B}(X+1)
\]
surviving pairs. The product is at least $c_F/(\log B)^3$ for large $B$, since $g(p)<1$, $g(p)\le3/p$, and the prime reciprocal sum obeys Mertens' estimate. Deleting nonprimitive pairs and primitive values divisible by a square costs $O_F(X^2/B+X^{3/2})$. All fixed exceptional primes can be included below $B$. [Kernel-checked local densities](SquarefreeCubicDensities.lean) · [Euler product](SquarefreeMertensReference.lean) · [Squarefree tail](SquarefreeRoughTail.lean)

Take $p>B$ from $E_n$. At every primitive zero modulo $p$ the second coordinate is a unit, since $p$ exceeds every prime dividing the leading coefficient. The dehomogenized cubic has at most three roots. In each of the resulting slope classes, distinct primitive fractions $u/v$ differ by at least $p/(4X^2)$, giving at most $1+8X^2/p$ fractions. Every such $p$ divides a nonzero integer of absolute value at most $C_F X^3$. The total number of primitive survivors removed because of any prime in $E_n$ is therefore bounded by
\[
3 E_n(C_F X^3)+24X^2\sum_{p>B,\ p\in E_n}1/p.
\]
[Kernel-checked primitive-fraction spacing for arbitrary moduli](SquarefreeCubicSpacing.lean)

The first term is $o_F(X^2)$ under the hypothesis. Once $B$ exceeds a fixed threshold, $E_n(t)\le t^{2/3}$ for each $t\ge B$. Summing over dyadic intervals $(2^jB,2^{j+1}B]$ gives a total reciprocal tail of at most $2^{2/3}B^{-1/3}/(1-2^{-1/3})$. First choose $B$ so large that this bound and the common-factor and square tail $O_F(1/B)$ together cost less than half the positive Euler-product density. Then send $X$ to infinity. Some surviving primitive pair has squarefree $D$ and no prime in $E_n$, contradicting the least-divisor argument.

One can retain the 42-factor and height-124 restrictions under the slightly stronger critical sparsity assumption $E_n^{(41)}(t)=o(t^{2/3}/(\log t)^3)$, where $E_n^{(41)}$ restricts $q$ to at most 41 prime factors. Use the polynomial-height census at $X=Y^{14}$. The positive count is $\gg_F X^2/(\log Y)^3$. The first exceptional-prime term is $o_{F,n}(X^2/(\log Y)^3)$ and the second is $O_{F,n}(X^2Y^{-1/3})$. Every remaining least represented divisor has a record prime in $E_n^{(41)}$ and satisfies $|q^3 n|<p^{124}$. In particular any power saving relative to $t^{2/3}$ suffices at this bounded window. The end-to-end sparse-exception argument is separate from the checked bounded census. [Checked census](SquarefreeBoundedCancellationTheorem.lean)

## Divergence of the exceptional-prime reciprocal sum

Using a published-author preprint result for friable values sharpens the unrestricted-cofactor conclusion. Fix any tangent denominator cubic $F$ for $n$ as above. Let $E(F)$ consist of primes in $E_n$ for which $F$ has a projective root modulo $p$. If $n$ has no integral representation, then
\[
\sum_{p\in E(F)}\frac1p=\infty.
\]
In particular, convergence of the reciprocal sum for the full $E_n$ suffices for an integral representation of the prescribed target. This assertion uses Lachand's theorem externally. [Lachand, Theorem 1.2, pp. 5–6](https://arxiv.org/pdf/1408.2111#page=5)

Suppose the sum converges. Place all primes $p\le\max(3,|n|)$, the primes dividing either endpoint coefficient of $F$, and the fixed primes exceptional for its smooth slope roots in a finite set $S_0$. The endpoint coefficients are nonzero by irreducibility. For a cutoff $B$ containing $S_0$, use modulus $M=\prod_{p\le B}p^2$. At $p\in S_0\cup E(F)$ require $p\nmid F(u,v)$. At the other $p\le B$ require $(u,v)\not\equiv(0,0)\pmod p$ and $p^2\nmid F(u,v)$. The first set of constraints has local proportions $1-g(p)>0$. Their product stays positive as $B$ grows because $g(p)\le3/p$ and the reciprocal sum converges. At each remaining prime, the proportion lost to nonprimitive pairs is $1/p^2$, and each primitive slope root modulo $p^2$ excludes at most $1/p^2$. There are at most three such roots, so the good proportion is at least $1-4/p^2$. By CRT at least $cM^2$ residue pairs modulo $M$ are allowed, with a fixed $c>0$ for all large $B$. Each allowed pair satisfies $\gcd(a,b,M)=1$. [Local slope count](SquarefreeCubicLocalRoots.lean) · [Local proportions](SquarefreeCubicDensities.lean)

Hold $B$ and $M$ fixed. In each allowed residue class apply Lachand's theorem to $(u,v)=(a+Mj,b+Mk)$, $1\le j,k\le x$, with friability bound $y=x$. The Dickman factor is $\rho(3)>0$. The primitive-pair density factor is $\prod_{p\nmid M}(1-p^{-2})\ge1/\zeta(2)$. Summation over the fixed allowed classes gives at least $c'X^2$ primitive pairs with every prime factor of $|F(u,v)|$ at most $x$, where $X=M(x+1)$ bounds both coordinates. The positive constant $c'$ is independent of $B$; the starting value of $x$ may depend on $B$. Changing the representatives by bounded amounts affects only $O_M(x)$ boundary pairs. The cutoff $y=x$ belongs to the theorem's range for all sufficiently large $x$. [Translated primitive friable-value theorem](https://arxiv.org/pdf/1408.2111#page=5)

For $B<p\le x$, the entire square $[1,X]^2$ has at most $3p\lceil X/p\rceil^2\le12X^2/p$ pairs with $p\mid F$, using the uniform mod-$p$ root bound. Consequently all remaining hits in $E(F)$ cost at most $12X^2\sum_{p>B,\ p\in E(F)}1/p$. A primitive hit of $p^2\mid F$ belongs to one of at most three slope classes modulo $p^2$. Split the primitive pairs by $u\le v$ and $v<u$. On either half the ratio of smaller to larger coordinate lies in $[0,1]$, with reduced denominator at most $X$. A nonzero cross determinant is a multiple of $p^2$, so ratios in one class have spacing at least $p^2/X^2$. Both endpoint coefficients are units for $p>B$, so either ratio is available. At most $6(1+X^2/p^2)$ pairs occur per prime. Friability enforces $p\le x$, giving total $O(X+X^2/B)$ over the remaining square factors. Take $B$ so large that both proportions are below $c'/4$, and then take $x$ large. A surviving primitive pair has squarefree $|F(u,v)|$ coprime to $S_0$. Any exceptional prime dividing $F(u,v)$ has the projective root $(u:v)$ and would belong to $E(F)$. This contradicts the least-divisor argument.

## A size restriction on the cofactor in the divergent sum

Write $Y_j=\exp(2^j)$ for $j\ge1$. On $Y_j<p\le Y_j^2$ set
\[
 G(p)=g_j=512\,\frac{\log(j+3)}{\log\log(j+16)}.
\]
Let $E_G(F)$ retain only the primes in $E(F)$ with a witness $q\le p^{G(p)}$. If the fixed target $n$ is unrepresented, then for every sufficiently large $x$,
\[
 \sum_{\log\log x<p\le x,\ p\in E_G(F)}\frac1p
 \ \ge\ \frac{\rho(3)}{100\zeta(2)}.
\]
Thus the reciprocal sum diverges even within this window. The exponent $G(p)$ has order $\log\log\log p/\log\log\log\log p$. The cutoff for $x$ can depend on $F$ and $n$. This is a paper argument using the uniformity in the modulus in Lachand's theorem. [Theorem 1.2 and its uniformity in $q$](https://arxiv.org/pdf/1408.2111#page=5)

Set $B=\log\log x$ and $M=\prod_{p\le B}p$. For large $x$, $M\le(\log x)^2$ by the prime number theorem. At each $p\mid M$ choose a pair on which $F$ is nonzero and combine the choices to one pair $(a,b)$ modulo $M$, with representatives in $[0,M]$. For $(u,v)=(a+Ms,b+Mt)$, $1\le s,t\le x$, all values of $D=|F(u,v)|$ avoid every prime at most $B$. Also $0<D\le x^4$ for large $x$, by irreducibility and the fixed coefficient bound. Lachand supplies at least $\rho(3)x^2/(2\zeta(2))$ primitive pairs with all prime factors of $D$ at most $x$. This lower bound is uniform in the chosen class.

A primitive square hit $r^2\mid D$ lies on one of three slopes modulo $r^2$ for all $r>B$ once $x$ is large. Two points of the same slope have $r^2\mid F(s_1-s_2,t_1-t_2)$ because $r\nmid M$. The latter value is nonzero for distinct points and is bounded by $C_F\max(|s_1-s_2|,|t_1-t_2|)^3$. Partitioning the parameter square into smaller squares of side $(r^2/C_F)^{1/3}$ bounds the count by $O_F((1+x/r^{2/3})^2)$ per prime. Summing over $B<r\le x$ costs $O_F(x+x^{4/3}+x^2B^{-1/3})=o_F(x^2)$. [Irreducibility and the slope count](SquarefreeCubicLocalRoots.lean)

For each shell $Y=Y_j$, put $g=g_j$. Remove squarefree outputs $D$ possessing a divisor $q>Y^g$ all of whose prime factors are at most $Y^2$. Only shells with $Y^2>B$ arise in applying this rule to a prime $p>B$. Their least index tends to infinity with $x$. If such a divisor exists then $Y^{g/4}<x$, since $D\le x^4$. Multiply its distinct prime factors successively until the product $e$ first exceeds $Y^{g/8}$. For large $j$, $g\ge16$, so
\[
 Y^{g/8}<e\le Y^{g/8+2}\le Y^{g/4}<x.
\]
This divisor ensures that all of its divisors are accessible to elementary counting in the parameter square.

Indeed, take $h=(\log g)/(4\log Y)$ and put $w_r=r^h-1$ for $B<r\le Y^2$. For each parameter pair define
\[
 T=\sum_{\substack{d\mid D,\ d\le x,\ d\text{ squarefree}\\r\mid d\Rightarrow B<r\le Y^2}}\ \prod_{r\mid d}w_r ,
\]
where the $r$ in the restriction and products are prime. The contribution of the divisors of $e$ gives $T\ge\prod_{r\mid e}(1+w_r)=e^h>\exp(g\log g/32)$. For every squarefree $d\le x$ occurring in the sum, the number of parameter pairs with $d\mid F(a+Ms,b+Mt)$ is at most $4x^2 3^{\omega(d)}/d$. This follows from the Chinese remainder theorem, $\gcd(d,M)=1$, at most $3r$ roots modulo each $r$, and $\lceil x/d\rceil\le2x/d$. Sum $T$ over all parameter pairs, enlarge the outer $d$ sum by positivity, and expand the Euler product to obtain
\[
 \sum_{s,t}T\le4x^2\prod_{B<r\le Y^2}(1+3w_r/r)
      \le4x^2\exp(O(\sqrt{g}\log g)).
\]
For the last bound, $r^h\le\sqrt g$, $r^h-1\le h\sqrt g\log r$, and $\sum_{r\le Y^2}(\log r)/r\ll\log Y$. The contribution of all removed pairs in this shell is consequently at most $4x^2\exp(-g\log g/64)$ once $j$ is large. Since $g_j\log g_j\sim512\log j$, the shell bounds, divided by $x^2$, are summable. Their tail from $Y_j^2>B$ tends to zero. This argument controls every squarefree smooth divisor simultaneously, without an independence assumption on large primes.

For all sufficiently large $x$, at least $\rho(3)x^2/(4\zeta(2))$ primitive pairs survive both deletions. For each pair the least represented divisor of $D$ yields a prime $B<p\le x$ in its shell together with a witness $q$ built from primes at most $p$. The surviving divisor bound gives $q\le Y_j^{g_j}\le p^{G(p)}$. Thus $p\in E_G(F)$. Each such $p$ divides at most $3p\lceil x/p\rceil^2\le12x^2/p$ outputs before either deletion, on this same translated parameter square. Summing proves the stated lower bound (in fact with $48$ in place of $100$). The bound on the cofactor permits many prime factors. The separate 42-factor theorem has a different hypothesis and conclusion.
