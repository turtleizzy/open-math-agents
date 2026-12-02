# Simultaneous integral representations at the two reciprocal cubic twists

Fix any nonzero integer $n$ and any finite set of primes $S$. Infinitely many positive squarefree $k$ have the following properties.

* Both $nk$ and $nk^2$ are sums of three integer cubes. In each triple the first two coordinates are coprime. Their maximum absolute coordinates are respectively $O_n(k^{1/3})$ and $k/c+O_n(1)$, where $c\in\{1,2,3,6\}$ is given below.
* No prime $p\ge5$ in $S$ divides $k$. The factor $2$ divides $k$ exactly when $n$ is even. The factor $3$ divides $k$ exactly when $9\nmid n$. In particular $\gcd(n,k)=\gcd(n,2)\cdot 3^{[3\parallel n]}$.
* The argument supplies positive density among parameters in one arithmetic progression, hence $\gg_{n,S} X^{1/3}$ distinct such $k\le X$ for large $X$.

The algebraic identities for all four arithmetic cases and the obstruction at multiplier one below are kernel-checked. The simultaneous squarefree result uses Hooley's one-variable sieve as a published theorem. [Lean identities and final-step obstruction](ReciprocalSquarefreeTwists.lean) · [Hooley, On the square-free values of cubic polynomials](https://doi.org/10.1515/crll.1968.229.147)

## Integral construction

Suppose $3(a+b)=nc$, $b-a=c$, $k=ch$, and $a^3+b^3+z^3=nk$. Then
$$
(ca+h)^3+(cb-h)^3+(cz)^3=nk^2.
$$
Indeed expanding the left side gives $c^3nk-3c^3h(a+b)+3ch^2(a+b)$, whose first two terms cancel. The last equals $n(ch)^2$.

Put $d=\gcd(|n|,3)$, $m=n/d$, $f=3/d$, and take $e=1$ for odd $n$ and $e=2$ for even $n$. Set
$$
 c=ef,\quad a=e(m-f)/2,\quad b=e(m+f)/2,\quad z=mt.
$$
Both $a,b$ are integers. Expanding the first cube sum prescribes
$$
 k=\frac{e^3(m^2+3f^2)+4m^2t^3}{4d}.
$$
Writing $t=3s-1$ for odd $n$ and $t=3s+1$ for even $n$ makes $k$ an integer polynomial in $s$ with $c\mid k$. The following table uses $L=s-3s^2+3s^3$ and $U=1+3s+9s^2+9s^3$. The four rows are given as integer polynomials in the Lean theorem `four_cases`.

| Conditions | $c$ | $k$ |
|---|---:|---|
| $n$ odd, $3\nmid n$ | $3$ | $(27-3m^2)/4+9m^2L$ |
| $n$ even, $3\nmid n$ | $6$ | $54+3m^2U$ |
| $n$ odd, $3\mid n$ | $1$ | $(1-m^2)/4+3m^2L$ |
| $n$ even, $3\mid n$ | $2$ | $2+m^2U$ |

For odd $n$ choose odd $s$. In the first row $(27-3m^2)/4$ is even and $L$ odd. In the third row $(1-m^2)/4$ is even and $L$ odd. The two even rows are $2$ modulo four. If $3\nmid n$ the first two rows have valuation one at three, since $m$ is a unit there and $U\equiv1\pmod3$. If $3\mid m$, the last two rows are units at three. In the remaining case $3\parallel n$, $k$ is divisible by three. In row three, $k/3$ reduces to $(1-m^2)/12 +m^2s$ modulo three. In row four it reduces to $(2+m^2)/3+m^2s$. Choose $s$ so this is nonzero.

For $p\ge5$ dividing $m$, $k$ reduces to the unit $c^3/4$ modulo $p$. At all other primes $p\ge5$ its leading coefficient is a unit, so some $s\bmod p$ makes $k$ a unit. Impose all requested conditions by CRT. On the resulting progression $s=s_0+Aj$, strip the forced first powers of two and three from $k$. The resulting polynomial in $j$ is integral by choosing $A$ divisible by the stripped factor. At primes dividing $A$ it takes unit values after the imposed conditions. At other primes it has some unit value by the preceding root bound. Its derivative in the original $t$ is a nonzero multiple of $t^2$ and its constant term at $t=0$ is nonzero. Thus it is separable. The cubic squarefree-values theorem applies. If the cubic factors over $\mathbb Q$, its factors have degree at most two, and the same one-variable sieve conclusion holds. The values are eventually positive and strictly increasing, with cubic growth. [Hooley's cubic sieve](https://doi.org/10.1515/crll.1968.229.147) · [Helfgott, On the square-free sieve](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/115/44/83119/on-the-square-free-sieve)

Any common prime of $a,b$ divides $c$. If $2\mid c$, both are odd. If $3\mid c$, their common residue is $em/2\ne0$ modulo three. For the second pair any $p\mid c$ gives two units, since $k/c$ is a unit there. If $p\nmid c$ divides both, their sum $ce m$ gives $p\mid m$. Such a prime is odd. The congruence $k\equiv c^3/4\pmod p$ also holds for $p=3\mid m$ by the last two rows. Since $a\equiv-c/2$, one obtains $ca+k/c\equiv -c^2/4\ne0\pmod p$.

## At most four additional primes for $n\ne\pm3$

The cubic in $t$ giving $k$ is irreducible over $\mathbb Q$ for every $n\ne\pm3$. A rational root would give $a^3+b^3=(-mt)^3$. Both fixed summands are nonzero unless $m=\pm f$, i.e. $n=\pm3$. Their sum is nonzero as $a+b=em\ne0$. Fermat’s last theorem for exponent three excludes this equality. At $n=\pm3$ the polynomial has exactly two irreducible factors, since $t^3$ is a nonzero rational cube at its unique real root. An invertible rational affine substitution and multiplication by a rational constant preserve the factor degrees. The progression used for the squarefree sieve leaves the divided cubic with no fixed prime divisor.

Booker and Browning’s Theorem 1.1 and Table 1 thus give $\gg_{n,S} X^{1/3}/\log X$ distinct $k\le X$ with **at most four distinct prime factors apart from the forced two and three** for $n\ne\pm3$. At $n=\pm3$ they give at most six further primes and a denominator $(\log X)^2$ in the count. Their lower-bound sieve discards all factors below a positive power of the parameter size before removing large square factors. Thus all the additional primes exceed $c_{n,S}X^\eta$ for some absolute $\eta>0$. Only two fixed sieve parameters, corresponding to degree three and one or two irreducible factors, are needed. Theorem 1.2 in the same paper also proves the full positive-density squarefree statement above for reducible as well as irreducible inputs. [Booker and Browning, Square-free values of reducible polynomials, Theorems 1.1–1.2 and Table 1](https://arxiv.org/pdf/1511.00601)

## The exact obstruction at multiplier one

For this construction $c\mid k$, so $c=1$ is necessary at one. It occurs for odd $n$ divisible by three. Write $n=9v$ with $v$ a nonzero rational number. The first two fixed coordinates are $(3v-1)/2$ and $(3v+1)/2$. Even allowing an arbitrary rational third coordinate $z$, the equality at $k=1$ gives
$$
v^3+4(z/3)^3=v .
$$
Set $X=4z/(3v)$ and $Y=4/v$. Then $Y^2=X^3+16$. If $X\ne0$, write $u=(X^3+64)/X^2$ and $w=Y(X^3-128)/X^3$. Direct calculation gives $w^2=u^3-432$, so $(36+w)^3+(36-w)^3=(6u)^3$. Here $u\ne0$. Fermat's last theorem in degree three forces $w=\pm36$ and $u=12$. Hence $X/4$ solves $v_0^3-3v_0^2+1=0$, whose only possible rational roots are $\pm1$ and neither works. Thus $X=0$, and $v=\pm1$. Before imposing the sieve progression, exactly $n=\pm9$ reach multiplier one, using $z=0$. The particular choice $t=3s-1$ for odd $n$ omits that parameter. [Kernel-checked `line_at_one`](ReciprocalSquarefreeTwists.lean)

## Arbitrarily many reciprocal shifts preserve a local obstruction

Every instance of the shift with nonzero rational scalar $C$ has the same underlying projective operation for a chosen pair $i,j$. Indeed writing $S=X_i+X_j$, $D=X_j-X_i$ and $F=F(X)$, the expansion `shift` has $u=D/C^2$, base $N=3SD^2/C^3$ and multiplier $F/N$. The output up to scalar is
$$
 X+\frac{F}{3SD}(e_i-e_j).
$$
A homogeneous integer representative is $Y=3SDX+F(e_i-e_j)$. It satisfies $F(Y)=9S^2D F^2$ identically. [Kernel-checked homogeneous identity](ReciprocalSquarefreeTwists.lean)

Fix a prime $p>3$. Call the reduction ordinary here if a primitive $p$-integral representative $X$ has $F(X)=0\bmod p$ and **all** three pair sums and differences are units. Then $Y\equiv3SDX\bmod p$ is again primitive with the same projective reduction. Its cube-sum valuation doubles. For an arbitrary rational representative the scaling-invariant integer is
$$
 v_p(F(X))-3\min_i v_p(X_i).
$$
It doubles under every shift, including after arbitrary rational rescalings and coordinate permutations. Starting with value one or two, it never becomes divisible by three.

For $n\ne\pm3$, this applies simultaneously to both supplied triples at every sufficiently large unforced $p\mid k$. Indeed $a,b,a+b,b-a,a^3+b^3,2a^3+b^3,a^3+2b^3$ are fixed nonzero integers. Nonvanishing of the final two follows because $2$ is a noncube. Avoid their prime divisors in the fixed finite set. The relation $z^3\equiv-a^3-b^3\pmod p$ now rules out $z=\pm a,\pm b$ modulo $p$. The second triple reduces to $c$ times the first. Their initial valuations are one and two respectively. Consequently no finite sequence of the reciprocal shift identities using either supplied triple can yield a representation of $n$ even up to a rational cube multiple. This conclusion concerns these particular projective operations. Other line or surface operations may change the reduction.

## What mixed secants produce from arbitrary integral witnesses

Let $A,B$ satisfy $F(A)=nk$, $F(B)=nk^2$, and let $k$ be a noncube. The points $[1:0:\theta]$, $[0:1:\theta^2]$ lie on $F(xA+yB)=n w^3$ over $\mathbb Q(\theta)$, with $\theta^3=k$. The two vectors $A,B$ are independent since their cube sums have noncube ratio. Write $S=\sum A_i^2 B_i$, $T=\sum A_iB_i^2$. The three conjugate chords have equations $w=\theta_i x+\theta_i^2 y$ for the three choices of root. Their residual intersections lie on $Sx+Ty=nkw$, by the product identity
$$
 N(w-\theta x-\theta^2y)=w^3-kx^3-k^2y^3-3kwxy .
$$
Indeed subtracting $F(xA+yB)/n$ from $w^3$ gives this norm on the stated line. Divisor multiplicities are allowed. The norm cannot vanish at a rational projective point, since $1,\theta,\theta^2$ are independent. Consequently that residual line supplies no rational point. When a prime divides $k$ exactly once even the local residual line is pointless over $\mathbb Q_p$, by Eisenstein. The identity on the line is kernel-checked in `residual_norm`.

The entire rational plane of two supplied witnesses can also fail integrally at a prime. For $n=45$ and $k=19$, the primitive pairs $(7,8)$ and $(-11,26)$ have cube sums $45\cdot19$ and $45\cdot19^2$. In their plane $Z=0$, a pair at level $45$ would have two cubes summing to $3\pmod7$, which is impossible. This calculation is verified by `different_plane`. It concerns a particular pair of witnesses for this represented target. [Lean checks](ReciprocalSquarefreeTwists.lean)
