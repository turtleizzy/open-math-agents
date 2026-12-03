# Positive rational points and removal of a prescribed prime

For each prime $q>3$, both progressions $N\equiv\pm3\pmod9$ contain infinitely many positive squarefree targets with a positive rational representation of exact common denominator $q$ and a positive integral representation with the **same third coordinate**. The two-cube points are related by multiplication by $-3$ on their Fermat elliptic curve. In each progression there are $\gg_q X^{1/3}/\log X$ such $N\le X$ with $\Omega(N)\le5$. Here $q$ is prescribed first. This construction does not choose the final target in advance.

For an individually prescribed positive integer $n$, a different construction on Richmond's one-parameter curve gives positive balanced triples with common denominator $O(n^{8/3})$. The denominator can be supported on $3$ and primes $p\equiv1\pmod3$ exceeding $n^{\epsilon_0}$, where $\epsilon_0>0$ is absolute. On a positive proportion of squarefree targets in either hard progression this chart gives $O_\eta(n^{5/3+3\eta})$. These are bounds for the least common denominator of the displayed triple. The $8/3$ exponent is optimal for this particular one-parameter generator at prime targets.

## A positive integral preimage on the same level

Let $u=4q$, $v=4q+3$, $M=u^3+v^3$ and $P=(u,v)$ on $x^3+y^3=M$. Use the flex $(1:-1:0)$ as identity. Negation exchanges $x,y$. The tangent at $P$ followed by the chord through $P,2P$ gives $-3P=(A_0/D,B_0/D)$, where

$$
\begin{aligned}
A_0&=-u^9+3u^6v^3+6u^3v^6+v^9,\\
B_0&=u^9+v^3(6u^6+3u^3v^3-v^6),\\
D&=3uv(u^6+u^3v^3+v^6).
\end{aligned}
$$

Indeed the tangent's third point is $(u(u^3+2v^3),-v(2u^3+v^3),u^3-v^3)$ in projective coordinates. The displayed $A_0,B_0,D$ satisfy the curve equation and are collinear with $P$ and the swap of that tangent point. The swap has opposite-sign affine coordinates, whereas $P$ and the constructed point are positive. The constructed point has a pole at $q$, so it is distinct from $P$.

Put $h=u^2+3u+3$. Since $v^3=u^3+9h$, write $\alpha=A_0/9$, $\beta=B_0/9$ and $g=D/(9q)$ as the integer polynomials

$$
\begin{aligned}
\alpha&=u^9+18u^6h+81u^3h^2+81h^3,\\
\beta&=u^9+9u^6h-81h^3,\\
g&=4v(u^6+9u^3h+27h^2).
\end{aligned}
$$

All are positive for $q\ge5$; for example $v^3<3u^3$ gives $B_0>0$. Their reductions at $q$ are $3^7,-3^7,4\cdot3^6$, respectively. Let $j=1$ or $2$. Every integer $z>0$ gives the common level

$$
N=z^3+j^3g^3M
  =z^3+(j\alpha/q)^3+(j\beta/q)^3
  =z^3+(jgu)^3+(jgv)^3 .
$$

The two nonintegral coordinates each have exact denominator $q$. Division by $-3$ on the two-cube curve takes the first pair to the second in the sense that multiplying the second pair by $-3$ gives the first. This is an explicit preimage statement. It does not require a general rational division algorithm.

At $3$ we have $g^3M\equiv2\pmod9$, for every $q$ prime to $3$. For $j=1$ impose $z\equiv1\pmod3$, and for $j=2$ impose $z\equiv-1\pmod3$. Also prescribe $z\equiv0\pmod q$. Then $N\equiv3$ and $-3\pmod9$, respectively, and $q\nmid N$. Fix the resulting class $z_0\pmod{3q}$. The cubic $F(t)=((z_0+3qt)^3+j^3g^3M)/3$ has integer coefficients. It is irreducible over $\mathbb Q$ because $M=u^3+v^3$ is a noncube by Fermat's Last Theorem for exponent three. Its values are units at $3,q$. No prime $p>3$ outside $q$ is a fixed divisor because its leading coefficient is nonzero modulo $p$ and the degree is three. At $2$ the variable $z$ attains both classes and cubing permutes them. Thus the squarefree almost-prime theorem for an irreducible cubic gives $\gg_q X^{1/3}/\log X$ squarefree $F(t)$ with at most four prime factors and $N\le X$. Since $F$ is prime to $3$, these $N$ are squarefree with at most **five** prime factors. In particular every resulting integral triple is primitive. The quantitative theorem is invoked over the integers and lies outside the Lean certificate. [Booker and Browning, Theorem 1.1 and Table 1](https://arxiv.org/pdf/1511.00601#page=2)

## The exact denominator on a positive Richmond chamber

For coprime integers $s,t$, $t>0$, $s\ne0$, put $K=3nt^3$, $H=s^6-Ks^3+K^2$. Dividing the first three coordinates of

$$
((s^3+K)H,\;3Ks^6-s^9-K^3,\;3Ks^3(s^3-K),\;3ts^2H)
$$

by the last coordinate gives a rational three-cube point on the level $n$. When $5/4\le s^3/K\le7/4$ all three affine coordinates are positive and $\asymp n^{1/3}$ with absolute constants. Indeed the middle numerator divided by $K^3$ is $w^2(3-w)-1$ for $w=s^3/K$; the other signs follow directly. With $t=1$ and $(s,3n)=1$, the reduced denominators in this order are **exactly**

$$
3s^2,\qquad 3s^2H,\qquad H .
$$

The first and third coordinates reduce to $(s^3+3n)/(3s^2)$ and $3ns(s^3-3n)/H$. If $p\mid H$, both $s$ and $K$ are units at $p$. Then $w=s^3/K$ solves $w^2-w+1=0$ modulo $p$. The primes $2,3$ are excluded. Hence $w$ has order six and $p\equiv1\pmod3$. At such a prime $s^9=-K^3$ and the middle numerator equals $3Ks^6\ne0$. At primes dividing $3s$ that numerator is also a unit, as seen directly. This proves the three denominator assertions. [Richmond, §§5–6](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/83C2B18408E842400B434976CE827B32/S0013091500007604a.pdf/on_rational_solutions_of_x3_y3_z3_r.pdf)

### Rough split support uniformly in the level

Write $s=a^2-ab+b^2$. Take $a,b$ in a rectangle of fixed relative side lengths about a suitable positive point of size $P=n^{1/6}$ so that $s^3/(3n)$ is inside the stated chamber throughout. For example center both at $(9/2)^{1/6}P$ and choose small fixed side lengths. We sieve the integer pairs against primes dividing $sH$. The following estimates are uniform in $n$.

* First fix one permitted residue pair at each $p\in\{2,3,5,7,11,13\}$ by CRT. The quadratic norm $a^2-ab+b^2$ represents all nonzero residues modulo $p\ne3$; this follows from the split factorization or the finite-field norm surjection. At $2$ choose $s=1$, for which $1-K+K^2$ is odd. At $3$ choose $s=1$. At $5$ there is no primitive sixth root and $H$ is a unit when $s=1$. At $7$ the choices $s^3=\pm1$ cannot both make $H$ vanish, since this would force $2K=0$ and then $H=1$. At $11,13$ a nonzero polynomial $sH$ of degree seven has fewer than $p$ roots.
* For $p\ge17$, at most seven residues of $s$ are forbidden. Each has at most $2p$ lifts $(a,b)$, by fixing $a$ and solving a monic quadratic in $b$. The local excluded count therefore satisfies $\rho(p)\le14p<p^2$. It is multiplicative on squarefree moduli by CRT. Mertens' estimate gives sieve dimension at most fourteen with absolute constants, since $\prod_{w\le p<z}(1-\rho(p)/p^2)^{-1}\ll(\log z/\log w)^{14}$.
* In the rectangle with the fixed small-prime classes, a squarefree modulus $d$ outside those primes contributes main term $V\rho(d)/d^2$, with $V\asymp P^2$, and remainder $O(14^{\omega(d)}(P+d))$. This follows by counting each permitted CRT residue in each coordinate separately. Summing the absolute remainders to $D=P^{9/10}$ gives $O(P^{19/10+o(1)})$. The lower-bound beta sieve, with $z=P^\delta$, for an absolute $\delta>0$ sufficiently small relative to dimension fourteen, leaves $\gg P^2/(\log P)^{14}$ pairs. [Iwaniec, *Rosser's sieve*](https://www.impan.pl/shop/publication/transaction/download/product/102606?download.pdf=)
* Remove pairs with a common prime factor of $a,b$. The small such primes were already sieved. A common prime $r>z$ costs at most $O((P/r+1)^2)$ pairs, giving total $O(P^2/z+P\log P+P)$. Also remove pairs for which $r\mid (s,n)$ for some $r>z$. There are $O_\delta(1)$ candidate prime factors of $n$, and each costs $O(P(P/r+1))$, since fixing $a$ leaves at most two residue classes for $b$. Both removals are negligible uniformly in $n$.

An inert prime dividing the norm $s$ forces both $a$ and $b$ to vanish modulo that prime. Thus every prime of $3s^2H$ except $3$ splits and exceeds $P^\delta=n^{\delta/6}$; it is also coprime to $n$. This least common denominator is $\ll n^{8/3}$, and the number of its prime factors with multiplicities is absolutely bounded. One obtains $\gg_\eta n^{1/3-\eta}$ distinct denominators for each large $n$: the Eisenstein norm representation bound $r(s)\le6\tau(s)$ controls collisions, and $s^2H$ increases strictly in $s>0$ since its derivative is $s(8s^6-5Ks^3+2K^2)>0$.

The sieve proof gives all sufficiently large positive $n$ with absolute constants. For the finitely many smaller $n$, choose a prime $t\equiv1\pmod L$ for $L$ containing $3$, all primes dividing $n$, and all primes up to $n^{\delta/6}$. Choose a unit class for $s$ modulo these primes avoiding $H$ by the same argument, with $s\equiv1\pmod3$. To achieve the positive chamber take a prime $s$ in this class in a fixed-ratio interval of size $\asymp n^{1/3}t$, with $s\ne t$. This is possible for all sufficiently large $t$ by the prime number theorem in each fixed progression. Every prime of $3ts^2H$ apart from $3$ splits: outside $3st$, a prime dividing $H$ has the order-six witness above when coprime to $n$, and cannot divide $n$ because $s$ is coprime to $n$. At $t$, $H\equiv s^6\not\equiv0$. All these denominators are finite. Enlarging the implicit constant gives the stated uniform bound for all $n$. The theorem supplies a search with explicit formulas, without an optimized effective numerical constant for that uniform assertion.

### Sharpness along this one-parameter generator

Set $G=\gcd(s^3,3nt^3)=\gcd(s^3,3n)>0$, $a=s^3/G$ and $b=K/G$. The gcd of the three projective numerators divided by $G^3$ is exactly $\gcd(3,a+b)$. In fact the three normalized polynomials are

$$
(a+b)(a^2-ab+b^2),\quad 3ba^2-a^3-b^3,\quad 3ab(a-b).
$$

At a common prime outside $3$, the last expression forces $a=0$, $b=0$ or $a=b$ in the residue field; inspection of the first two excludes each. At $3$ the first is $a^3+b^3$. Only opposite units can make it vanish, and then $a^3+b^3\equiv0\pmod9$, whereas $3ba^2$ is exactly divisible by $3$. The last expression is divisible by $3$.

If $n$ is squarefree, $v_3(s^3)\ne v_3(3nt^3)$, so the normalized numerator gcd is one. Also $G\mid3s^2$. The *exact* common denominator is therefore

$$
d=3ts^2 H/G^3.
$$

Here the raw denominator is $3ts^2G^2(a^2-ab+b^2)$, hence is divisible by $G^3$ as required. In any positive triple on this generator the first coordinate $S/3+n/S^2$, $S=s/t$, lies in $(0,n^{1/3})$. Thus $n^{1/3}/2<|S|<3n^{1/3}$, and $H\asymp n^2 t^6$ from the positive definite quadratic norm. It follows that $d\asymp n^{8/3}t^9/G^3$. At prime targets $n>3$ either $n\nmid s$, giving $G\le3$, or $n\mid s$, giving $t\gg n^{2/3}$ and $G\le3n$. The minimum over **all rational parameters** for positive triples is accordingly $\asymp n^{8/3}$. The classical result of Davenport and Landau used a two-parameter Richmond system, as explained by Mordell. The preceding minimum concerns only this one-parameter curve. [Mordell, published extract](https://doi.org/10.1112/S0025579300008421) [Davenport and Landau, original paper](https://link.springer.com/chapter/10.1007/978-1-4615-4819-5_4)

### Denominator savings on positive-density squarefree levels

Fix $0<\eta<1/12$. Let $n$ be squarefree with a split prime factor $p$ in the range $n^{1/3-\eta}\le p\le n^{1/3-\eta/2}$. Choose another split prime $\ell$ in the fixed-ratio interval for which $s=p\ell$ is in the positive chamber, avoiding $3n$. This is possible uniformly for large $n$ by the prime number theorem, since $\ell\gg n^{\eta/2}$ and $n$ has only $O_\eta(1)$ prime factors that large. With $t=1$ we get $G=p$, so $d\ll n^{5/3+3\eta}$. The first coordinate's reduced denominator divides $3s^2/p\ll n^{1/3+\eta}$. Every prime of $d$ aside from $3$ splits: for a prime $r\nmid 3sK$ dividing $H$, use the sixth root as above. Primes of $K$ outside $3s$ cannot divide $H$.

There are $\gg_\eta X$ such squarefree $n\le X$ in each residue $n\equiv\pm3\pmod9$. To see this, restrict $X/2\le n\le X$ and sum over split primes $X^{1/3-\eta}\le p\le (X/2)^{1/3-\eta/2}$. For each $p$, the cofactor $m=n/p$ lies in an interval of length $\asymp X/p$, in one of the two squarefree-compatible classes $\pm3\pmod9$. Möbius inversion gives $\gg X/p$ squarefree such $m$ uniformly (the modulus is fixed); excluding $p\mid m$ loses $O(X/p^2+1)$. The split-prime harmonic sum over this power window tends to a strictly positive constant, and the multiplicity of each $n$ is $O_\eta(1)$.

The exponent $5/3$ itself holds on $\gg X/\log X$ squarefree levels per hard residue: take $p^3\in[4.5X,4.8X]$, $n=pm\in[0.95X,X]$, $s=p,t=1$. The chamber holds throughout, each $p$ contributes $\gg X/p$ levels, and multiplicity stays bounded.

## Formal verification

The pinned Lean file [PositivePrimeThreeDivision.lean](PositivePrimeThreeDivision.lean) checks the exact tangent, chord, normalization, equality of the two levels, coordinate positivity, prime-unit and mod-nine identities. The elliptic interpretation uses the usual chord law. [PositiveRichmondDenominators.lean](PositiveRichmondDenominators.lean) checks the homogeneous Richmond equation, primitivity over fields of characteristic distinct from three, the mod-three and mod-nine gcd tests, and positivity on the stated real interval. The valuation assembly, the estimates and sieve arguments are paper proofs.
