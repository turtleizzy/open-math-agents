# Five instead of seven on every prescribed noncube level

For each integer noncube $n\not\equiv4,5\pmod9$ and any fixed finite set of primes $S$, there are $\gg_{n,S} Y/\log Y$ distinct integers $z$, $Y/3<|z|\le Y/2$, with these properties for $D=|n-z^3|$.

* $D$ is squarefree with at most four prime factors. Each exceeds or equals $Y^{1/4}$, avoiding $S$ for large $Y$.
* $x^3+y^3=n-z^3$ has integral points over every $\mathbb Z_p$ and root number $-1$.
* The finite $3$-Selmer dimension is at most **five**. The $3^\infty$-Selmer corank is **one, three or five**.

This sharpens the [earlier upper bound of seven](fixed_cube_shift_bounded_selmer.md). Applying the [external finiteness input and the rank argument](Dec26IntegerCoordinateBSD.md) gives actual Mordell–Weil ranks in the same three-element set on all these curves. The integral pair still requires a point at a prescribed divisor abscissa.

[Lean checks of the weight cutoff, strict margin, local exclusion at three and dimension bounds](Dec26WeightedCubeShift.lean) · [Progression and local points](SylvesterIntegralCoordinate.lean). The analytic sieve, Chebotarev and elliptic curve inputs below are paper arguments.

## A different choice of prime factors in the two progressions

Take a fixed sign $s$ and a progression $u=b+Lt$ such that $D=sn+u^3$ is odd, $D\equiv7$ or $8\bmod9$, and $D\bmod7\in\{1,2,5,6\}$. These conditions are simultaneous by CRT, as in the [existing local proof](uniform_fermat_slices.md). Take $L$ divisible by $126$ and enlarge the progression modulus to avoid all primes dividing $n$ and in $S$. Put $z=-su$ and keep $Y/3<u\le Y/2$, so $0<D<Y^3$ for all large $Y$. There are $X=Y/(6L)+O(1)$ available integers $t$.

Assign a prime $p$ a cost $c_p$ by this rule.

| $D\bmod9$ | Primes of cost $8/5$ | All other primes |
|---|---|---|
| 7 | $p\equiv2\bmod3$ | 2 |
| 8 | $p\not\equiv\pm1\bmod9$ | 2 |

Write $\rho(p)$ for the number of roots of $sn+(b+Lt)^3$ modulo $p$. The polynomial is irreducible as $n$ is a noncube. Its splitting field $E$ has Galois group $S_3$ and quadratic subfield $K=\mathbb Q(\sqrt{-3})$. Away from finitely many primes there is one root at each inert prime of $K$ and three or zero at split primes, according as Frobenius in $E$ is trivial or nontrivial. The mean of $\rho(p)$ over primes is one. Weighting by $\rho(p)$, the proportions of primes of smaller cost are $1/2$ and $2/3$ in the respective cases. Indeed $E\cap\mathbb Q(\zeta_9)=K$ since the latter extension is abelian. Over each prescribed invertible class modulo 9 the mean of $\rho(p)$ is one, by Chebotarev on the compositum. In particular either cost distribution gives a loss at most the one with the two proportions both $1/2$.

## A positive sieve weight

Sieve by primes below $z_0=Y^{1/4}$ and on the surviving inputs use
$$
 W(t)=\frac{19}{10}-
 \sum_{p\mid D}\max\!\left(0,c_p-\frac{101}{50}\frac{\log p}{\log Y}\right).
$$
If $W(t)>0$, then $\sum_{p\mid D}c_p <19/10+3\cdot101/50<8$. Thus there are at most four distinct prime factors, and if there are four, at least one has the smaller cost. The loss terms vanish above $Y^{100/101}$.

Here are details of the linear sieve estimate. Let $V(z)=\prod_{p<z}(1-\rho(p)/p)$. Fixed-field prime ideal estimates give $V(z)\sim C/\log z$, $C>0$, with the standard dimension-one product bound. For squarefree $d$ the remainder in counting $d\mid D$ is $O(\rho(d))$ by CRT with $\rho(d)\le3^{\omega(d)}$. Use level $R=Y/(\log Y)^{10}$. The aggregate remainder in the base sieve and in all the sieves with a prime $p$ extracted at level $R/p$ is
$$
 \ll\sum_{d\le R} (1+\omega(d))3^{\omega(d)}\ll R(1+\log R)^4=o(X/\log Y).
$$
Here the extracted primes are all at least $z_0$, disjoint from the small-prime sieve. Use the [linear sieve, Theorem 2 and formulas (10)–(11)](https://terrytao.wordpress.com/2015/01/29/254a-supplement-5-the-linear-sieve-and-chens-theorem-optional/) in its standard form from Friedlander and Iwaniec, *Opera de Cribro*, Theorem 11.12.

Normalize by $(2e^\gamma/4)XV(z_0)$. The lower linear sieve at $s=\log R/\log z_0\to 4$ gives at least $\log3-o(1)$ before multiplication by $19/10$. For an extracted prime let $v=\log p/\log Y\in[1/4,100/101]$. The upper linear sieve on the corresponding input classes has parameter $s_p=\log(R/p)/\log z_0=4(1-v)+o(1)\le3$. It gives a main term at most
$$
 (1+o(1))\frac{\rho(p)}{p(1-v)}
$$
in the same normalization. For $s_p<2$, sieve only to $(R/p)^{1/2}$, using $F(2)=e^\gamma$ and $V((R/p)^{1/2})/V(z_0)\sim2/s_p$. All these parameters range over compact intervals away from zero. Equivalently one can use fixed fine partitions of $v$, take the smaller level at each upper endpoint, and then let the mesh tend to zero. This needs only the fixed-parameter linear sieve estimates.

Use partial summation in each Chebotarev set. For an upper bound on the loss, replace $101/50$ by $2$ in the weights and extend the resulting nonnegative integrals to their endpoints. The weighted sum divided by the normalizer has lower limit at least
$$
 \frac{19}{10}\log3
 -\int_{1/4}^1\frac{1-v}{v(1-v)}\,dv
 -\int_{1/4}^{4/5}\frac{4/5-v}{v(1-v)}\,dv
 =
 \frac{19}{10}\log3-\log4-
 \frac45\left(\log(16/5)+\tfrac14\log(4/15)\right)>0.
$$
The inequality follows from $3^{11}5^5>2^{29}$ and $3<4$. Since $W\le19/10$, there are $\gg X/\log Y$ inputs with positive weight. Among the sifted inputs a repeated prime would have square at least $Y^{1/2}$. The power-saving estimate for a square divisor from a large prime in [Booker and Browning, §4](https://arxiv.org/pdf/1511.00601#page=7) applies to this fixed irreducible cubic. In detail the elementary bound $\sum_{Y^{1/4}\le p\le Y^{1-\delta}}O(Y/p^2+1)$ suffices for the lower range, and their Lemmas 4.2 and 4.3 cover the larger primes for any sufficiently small fixed $0<\delta<1/11$. One may count up to $t\le Y$ for this error. This removes $o(X/\log Y)$ inputs.

## The extra condition at three

Write $w=\omega(D)$, $r=\#\{p\mid D:p\equiv2\bmod3\}$. For the degree-three isogeny from the Fermat cubic to $Y'(Y'+D)=X'^3$, let $a,b$ be the two isogeny Selmer dimensions, with $a$ on the Fermat source. The Kummer map on the quotient is represented by $Y'$ up to inversion. The global classes have generators among the $w$ primes dividing $D$, since at other primes the valuation of $Y'$ is a multiple of three. This gives $a\le w$. The [isogeny sequence and Cassels–Satgé ratio](https://arxiv.org/pdf/2110.05521#page=12) give
$$
 m=\dim_{\mathbb F_3}\mathrm{Sel}_3(E_D)\le a+b-1,\qquad a-b=r-\mathbf1_{D\equiv8\bmod9}.
$$
The minus one removes the rational dual kernel. See the [Kummer and parity calculation](fixed_cube_shift_bounded_selmer.md) for the model and sign convention.

For $D\equiv7\bmod9$, $r$ is even. If $w=4$ then $r\ge2$ by the weight cutoff. Thus $m\le2w-r-1\le5$.

For $D\equiv8\bmod9$, $r$ is odd. When $w=4$ there is a prime $p\mid D$ with $p\not\equiv\pm1\bmod9$. Its class fails the local Kummer test at three. Indeed, for a unit class $a_0$ write $Y'=a_0(u/v)^3$ with $u,v$ integral at three and at least one a unit. Away from the exceptional torsion points,
$$
 (X'v^2/u)^3=a_0(a_0u^3+Dv^3).
$$
The right side is integral at three, so reduction modulo nine is valid. Using $u^3,v^3\in\{0,1,-1\}$ modulo nine, not both zero, forces $a_0\equiv\pm1\bmod9$. The torsion at $Y'=0,-D$ and the identity yield only the trivial local class because $D$ is a local cube. Excluding one generator in this way cuts the dimension to $a\le w-1$. Hence $m\le 2a-r\le5$ whether $w\le3$ or $w=4$. The known parity theorem gives the three corank possibilities asserted.

The sieve and parity argument by themselves give the corank bound. The additional passage to actual ranks uses finiteness of the $3$-primary Tate–Shafarevich group.
