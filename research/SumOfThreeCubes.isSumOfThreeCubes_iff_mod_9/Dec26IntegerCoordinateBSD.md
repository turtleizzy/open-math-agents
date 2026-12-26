# Runs of consecutive coordinates with rational companions

Here is a pointwise consequence of the [December rank and finiteness results](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/386.md). This note uses finiteness of Tate–Shafarevich groups over $\mathbb Q$ as an **external theorem**. The arguments giving the prime counts and the signs are on paper. The links below identify exactly which steps have been checked on the project's Lean version.

* Fix **any** nonzero integer $n$, a positive integer $r$, and any reduced arithmetic progression for a prime $q$. A positive lower proportion of those primes have the following property. For **every** $j=0,\ldots,r-1$, there are infinitely many $(x,y)\in\mathbb Q^2$ with
$$x^3+y^3+(q+j)^3=n.$$
  More strongly, the $r$ Mordell–Weil rank parities of the corresponding Fermat cubics can be prescribed independently. The consecutive statement concerns rational pairs. Local integrality can already fail at three for some of these coordinates.
* Fix $n\ne0$ with $n\not\equiv4,5\bmod9$. For a suitable **fixed sign** $\sigma$, a positive lower proportion of primes $q$ give infinitely many rational companions of $z=\sigma q$ **and** an integral pair over each $\mathbb Z_p$ at this same $z$. One can even require this for all $z_j=\sigma(q+1008j)$ for $0\le j<r$, with $r$ arbitrary but fixed. Only $q$ is required to be prime.
* For the single signed prime coordinate the normalized residual can also be chosen squarefree, with all its prime divisors outside any prescribed finite set. For the more thinly sifted **integer** coordinates from the [weighted calculation](Dec26WeightedCubeShift.md) on noncube levels the actual rational ranks belong to $\{1,3,5\}$.

At $n=0$ the original integer problem is immediate, including with any prime coordinate. No positive-rank claim at zero is needed. For nonzero $n$, an infinite number of rational pairs on one slice still leaves only finitely many possible integral pairs on that slice. The last section gives the exact test.

## Prescribing the signs

For $E_d:y^2=x^3-432d^2$, changing $d$ by a nonzero rational cube gives an isomorphic curve. For positive cube-free $\lambda>2$, the [root number formula in Kezuka, Proposition 4.1](https://arxiv.org/pdf/2110.05521#page=13) is
$$
  W(E_\lambda)=(-1)^{r(\lambda)-t(\lambda)-1},
$$
where $r$ counts **distinct** prime divisors $2\bmod 3$, and $t=1$ if $\lambda\equiv\pm1\bmod9$ or $v_3(\lambda)=1$, and $t=0$ otherwise. In particular fixing $\lambda\bmod9$ fixes $t$.

Take any finite list of pairwise relatively prime, separable monic cubics $F_i(T)=(T+h_i)^3+b_i$ over $\mathbb Q$ with integers $h_i,b_i$ and $b_i\ne0$. They are positive for all sufficiently large prime inputs. Start with the required reduced progression. Put in a finite set $B$ the primes dividing its modulus, those dividing $6$, the discriminants or any pairwise resultant, and all primes up to $3$ times the number of cubics plus $3$. At each $p\in B$ choose a unit input compatible with the progression which is not an exact root of any polynomial. Restrict to a sufficiently small open class about that input so that every valuation $e_{ip}=v_p(F_i(q))$ is fixed. At $3$ also fix $3^{-e_{i3}}F_i(q)\bmod9$. These choices impose only one reduced progression by CRT.

Choose distinct primes $\ell_i\equiv2\bmod3$ outside $B$, one per polynomial. At $\ell_i$ each polynomial has exactly one root, a simple unit, and the roots are distinct by the resultant assumption. Impose one of two unit classes modulo $\ell_i^3$.

1. Avoid every root.
2. Take the root of $F_i$ to valuation exactly two. Of the $\ell_i$ lifts of the root modulo $\ell_i^2$, only one is a root modulo $\ell_i^3$.

The choice is denoted by $\delta_i=0,1$. No other polynomial has a factor $\ell_i$. Write $A_i=\prod_{p\in B}p^{e_{ip}}=C_i^3 T_i$ with $T_i$ cube-free. For the inputs with no squared prime factor outside $B\cup\{\ell_i\}_i$ in any value, we have
$$
 F_i(q)=C_i^3 T_i \ell_i^{2\delta_i} R_i,
 \qquad \lambda_i=T_i\ell_i^{2\delta_i}R_i,
$$
where $R_i$ is squarefree and prime to all the named primes. The class of $\lambda_i=F_i(q)/C_i^3\bmod9$ is fixed by the choice at three. So is $R_i\bmod3$ regardless of $\delta_i$, since the switch is a square and the unit part of $F_i(q)$ at three was fixed. Thus $(-1)^{r(R_i)}$ is fixed by $R_i\bmod3$, and
$$
 r(\lambda_i)=r(T_i)+\delta_i+r(R_i).
$$
Changing just $\delta_i$ reverses exactly one root number. This proves independence even though the cofactors $R_i$ vary.

### Positive frequency of the inputs

For fixed choices, exclude the remaining square divisors at primes up to $K$. The prime number theorem in arithmetic progressions gives positive relative density, bounded below as $K$ grows. Outside the named primes at most $3$ times the number of cubics among the $p(p-1)$ unit classes modulo $p^2$ are excluded. The lower bound is the positive convergent product of the complementary proportions times the density of the named progression.

For each of these **fixed** separable cubics the omitted tail satisfies
$$
 \lim_{K\to\infty}\limsup_{Y\to\infty}
 \frac{\log Y}{Y}\#\{Y<q\le2Y:\ q\text{ prime},\
     p^2\mid F_i(q)\text{ for some prime }p>K\}=0.
$$
Use [Helfgott, Section 2 and the proof of the main theorem](https://arxiv.org/pdf/1112.3820#page=22), including the reduction for reducible cubics. For $K<p\le(\log Y)/3$, Brun–Titchmarsh on the at most three unit classes gives $O(Y/(K\log Y))$. The medium and large square ranges in that proof apply before restricting the primes to any fixed progression. Summing the tails over finitely many $i$ proves the assertion. This does not require a squarefree-values theorem for a polynomial of degree $3r$.

For consecutive coordinates use $F_j(T)=(T+j)^3-n$. Two distinct translates cannot share a root. If they did, two cube roots of the same nonzero real number would differ by a nonzero real integer. The three roots have distinct imaginary parts. The same proof works for any distinct fixed shifts and either sign of the coordinates, with $b_i=-\sigma n$ for coordinates $\sigma(q+h_i)$.

## The local condition and the actual rank

The [checked selection modulo 1008](Dec26PrimeCoordinateSelection.lean) gives $s=\pm1$, $a=1$ for even $n$ or $a=2$ for odd $n$, and a reduced input class $b\bmod1008$ such that
$$
 q\equiv b\pmod{1008}\quad\Longrightarrow\quad q^3+sn=a^3M,\quad
 M\text{ odd},\quad M\bmod9\in\{7,8\},\quad M\bmod7\in\{1,2,5,6\}.
$$
Here $\sigma=-s$, and $n-(\sigma q)^3=(sa)^3M$. In particular $q$ is the prime itself. This works by choosing its class modulo $16,9,7$ separately. For odd $n$ the exact valuation three at two is essential. The theorem **local_pair** transfers the [integral local points](SylvesterIntegralCoordinate.lean) to the signed coordinate at every prime. The translates by $1008j$ preserve these local conditions, so the simultaneous sign argument applies. For just one coordinate, one can instead insist that $M$ be squarefree and coprime to any given finite set of primes. At additional primes $p\ge5$ there are at most three roots among the $p-1$ unit classes. Use the same squarefree tail estimate without any switches. The two possible classes of $M\bmod9$ both give root number $-1$ in the squarefree case.

The subgroup supported at $X=0$ and the origin at infinity on $E_d$ is a rational subgroup of order three. The [three-isogeny parity theorem](https://arxiv.org/pdf/1207.0431#page=2) identifies the parity of the $3^\infty$-Selmer corank with the root number. The [external finiteness theorem](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaFiniteness/Comparator.lean#L113) makes this corank equal the rational rank by the Kummer sequence. Thus odd parity gives positive rank for each selected fiber. Without that external input the same argument gives the asserted **Selmer corank parities**. No part of the argument infers the existence of an integral pair from rank alone.

## The exact integral target

For $D=n-z^3\ne0$ a finite rational point $(X,Y)$ on $E_D$ has $X\ne0$ and gives
$$
 x=\frac{36D+Y}{6X},\qquad y=\frac{36D-Y}{6X},
 \qquad x^3+y^3=D,\qquad x^2-xy+y^2=X/12.
$$
The inverse is $X=12D/(x+y),\ Y=36D(x-y)/(x+y)$. In particular the map is injective and positive rank supplies infinitely many pairs. [Lean proof with explicit rank hypothesis](Dec26IntegerCoordinateRank.lean)

**The pair is integral exactly when $X=12u$ for an integer divisor $u$ of $D$.** Necessity follows by factoring $D$. Conversely $s=x+y=D/u$ is integral. Since $3(x-y)^2=4u-s^2$, the square of the reduced denominator of $x-y$ divides three. Thus $x-y$ is integral, and reduction modulo two gives $x-y\equiv s\bmod2$. This proves integrality at two as well. Conversely every integer pair gives a curve point at $X=12u$ and $Y=36u(x-y)$. [Lean proof of both equivalences](Dec26IntegerCoordinateDivisor.lean)

For a fixed $D$ this leaves a finite search. Even the simultaneous odd-rank conclusion above does not show that one of the curves for a prescribed $n$ contains a rational point at one of its required abscissae. The prime-coordinate statement imposes an extra condition on $z$ which the original problem does not require.
