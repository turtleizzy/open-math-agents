# Square denominators with prescribed prime exclusions

Fix a nonzero integer $n$ and any finite set of primes $S$. There are infinitely many representations of $n$ by three rational cubes with exact common denominator $R^2$, where $R$ is positive and squarefree. The following two conditions specify precisely which primes in $S$ must be retained by this construction.

- $2\mid R$ exactly when $v_2(n)\in\{1,2\}$.
- $3\mid R$ exactly when $v_3(n)\in\{0,1\}$.

All other primes in $S$ can be excluded, as can all other prime factors of $n$. Thus if $9\mid n$ and $n$ is odd or divisible by eight, the exact square denominator can avoid every prescribed prime simultaneously. For every hard level $n\equiv3,6\bmod9$, this family attains the smallest positive even denominator valuation at three. The local necessity is specific to this family. For example $3$ itself has an ordinary integer representation. [Universal square construction](universal_exact_square_denominator.md) · [Independent three-adic classification and multiple-of-nine identity](quartic_linear_square_pole.md)

## Computing the local denominators

Take $a\in\mathbb Q^\times$, $H=n-9a^3\ne0$, $s=18a^3/H$, and multiply the three polynomials
$$
 1+6s+9s^2+3s^3,\qquad -6s-9s^2-3s^3,\qquad -1-6s-3s^2
$$
by $a/s$. Their cubes sum to $9a^3(1+2/s)=n$. Write $w=v_p(a)$, $t=v_p(n)$, $j=v_p(s)$, and $\mu_p$ for the minimum of the three coordinate valuations. The exponent of $p$ in the common denominator is $\max(0,-\mu_p)$.

At each prime the first two unscaled coordinates add to one. If $j\ge0$ their minimum, together with the third coordinate, is zero. For $j<0$ a cubic leading term reaches the minimum, with valuation $3j$ at two and at primes above three, and $1+3j$ at three. Hence
$$
 \mu_p=w-j+\min(0,3j)\quad(p\ne3),\qquad
 \mu_3=w-j+\min(0,1+3j).
$$

At two, if $3w<t$ one gets $j=1$ and $\mu_2=w-1$. If $3w>t$ then $j=1+3w-t$ and $\mu_2=t-1-2w$. For $t=1,2$ these are always negative, and $w=-1$ gives $\mu_2=-2$. For $t=0$ or $3$, choose $w=t/3$ and prescribe the odd unit of $a/2^w$ modulo four so that $v_2(H)=t+1$. The cube map on odd residues modulo four is the identity, so this is possible and $j=0$ gives $\mu_2=w\ge0$. For $t>3$ take $w=1$, giving $\mu_2=0$.

At three, $2+3w<t$ gives $j=0$ and $\mu_3=w$; $2+3w>t$ gives $j=2+3w-t$ and $\mu_3=t-2-2w$. If $t=0,1$ these are strictly negative, and $w=-2$ yields $\mu_3=-2$. When $t\ge2$ choose $w=0$. For $t=2$ take the unit of $a$ opposite to $n/9$ modulo three, giving $j=0$. For $t>2$ one has $j=0$ for either unit of $a$.

## How many other primes are needed

Choose $c=2^{w_2}3^{w_3}$ using the valuations just specified, then set $a=cA$. Take the integer $A>0$ in a unit class imposing the finitely many conditions at two and three. For every additional excluded $p\ge5$, require $A\not\equiv0$ and $n-9c^3A^3\not\equiv0\pmod p$. At most four residues are forbidden and $p\ge5$, so CRT gives a single allowable progression. Include the prime divisors of $n$ greater than three.

For $p\ge5$ dividing $A$ outside this modulus, $p\nmid n$, so $j=3v_p(A)$ and $\mu_p=-2v_p(A)$. For $p\ge5$ dividing $H$ one has $p\nmid A$, $j=-v_p(H)$ and $\mu_p=-2v_p(H)$. All other primes above three contribute zero. Clearing the powers of two and three from $H$ therefore gives
$$
 R=2^{[v_2(n)=1\ \mathrm{or}\ 2]}\,
   3^{[v_3(n)=0\ \mathrm{or}\ 1]}\,
   A\,|H|_{>3},
$$
where $|H|_{>3}=\prod_{p>3}p^{v_p(H)}$ is an integer. The valuations of $H$ at two and three are fixed in the chosen progression.

After writing $A=A_0+M u$, the variable part $A\,|H|_{>3}$ is, up to sign, an integral polynomial $G(u)$ of degree four. To see integrality of coefficients, increase the 2- and 3-parts of $M$ beyond the fixed valuations of the cleared $H$ and the denominators of its coefficients; dividing by the prescribed constant then preserves all coefficients. Its values are units at the primes of $M$. Elsewhere its reduction has at most four roots by the two coprime factors $A$ and $n-9c^3A^3$. Its characteristic-zero discriminant is nonzero since $n\ne0$. It has two irreducible factors when $3n$ is not a rational cube, and three otherwise. The polynomial is eventually monotone in absolute value and $|G(u)|\asymp_{n,S}u^4$.

Booker and Browning, Theorem 1.1 and Table 1 for degree four, thus give $\gg_{n,S}Y^{1/4}/(\log Y)^\kappa$ distinct squarefree roots $R\le Y$ in which all the additional primes number at most **10** for $\kappa=2$ or **12** for $\kappa=3$. At every hard level one has $\kappa=2$ by the valuation of $3n$. The primes counted here exclude two and three. Their proof also permits all these additional primes to exceed $Y^\delta$ for some fixed $\delta>0$ and large $Y$ at fixed $n,S$; this follows by decreasing their roughness exponent under $Y\asymp u^4$. [Booker and Browning, Theorem 1.1 and Table 1](https://arxiv.org/pdf/1511.00601#page=2)

A different choice makes $A$ a prime $q$ in the chosen progression. Helfgott's squarefree theorem for cubic polynomials at primes gives $\gg_{n,S}Y^{1/4}/\log Y$ distinct squarefree $R\le Y$ with this designated prime factor $q\asymp R^{1/4}$. For the progression version, impose the remaining square exclusions through a fixed cutoff by the prime number theorem in progressions. Beyond it, the large-square-divisor tail for the fixed separable cubic is $o(1)$ in upper relative density as the cutoff tends to infinity, before restricting to the progression. The fixed factors at two and three have already been removed. All remaining local density factors are positive and their product converges. The bound on the number of additional primes and the designated prime assertion use separate applications. The local computations and these two sieve applications are written proofs. [Helfgott, main theorem and its large-square-divisor estimate](https://arxiv.org/pdf/1112.3820) · [Progression argument for the cubic tail](prime_coordinate_cube_shifts.md)
