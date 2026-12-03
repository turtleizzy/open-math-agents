# What the cubic divisor estimates imply about inert prime factors

Fix a primitive irreducible binary cubic $F\in\mathbb Z[u,v]$ with no fixed prime divisor on integer pairs, and fix $a\in\{1,-1\}$ as a value class modulo three. There is a nonnegative weighted sequence on the integers $N\in(Z,2Z]$ in that class with the following three properties.

1. Its mass is $c_F Z/2+O_{F,A}(Z/(\log Z)^A)$ for every $A>0$, with $c_F>0$.
2. Its densities of multiples of squarefree $d$ are **the exact binary-cubic local densities** away from three. For every fixed $\varepsilon>0$, $A>0$, and $K\ge1$, the sum of the absolute remainders weighted by $K^{\omega(d)}$ through $d\le Z^{1-\varepsilon}$ is $O_{F,A,K,\varepsilon}(Z/(\log Z)^A)$.
3. Its mass on integers divisible by $p^2$ for some $p>Y$ is $O_F(Z/Y)$ for $Y\ge2$. Yet every integer with positive weight has at least one prime factor $p\equiv1\pmod3$, even after imposing squarefreeness and any roughness threshold.

This construction applies with the local densities for unrestricted pairs, or with those for primitive pairs. It identifies the missing information in a lower-bound argument that uses squarefree-divisor asymptotics with arbitrary logarithmic savings. The constants here may depend on the **fixed** cubic. The actual lattice count for the denominator gives a power saving in the aggregate remainder. This model proves neither the same power error nor a failure of inert-only rational representations.

## Matching the local factors

Let $t_p$ be the number of distinct zeros of $F$ in $\mathbb P^1(\mathbb F_p)$. For unrestricted pairs take $g(p)=(t_p(p-1)+1)/p^2$. This counts the $p-1$ nonzero vectors on each root line and the origin. Alternatively take $g(p)=t_p/(p+1)$ for pairs conditioned to be primitive at $p$. For either choice set $b(3)=0$, $b(p)=p g(p)$ for $p\ne3$, and extend $b$ completely multiplicatively with $b(1)=1$. The condition on fixed prime divisors gives $0\le b(p)<p$. Also $b(p)\le3$ and $b(p)=t_p+O(1/p)$ outside a finite set. Use $g(d)=b(d)/d$ on squarefree $d$ coprime to three.

Write $\chi$ for the quadratic character modulo three and $\lambda(N)=(-1)^{\Omega(N)}$ for Liouville's function. Set

$$w_a(N)=\mathbf 1_{N\equiv a\ (3)}\, b(N)\big(1-\lambda(N)\chi(N)\big).$$

For $3\nmid N$, the product $\lambda(N)\chi(N)$ equals $(-1)^{\sum_{p\equiv1\ (3)}v_p(N)}$. Therefore the model is supported on integers with an **odd** number of split prime factors counted with multiplicity. In particular it excludes even a product of any prescribed number of inert primes. This observation remains valid on both possible reduced residue classes of $N$.

## Divisor distributions on either residue class

For each fixed $F$ the four multiplicative functions $b,b\chi,b\lambda,b\lambda\chi$ have respective prime means $\rho=1,0,-1,0$. More explicitly, their prime sums weighted by $\log p$ are $\rho x+O_{F,B}(x/(\log x)^B)$ for any $B$. For all but finitely many primes, $t_p$ is the number of fixed roots of Frobenius. In the compositum of the normal closure and $\mathbb Q(\sqrt{-3})$, its class function is the transitive root permutation character. That character contains the trivial representation once. Its inner product with $\chi$ is zero by Frobenius reciprocity, since a cubic root field cannot contain the quadratic field of $\chi$. At primes $\lambda(p)=-1$. Now apply fixed-field effective Chebotarev and partial summation; a possible fixed exceptional zero contributes $O_F(x^{\beta_F})$, which can be absorbed into each of these fixed-field logarithmic errors. Replacing $t_p$ by $b(p)$ changes the weighted sum by $O(\log x)$ plus a fixed finite contribution. [Thorner and Zaman, Theorem 1.1](https://arxiv.org/pdf/1803.02823)

Apply de la Bretèche and Tenenbaum's Theorem 1.2 for any chosen prime-sum exponent $B$. Its condition (1.11) holds with $r=3$: the sums of $|f(p)|/p$ satisfy its upper bound by Mertens, and one can fix $1/2<\sigma<1$ with $b(p)<p^\sigma$ for every prime. For large $p$ this follows from $b(p)\le3$, and the finitely many remaining strict inequalities follow by taking $\sigma$ close to one. Thus $\sum_p (|f(p)|^2p^{-2\sigma}+\sum_{j\ge2}|f(p^j)|p^{-j\sigma})$ converges for all four functions. Formula (1.10) for the expansion coefficients contains $1/\Gamma(\rho-j)$, so no coefficient survives for $\rho=0,-1$, and only $j=0$ survives for $\rho=1$. Since $B$ can be increased at will, the four summatory functions are respectively $c_F x,0,0,0$ with errors $O_{F,A}(x/(\log x)^A)$. The constant $c_F=\prod_p (1-1/p)/(1-b(p)/p)$ is positive. Its logarithm converges because $\sum_p (b(p)-1)/p$ converges by the prime-sum estimate, and the remaining terms converge absolutely. [De la Bretèche and Tenenbaum, Theorem 1.2 and formulas (1.9)–(1.12)](https://arxiv.org/pdf/2010.12929)

On the support of $b$, the indicators of the two classes modulo three are $(1\pm\chi)/2$. Complete multiplicativity now gives, for $d\le Z^{1-\varepsilon}$ prime to three,

$$\sum_{Z<N\le2Z,\ d\mid N} w_a(N)=\frac{c_F Z}{2}\frac{b(d)}{d}
 +O_{F,B,\varepsilon}\left(\frac{Z b(d)}{d(\log Z)^B}\right).$$

Indeed substitute $N=dm$, use the summatory estimates in the class $a d^{-1}\pmod3$, and use $Z/d\ge Z^\varepsilon$. For squarefree $d$, the main density is $g(d)$ including the exact $O(p^{-2})$ parts of the individual local factors. Summing the errors with $K^{\omega(d)}$ costs at most $O_K((\log Z)^{3K})$ by the Euler product over primes. Increasing $B$ proves the claimed remainder. In particular any marked-prime divisibility sum that uses only these squarefree-divisor data at this precision is reproduced by the model. The model need not reproduce the individual densities for multiples of $p^2$.

For its square tail, use $w_a\le2b$ and $\sum_{m\le x}b(m)\ll_F x$ for all $x\ge1$. Complete multiplicativity bounds the mass of multiples of $p^2$ by $O_F(b(p)^2 Z/p^2)$ for $p\le\sqrt{2Z}$. Sum over $p>Y$ using $b(p)\le3$. There is no condition connecting $Y$ and $Z$ in this estimate.

## Which parity information would distinguish the integer parameters?

For positive, squarefree, $Y$-rough denominator values at most $U$, sieve away every split prime up to $\sqrt U$. A surviving integer has either zero or one split prime. Its inert-only indicator is then exactly $(1+\lambda(N)\chi(N))/2$. Thus a lower bound for the Liouville-character sum on **that sifted geometric family** strictly above the negative of its unsigned mass, by enough to dominate the square tail, suffices. The artificial sequence attains this negative extreme identically. Congruence modulo three determines the parity of the number of inert factors and supplies no such bound for the number of split factors.

Helfgott's Main Theorem (5.1) gives Liouville cancellation on actual primitive pairs for each fixed irreducible cubic, in convex regions of area at least $X^2/(\log X)^A$ and lattice cosets of index $O((\log X)^A)$. Its stated error relative to the unsieved number of pairs is $O_{F,A,\epsilon}((\log\log X)^4(\log\log\log X)^\epsilon/\log X)$. It gives no estimate at this precision on the rough, split-sieved family with polynomial-size moduli and variable coefficients. The same paper identifies a Type II bilinear hypothesis in its proof. [Helfgott, §§3 and 5](https://arxiv.org/pdf/math/0501177)

There is a separate limitation on imposing inertness by a fixed auxiliary splitting field. Outside any fixed finite set there are positive-density primes completely split in the compositum of the root field's normal closure, $\mathbb Q(\sqrt{-3})$, and every fixed finite collection of auxiliary normal closures. Each such prime is $1\pmod3$ and has simple projective roots of $F$. A simple root admits primitive lifts of valuation exactly one by changing its affine coordinate modulo $p^2$. An initial parameter progression of modulus prime to $p$ is compatible by CRT, and a numerator with nonzero projective resultant is a unit there at all primes away from that resultant. Consequently the splitting behavior of roots on the whole parameter family cannot by itself exclude split prime divisors. Selecting a suitable individual parameter remains a different problem.
