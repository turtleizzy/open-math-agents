# A large prime factor in the order of the reduced marked fiber

For fixed positive $N$, the number of primes $q>3$ for which **some** nonsingular $j=0$ curve $Y^2=X^3+b$ over $\mathbb F_q$ has $N$ points is at most $1+6\tau(N)$. Here $\tau$ denotes the divisor function. The coefficient $b$ can vary arbitrarily with $q$.

For $q\equiv2\pmod3$ there is only $q=N-1$. For $q\equiv1\pmod3$, take an order-three multiplicative character $\chi$ and the quadratic character $\eta$ of $\mathbb F_q$, extended by zero at zero. Set
\[
   J=\sum_t\chi(t)\eta(1-t),\qquad \theta=\chi(-b)\eta(b)J\in\mathbb Z[\zeta_3].
\]
The number of cube roots of $z$ is $1+\chi(z)+\overline{\chi(z)}$, including at zero. Summing $\eta(z+b)$ against this count and substituting $z=-bt$ gives $N=q+1+\theta+\overline\theta$. The norm of $J$ is $q$, the elementary nontrivial Jacobi sum identity. In detail, after writing $u=vz$ in $J\overline J$, for $z\ne0,1$ the inner sum over $v\ne0$ is
\[
   \sum_{v\ne0}\eta((1-vz)(1-v))=-\eta(z)-1 .
\]
Indeed $v\mapsto(1-vz)/(1-v)$ permutes $\mathbb F_q\setminus\{1\}$ onto $\mathbb F_q\setminus\{z\}$, and deleting $v=0$ removes a term 1. At $z=1$ the inner sum is $q-2$. Both $\chi$ and $\chi\eta$ are nontrivial and have zero complete sum. Summing with weight $\chi(z)$ gives $|J|^2=q$. Thus
\[
    N=\operatorname{Norm}(1+\theta),\qquad q=\operatorname{Norm}(\theta).
\]
The Eisenstein integers have six units. Their number of ideals of norm $N$ is at most $\tau(N)$: a split prime of exponent $v$ contributes $v+1$ choices, a ramified prime contributes one and an inert prime contributes at most one. This bounds the number of possibilities for $1+\theta$ by $6\tau(N)$ and proves the claim. [Classical Jacobi norm identity in Mathlib](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/JacobiSum/Basic.html#jacobiSum_mul_jacobiSum_inv)

Consequently, there is an absolute $c>0$ with the following property. Suppose that for fixed choices in a construction and arbitrarily large $Q$, one obtains $\gg Q^{2/3}/(\log Q)^D$ different primes $q\asymp Q$ and good Mordell fibers, where $D$ is fixed. For all but $o(Q^{2/3}/(\log Q)^D)$ of these primes the fiber order has a prime divisor $\ell>c(\log Q)^3$. Hasse gives $N\le2Q$ if $q\le Q$ and $Q$ is sufficiently large; a fixed multiple of $Q$ suffices for $q\asymp Q$.

Here is a uniform count. Set $L=\log Q$, $l=\log L$, $y=c L^3$ with $0<c<1$, and $s=2/3-1/(3l)$. Weighted Rankin gives
\[
 \sum_{N\le2Q,\,P^+(N)\le y}\!\tau(N)
 \le(2Q)^s\prod_{p\le y}(1-p^{-s})^{-2}.
\]
For $1/2\le s\le2/3$, the logarithm of the product is at most $C y^{1-s}/\log y$ for an absolute $C$ and $y$ sufficiently large. This follows by $-\log(1-p^{-s})\ll p^{-s}$, Chebyshev's bound $\pi(t)\ll t/\log t$ and partial summation, splitting the sum at $\sqrt y$. For all sufficiently large $Q$ at fixed $c$, $y^{1-s}\le e c^{1/3}L$ and $\log y\ge2l$. Choosing $c$ sufficiently small gives a total bound $O(Q^{2/3}\exp(-L/(6l)))$, smaller than the claimed supply. The same estimate bounds the unweighted smooth count. Heath-Brown and Moroz's translated cubic theorem counts distinct primes of size comparable to $X^3$ and gives the required exponent $2/3$ with a fixed log loss. [Heath-Brown–Moroz, Theorem 2](https://ora.ox.ac.uk/objects/uuid%3Af9bbed32-c170-427e-b683-8fd72a426827/files/m98f5c889f0f41496bdbd5f3cfca2b711#page=2)

For a good prime marking whose reduction has exact order three, this large $\ell$ is different from $q$. Indeed $3\mid N$ while $N<2q$ for large $q$, ruling out $q\mid N$. A point of order $\ell$ therefore lifts from the reduction to rational $\ell$-torsion over $\mathbb Q_q$. Adding it to the old boundary marking at $q$, while retaining the rational marking elsewhere, produces one everywhere-integral tuple passing every multiplication cover of order prime to $\ell$ translated by the marking. The proof and its projective Brauer consequence are in [the mixed-order argument](radial_mixed_order_descent.md). The estimate tolerates a fixed progression on $q$, including complete splitting in a specified finite abelian extension when that progression is imposed using its conductor.

The [Lean Jacobi-sum certificate](MordellJacobiOrder.lean) checks the twisted sum, the product with its inverse-character sum and the resulting norm identity for the actual point count, given the elementary square- and cube-root multiplicity formulas. The ideal count, the smooth-number estimate and their application to the varying fibers are mathematical arguments here.

## A version using only rough values of the tangent cubic

For every fixed nonzero admissible $n$, there are arbitrarily large $X$ and $\gg_n X^2/(\log X)^3$ primitive parameter pairs giving rational marks $T$ on distinct radial flex planes up to bounded multiplicity, with squarefree exact denominator $D\asymp_n X^3$. For each mark there is **one everywhere-integral adelic point on its radial fiber** surviving the $T$-translated multiplication cover for every $m$ coprime to a product of at most 42 primes $\ell$, all $\gg_n (\log X)^3$. This conclusion uses the elementary rough-value sieve and the preceding Eisenstein count. It does not require prime values of a cubic polynomial.

Use the fixed normalized tangent chart from the general prime-denominator construction with coprime endpoint coefficients of its homogeneous irreducible denominator $F$. Choose its center in the good open used in [the radial reduction argument](radial_mixed_order_descent.md). The four output cubics have no common projective root. At a root of the denominator the usual tangent parametrization would have zero numerator vector only if its degree-two and degree-three terms along that line both vanished, forcing a line component in the nodal cubic. For primitive parameters the content of all output coordinates is consequently bounded by a fixed resultant, since two homogeneous coordinate combinations with no common geometric root give Bézout bounds on powers of both input coordinates. [Uniform tangent chart](prime_progressions_uniform.md)

The standard dyadic sieve box may be kept without introducing local conditions. Let $a=F(1,0)$, $d=F(0,1)$, so $a d\ne0$ and $\gcd(a,d)=1$. Choose a sufficiently large positive multiple $k$ of $|a|$ and replace $F(i,j)$ by $F(i+kj,j)$. This unimodular change preserves primitivity of the input pair and gives coprime endpoint coefficients $a,F(k,1)$ because $F(k,1)\equiv d\pmod a$. For $X\le i,j<2X$, the transformed direction is uniformly close to $(1:0)$ as $k$ is made large, so $|F(i+kj,j)|\asymp_{F,k}X^3$ on the whole box.

On arbitrarily large scales $X=Z^{98}$ the elementary lower sieve gives $\gg_F X^2/(\log X)^3$ parameter pairs with every prime factor of $F$ exceeding $X^{1/14}$. The local sieve dimension is at most three by the projective-root bound. The explicit remainder for the lower census is $O_F(Z^{195})$, smaller than the lower main term. A nonprimitive pair in this count has a common prime factor above $X^{1/14}$. Since the coordinates lie in a box of size $O_F(X)$, deleting such pairs costs $O_F(X^{2-1/14}+X\log X)=o_F(X^2/(\log X)^3)$. Each remaining pair has exact denominator $|F|$ for large $X$ by the content bound and roughness. Its number of prime factors counted with multiplicity is at most 42 for large $X$, since $|F|\ll_F X^3$. [Lower-sieve census and explicit remainder](SquarefreeSieveTowerBound.lean) · [Input from Mertens' theorem](SquarefreeMertensReference.lean)

Squarefreeness may be imposed at the same time. Outside the fixed discriminant and leading coefficient, at most three projective root classes lift modulo $p^2$. Primitive pairs in each such class have slope spacing $\gg p^2/X^2$. Every repeated factor has $X^{1/14}<p\ll_F X^{3/2}$. The cost summed over these primes is $O_F(X^{3/2}+X^{2-1/14})$, again negligible. [Large-square deletion](SquarefreeRoughTail.lean)

Let $\mathcal B$ consist of the primes $p>3$ admitting any good Mordell fiber with order having all prime factors $\le c(\log p)^3$. The previous count, applied up to $t$ for large $t$, gives
\[
  \#\{p\le t:p\in\mathcal B\}\ll t^{2/3}\exp\big(-\log t/(C\log\log t)\big).
\]
In particular $\sum_{p\in\mathcal B,\ p>Y}1/p\ll Y^{-1/3}$ by partial summation. At every prime $p\gg_F1$, primitive pairs with $p\mid F(u,v)$ lie on at most three projective-root lattices. Each root lattice contributes $O_F(1+X^2/p)$ primitive pairs: the distinct ratios of coordinates in a positive box are separated by $p/O_F(X^2)$, and the projective root at infinity satisfies the same determinant divisibility. Apply the spacing bound directly in the $(i,j)$ coordinates of the unimodularly transformed cubic. [Primitive determinant spacing](SquarefreeCubicSpacing.lean)

It follows that removing every pair having an exceptional factor $p>X^{1/14}$ costs at most
\[
 O_F\left(X^2X^{-1/42}+
        X^2\exp\big(-\log X/(C'\log\log X)\big)\right)
 =o_F\big(X^2/(\log X)^3\big).
\]
At each $p\mid D$ the reduction is therefore good and its rational group contains an element of prime order $\ell_p>c(\log p)^3\ge(c/14^3)(\log X)^3$. The old marking reduces to a nonorigin point of the boundary, so $3\mid\#E(\mathbb F_p)$, and $\ell_p\ne p$ as above. Lift the selected point to local torsion, add it to $T$ at $p$, and use $T$ at every place not dividing $D$. This gives the advertised single integral tuple with exceptional multiplier primes among the at most 42 choices $\ell_p$. Distinct primitive parameter pairs in the cone give distinct points except for the finite normalization exceptions, and each radial fiber cuts this fixed irreducible nodal cubic in at most three points. As in the prime case the marking is nontorsion by its nonorigin boundary reduction.

There is a second, polynomial range if the adelic point is allowed to depend on $m$. At each $p\mid D$ let $L_p=\exp(E(\mathbb F_p)/K(\mathbb F_p))$. This group has at most two generators and order $\#E(\mathbb F_p)/3$, so $L_p\ge(\sqrt p-1)/\sqrt3$ by Hasse. The single rational covering $R\mapsto T+[m]R$ can reach an everywhere-integral tuple exactly when $L_p\nmid m$ for all $p\mid D$: choose local lifts independently there, and use $T$ at all other places. In particular *every* $m<(X^{1/28}-1)/\sqrt3$ passes on the same individual fiber, possibly with a different tuple for each $m$. This assertion only needs roughness of $D$ and good reduction at its prime factors.

For the prime source this bound on separate orders improves to $q^{2/3-\delta}$ for almost every marking counted in the fixed HBM box, with any fixed $0<\delta<1/3$. Indeed, write $E(\mathbb F_q)$ with invariant factors $d_1\mid d_2$. If $d_1>Q^{1/3+\delta/2}$ then $d_1^2\mid N$. Counting eligible $N\ll Q$ with a square divisor $d^2$, $d>Q^{1/3+\delta/2}$, costs $\ll Q^{2/3-\delta/2}$. The Eisenstein multiplicity $1+6\tau(N)=Q^{o(1)}$ keeps this negligible relative to the HBM order of magnitude. At the surviving markings, $L_q\ge d_2/3=N/(3d_1)\gg q^{2/3-\delta/2}$, giving the claim for large $q$. This new exclusion can be imposed along with the large-prime-factor condition above. Applying the identical sparse-set deletion to all large denominator primes in the rough-box argument gives $L_p\gg p^{2/3-\delta/2}$ there and all $m\le X^{1/21-\delta}$ pass on each selected fiber. The savings in these exponents concern separate adelic tuples.
