# Cubic residue relations for denominators

Let $D$ be an odd integer with $D\equiv\pm2\bmod9$, and let $x^3+y^3=D$ with $x,y\in\mathbb Q$. Their positive reduced denominators are equal, say $t$. Call a prime split if it is $1\bmod3$ and inert if it is $2\bmod3$.

**Theorem.** Suppose $t$ is odd. Take any finite list of inert primes $q_i$, each dividing $t$ or dividing the cubefree part of $D$. Repetitions are allowed. Then for some split prime $p\mid D$,
$$
               2\prod_iq_i\quad\text{is a noncube modulo }p .
$$
The prime $p$ may depend on the list. The empty list recovers the [obstruction at two](Dec26DyadicObstruction.md). In terms of cubic characters at the split primes of $D$, the vector for two lies outside the span of the vectors for all the indicated inert primes. The proof [in Lean](Dec26InertRelations.lean) uses the explicit condition that $q\mid d$ for every integer factorization $D=s^3d$. This formulation removes any ambiguity about primes with high multiplicity.

If there is just one split prime $p$ dividing $D$, every indicated inert prime $q$ must itself be a cube modulo $p$. Indeed a nontrivial element of a cyclic group of order three generates the group, so $2q$ or $2q^2$ would be a cube. The [single-prime consequence](Dec26SingleSplit.lean) uses the [kernel of an order-three character](Dec26Image63Kernel.lean).

## Proof

Choose $\omega$ with $\omega^2+\omega+1=0$. For a split prime $p$, choose a multiplicative character $\chi$ of order three from $\mathbb F_p$ into $\mathbb Z[\omega]$, with value zero at zero. The [Jacobi sum](Dec26CubicJacobi.lean) $J=J(\chi,\chi)$ has norm $p$ and its $\omega$ coefficient is divisible by three. For any inert $q$ and any reduction $f$ into a field of characteristic $q$,
$$
            f(J)^{(q^2-1)/3}= f(\chi(q)).
$$
To see this, the reduction of a nontrivial cube root of unity is still nontrivial since $q\ne3$. Pass to a field admitting a primitive additive character of $\mathbb F_p$. The Gauss sum $G$ for the reduced multiplicative character satisfies $G^3=p f(J)$. Twice applying Frobenius yields $G^{q^2}=f(\chi(q^2))^{-1}G=f(\chi(q))G$. Now $G\ne0$ and $q-1$ divides $(q^2-1)/3$, giving the formula. Lean uses Mathlib's Gauss sum and Jacobi sum identities. [Frobenius computation](Dec26CubicFrobenius.lean) · [Passage to the reduction field](Dec26CubicReciprocity.lean)

Write $x=a/t,\ y=b/t$. First assume $a,b$ are coprime. The same normalization as in the argument at two gives a primitive Eisenstein integer $C$, with $3\mid\operatorname{im}(C)$, coprime to its conjugate and satisfying
$$
     N(C)L=Dt^3,\qquad \gcd(N(C),3L)=1,\qquad
     L\mid9\operatorname{im}(C^2).
$$
Here $\operatorname{im}(r+s\omega)=s$. If $3\nmid a+b$, take $C=-b+(a-b)\omega,\ L=a+b$. Otherwise write $a+b=3s$ and take $C=(a-s)+s\omega,\ L=9s$.

For the list starting with two and followed by the $q_i$, suppose the product is a cube at every split prime dividing $D$. The product of the indicated cubic symbols of $J$ is then one for each such prime. The same holds for $\overline{J}$. Remove factors of $C$ of norm $p$ for primes $p$ common to $D$ and $N(C)$, choosing $J$ or $\overline J$ at each step. No inert prime divides this primitive norm. The remainder has cube norm and is a sign times a cube because of primitivity and the coefficient condition at three. Its product of symbols is again one. This proves the product relation for $C$ itself. [Symbols](Dec26InertSymbol.lean) · [Products](Dec26SymbolProduct.lean) · [Factors](Dec26SymbolNorm.lean) · [Descent](Dec26SymbolDescent.lean)

Each $q_i$ divides $L$ and therefore divides $\operatorname{im}(C^2)$. Thus $C^2$ reduces to a nonzero rational scalar and the symbol of $C^2$ is one. The symbol of $C$ also equals one since it has order dividing three. The product relation forces the symbol of $C$ at two to be one. Its exponent is $(2^2-1)/3=1$, so the $\omega$ coefficient is even. In either normalization, $a+b$ is even, contradicting $D,t$ odd. [Coordinate calculation](Dec26SymbolCoordinates.lean)

Finally, if a prime divides both $a,b$ it does not divide $t$ in reduced form. Its cube divides $D$. Cancel the common prime from $a,b$ and its cube from $D$ and repeat. The list stays valid by the condition on the cubefree part. This proves the theorem without squarefreeness assumptions.

## An unbounded separation from the norm obstruction

The [first example](Dec26RelationExample.lean) is
$$
 D=2135=5\cdot7\cdot61=(23/2)^3+(17/2)^3.
$$
There are integral pairs over all $\mathbb Z_p$. The number $2$ is a noncube at both split primes $7,61$, while $2\cdot5^2$ is a cube at both, with roots $1,11$ respectively. Hence every rational pair has even denominator.

More generally let $m$ be any odd inert prime and $k$ odd with $m\nmid k$. The [family](Dec26RelationFamily.lean)
$$
 D=m(16m^2+27k^6)
   =\left(\frac{4m+3k^3}{2}\right)^3+\left(\frac{4m-3k^3}{2}\right)^3
$$
has $D\equiv2\bmod9$ and $m$ divides $D$ exactly once. At every split prime dividing $D$ the quantity $2m^2$ is the cube of $-3k^2/2$. Thus the minimum denominator is exactly two.

For $m=5$ and $k\equiv1\bmod490$, the residual is congruent to $2135$ modulo $49$ and hence divisible by seven exactly once. It is locally integrally soluble everywhere by the [local pair theorem](FixedCoordinateLocal.lean) applied to its negative. As $2$ is a noncube modulo seven, the residual cannot be a rational norm from $\mathbb Q(\sqrt[3]2)$. The [unbounded example theorem](Dec26NonNormFamily.lean) checks these properties simultaneously. A combined audit checked 541 proof declarations across 38 research modules with only propext, Classical.choice and Quot.sound allowed.

These are necessary conditions on the slice at a chosen third coordinate. The theorem gives no guarantee that another coordinate with an integral pair exists at a prescribed level.
