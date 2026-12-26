# Cubic reciprocity on integral and rational triples

Let $n\equiv\pm3\bmod9$ and suppose
$$a^3+b^3+z^3=nt^3,\qquad 3\nmid t,\qquad \gcd(n,a^2-ab+b^2)=1.$$
Set $\omega^2+\omega+1=0$ and $C=-b+(a-b)\omega$. The [homogeneous theorem](Dec26RationalReciprocity.lean) gives the product law
$$\prod_{q^e\parallel |n|} A_q(C)^e=1.$$
Every $A_q$ is a cube root of unity in $\mathbb Z[\omega]$. The theorem allows repeated factors in $n$, common factors among the three numerators, and common factors of the level and the denominator. One can use any order of the prime list, with multiplicity.

The calculation at $t=1$ corresponds to the [cubic reciprocity condition of Booker and Sutherland, §3](https://arxiv.org/pdf/2007.01209#page=8). Their symbol can vanish when the arguments are not coprime. Here the coprimality hypothesis selects the nonvanishing case. The proof below also explains why a prime of the denominator need not occur in the product.

## The three local rules

Write $C=r+s\omega$. One has $N(C)=a^2-ab+b^2$, $3\mid s$, and $3\nmid N(C)$. For $q\ne3$ use any homomorphism $f$ from the Eisenstein integers to a field of characteristic $q$. The rules are

| Prime | Value rule |
|---|---|
| $q=3$ | $s\equiv 3r\,\operatorname{im}(A_3)\pmod9$ |
| $q\equiv2\bmod3$ | $f(A_q)=f(C)^{(q^2-1)/3}$ |
| $q\equiv1\bmod3$ | $f(A_q)\,(N(C)f(C))^{(q-1)/3}=1$ |

Here $\operatorname{im}$ means the coefficient of $\omega$. These values multiply when the arguments multiply. At three the coefficients of cube roots add modulo three and the two cross terms from $s$ are handled modulo nine. At the other primes multiplication follows from the field formulas. The values of a rational scalar prime to the modulus are one, and conjugating the argument conjugates the value.

For a split prime $p$ and a cubic character $\chi$ of order three modulo $p$, let $J=J(\chi,\chi)$. Its norm is $p$, its second coefficient is divisible by three and $A_q(J)=\chi(q)$ for all $q\ne p$. At three this is the [explicit supplementary law](Dec26Image63Supplement.lean). The field formulas come from [two applications of Frobenius](Dec26CubicReciprocity.lean) and [one application](Dec26Image63Split.lean), respectively.

[Ramified rule](Dec26RamifiedSymbol.lean) · [Split rule](Dec26SplitSymbol.lean) · [Local values](Dec26CubicLocal.lean) · [Product](Dec26CubicBalance.lean)

## From local values to the product

For any Eisenstein integer $C$ satisfying the conditions at three, take a list of primes with product $M$ coprime to $N(C)$. If $M$ is a cube modulo each split prime dividing $N(C)$, the product of values for the list is one. In the [proof by descent](Dec26PrimaryReciprocity.lean), first remove any ordinary prime common to both coefficients. For a primitive argument a nonunit norm has a split prime divisor $p$. A Jacobi generator $J$ or its conjugate divides $C$. Its contribution is trivial by $\chi(M)=1$, and division preserves the normalization at three. Continue to a unit, which must be a sign. For an integral triple every prime of $N(C)$ divides $n-z^3$. Thus the test holds for $M=|n|$. [Integral theorem](Dec26TripleReciprocity.lean)

For the rational version, write $t=gu,\ z=gv$ with $\gcd(u,v)=1$. Put $D=nu^3-v^3$. Every prime $p\mid D$ is prime to $u$, so $n$ is a cube modulo $p$. The residual equation is
$$N(C)(a+b)=Dg^3.$$
A common factor of $a,b$ cancels against $g$ or contributes its cube to $D$. After these cancellations, $N(C)$ and $a+b$ are coprime. Remove Jacobi factors over primes common to $N(C)$ and $D$. The remaining norm is a cube. Coprimality with the conjugate and the normalization at three show that the remaining element is a sign times a cube. Such a cube contributes one at every prime. This handles the primes introduced by $g$.

[Cube calculation](Dec26CubicTrivial.lean) · [Relative descent](Dec26RelativeNorm.lean) · [Cancellation](Dec26PairBalance.lean) · [Homogeneous theorem](Dec26RationalReciprocity.lean)

## Consequences

* If each prime other than three dividing $n$ also divides $z$, the assumptions above imply $a\equiv b\bmod9$. Indeed those primes divide $a+b$, so $C^2$ is a rational scalar modulo each of them. Only the factor at three remains. In particular, $a^3+b^3+z^3=3t^3$ with $3\nmid t$ implies $a\equiv b\equiv z\bmod9$ with no further restriction. [Cassels congruence](Dec26Cassels.lean)
* For $a^3+b^3+z^3=6t^3$, $3\nmid t$ and at least one odd numerator, $a\equiv b\bmod9$ holds **if and only if** $2\mid z$. Indeed $A_3=1$ exactly when $9\mid a-b$ and $A_2=1$ exactly when $2\mid a-b$. The two factors multiply to one. The odd-numerator condition is automatic for $t=1$. [Level six](Dec26SixCongruence.lean)

These necessary tests hold already on rational points with the specified local conditions. They do not turn a rational point into an integral one. The [least-denominator results](Dec26Image63Frequency.md) instead use an additional descent on a selected residual. A combined Lean 4.33.1 audit of the two developments checked 515 declarations in 42 research modules using only propext, Classical.choice and Quot.sound. The analytic estimates and external rank theorems in the latter note are separate written inputs.
