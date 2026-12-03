# Every integer is a sum of three rational cubes with an exact square denominator

For any $n\in\mathbb Z$, set $K=648n-1$ and $D=36K^2$. Then

$$
(x,y,z)=\frac1D\left(K^3+12K^2+36K+24,\quad
 -12K^2-36K-24,\quad -K^3-12K^2-12K\right)
$$

satisfies $x^3+y^3+z^3=n$. The individual reduced denominators are $36K^2$, $K^2$, and $36|K|$ respectively. Their least common multiple is exactly $(6|648n-1|)^2$. This includes zero, negative integers, and the two classes modulo nine excluded for integer triples. The construction provides the twist $n(6|648n-1|)^6$ with a primitive square denominator at the level $n$. Removing that denominator is the outstanding integer-representation step. [Lean certificate for the identity, all three reduced denominators, and their least common multiple](UniversalExactSquareDenominator.lean)

The construction specializes the height-two section of the affine pair-sum pencil. In that section's notation take $r=1/18$ and $L=1/s$. Clearing its denominators gives the following polynomial identity. [Affine pair-sum generator](affine_pair_pencil.md#integral-specializations-of-the-height-two-pencil)

$$
 (1+6s+9s^2+3s^3)^3+(-6s-9s^2-3s^3)^3+(-1-6s-3s^2)^3
 =9s^2(2+s).
$$

Divide all three coordinates by $18s$ and take $s=2/K$. This gives the displayed triple. The first numerator reduces to $K^3$ modulo $6$ and to $24$ modulo $K$. Since $\gcd(6,K)=1$, the first coordinate already has denominator $D$. The second coordinate simplifies to $-216n(K+2)/K^2$, and the third to $-(K^2+12K+12)/(36K)$. Their reduced denominators follow from $K+1=648n$ and $\gcd(6,K)=1$.

## Varying the square root at a fixed target

For $n\ne0$ choose a positive integer $a$ coprime to $6n$, put $k=648n-a^3\ne0$, and use $s=2a^3/k$ and the scale $a/(18s)$. The resulting triple still has cube sum $n$. The positive common denominator and first numerator are

$$
 D_a=(6ak)^2,\qquad X_a=k^3+12a^3k^2+36a^6k+24a^9 .
$$

The other two numerators are $-12a^3k^2-36a^6k-24a^9$ and $-k^3-12a^3k^2-12a^6k$. At a prime dividing $6a$ the first numerator reduces to $k^3$ if the prime divides $6$ or $a$. At a prime dividing $k$ it reduces to $24a^9$. The bounds on $a$ imply $\gcd(k,6a)=1$, so $D_a$ is exact.

For any fixed finite set of primes $S$ disjoint from $\{2,3\}$, there are $\gg_{n,S} Y^{1/4}$ distinct squarefree roots $6a|648n-a^3|\le Y$ prime to every element of $S$. To see this, put $B(a)=a(648n-a^3)$. Use $a\equiv1$ modulo every prime of $6n$. At any additional $p\in S$ choose a nonzero residue avoiding $a^3=648n\bmod p$. At most four residues are forbidden and $p\ge5$. After this progression is fixed, $B$ is separable and its irreducible factors have degree at most three. Outside the modulus at most four residues per prime are zeros, so the local squarefree density is positive everywhere. The classical density theorem for squarefree cubic values, applied factor by factor, gives positive density for squarefree $B$ in the progression. Indeed different factors have no common roots outside their fixed resultant primes, and the sum of their individual large-square-divisor tails is $o(T)$ as the cutoff grows for $a\le T$. The quartic absolute values are strictly increasing for all sufficiently large positive $a$. This counting assertion uses the published density theorem and the preceding argument. [Hooley's squarefree value theorem](https://www.cambridge.org/core/journals/mathematika/article/abs/on-the-power-free-values-of-polynomials/6D363FABBDA7487687237A23BACA693F) · [Booker and Browning on products of factors of degree at most three](https://research-information.bris.ac.uk/files/77303651/1511.00601v2.pdf)
