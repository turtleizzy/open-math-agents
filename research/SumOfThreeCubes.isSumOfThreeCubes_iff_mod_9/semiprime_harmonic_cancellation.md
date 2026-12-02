# Failed cancellation with only one smaller cofactor prime

Fix an admissible nonzero $n$, and $\varepsilon>0$. Let $E_{n,\varepsilon}$ consist of primes $p>\max(3,|n|)$ such that, for $q=1$ or a prime $q<p$, one has $q\le p^{1/2+\varepsilon}$, $\gcd(q,n)=1$, $n(pq)^3$ is represented by three integer cubes, and $nq^3$ is unrepresented. If $n$ is unrepresented, then
\[
 \liminf_{T\to\infty}\frac{1}{\log\log T}
        \sum_{p\le T,\ p\in E_{n,\varepsilon}}\frac1p>0 .
\]
The same conclusion holds after restricting to the projective-root primes of any irreducible tangent denominator $F$ for $n$ with coprime endpoint coefficients. This argument invokes the published Type II estimates of Heath-Brown and Moroz. The three-cubes conjecture would follow if, for each fixed admissible $n$, these failure primes had zero lower harmonic density for some $\varepsilon>0$. The density hypothesis remains open. [Heath-Brown and Moroz, *Primes represented by binary cubic forms*, 2002](https://ora.ox.ac.uk/objects/uuid%3Ae1fc87e1-42f5-4827-9b1e-acbc13c8bc99/files/m55653d0698350e03b318cdbb5ef1eccc)

## Semiprime lower bound from individual Type II terms

Choose $0<\delta<1/20$ small enough that $(1+2\delta)/(2-3\delta)<1/2+\varepsilon$. Change the sign of $F$ if necessary so that $h_F=F(1,1)>0$; irreducibility ensures this value is nonzero. Its coprime endpoint coefficients ensure that $F$ is primitive and its values have no fixed prime divisor. Use the authors' primitive parameter square $I(X)=(X,X(1+\eta)]^2$, with $\eta=(\log X)^{-c_0}$, and their sequences $\mathcal A,\mathcal B$. Their Lemmas 2.2 and 2.3 identify each ideal in $\mathcal A$ with a unique parameter in the square and its norm with $F(u,v)\asymp_F X^3$. The factor in their comparison is $\kappa=\sigma(F)\eta/(h_F X)$, with $\sigma(F)>0$. [Sections 2–4, especially (4.1)](https://ora.ox.ac.uk/objects/uuid%3Ae1fc87e1-42f5-4827-9b1e-acbc13c8bc99/files/m55653d0698350e03b318cdbb5ef1eccc#page=3)

Write $\tau=(\log\log X)^{-1/6}$, $\xi=\tau^5$. Retain only integers $m$ for which $J(m)=[X^{m\xi},X^{(m+1)\xi})$ lies in $[X^{1+\delta},X^{1+2\delta}]$. For large $X$ these are cells in their $\iota(0)$. Use $\widehat U^{(m,0)}$ from (5.1)–(5.3), with its original nonnegative weights. The selected factor ideal $B$ has rational prime norm $q\in J(m)$ and weight $\log q/(m\xi\log X)$ lying between 1 and 2. The complementary ideal $A$ has all its prime factors of norm at least $X^{m\xi}$ and total norm $\asymp_F X^3/q<X^{2m\xi}$. Its norm is greater than 1, so it is a single prime ideal. On the actual sequence it has degree one by Lemma 2.2, since all prime factors are outside the fixed singular set, and its rational prime norm $p$ exceeds $q$. Consequently the actual norms counted are products of two distinct primes, and every parameter receives weight at most 2. The larger prime satisfies $p\gg_F X^{2-2\delta}$, $p\ll_F X^{2-\delta}$, hence $q\le p^{1/2+\varepsilon}$ for large $X$. [Equations (5.1)–(5.6)](https://ora.ox.ac.uk/objects/uuid%3Ae1fc87e1-42f5-4827-9b1e-acbc13c8bc99/files/m55653d0698350e03b318cdbb5ef1eccc#page=19)

The sum of the retained model weights is $\gg_{F,\delta}\eta X^3/\log X$. Indeed take smaller degree-one primes $q$ with norms in $[X^{1+1.25\delta},X^{1+1.75\delta}]$, away from the finitely many singular primes. Their sum of reciprocal norms is bounded below by a fixed positive constant by the prime ideal theorem. For each $q$, the model norm interval $h_F X^3<N(AB)\le h_F X^3(1+\eta)$ allows a degree-one prime ideal $A$ in an interval of relative length $\eta$ and location $\asymp_F X^3/q$. There are $\gg_F \eta X^3/(q\log X)$ such prime ideals by the fixed-field prime ideal theorem with its classical zero-free-region remainder, which applies to intervals of relative length a fixed inverse power of $\log X$. Removing residual degrees above one and the finitely many singular primes preserves this estimate. The two norms are distinct and are in the order required in (5.2). [Definition of the model sequence and its prime estimate](https://ora.ox.ac.uk/objects/uuid%3Ae1fc87e1-42f5-4827-9b1e-acbc13c8bc99/files/m55653d0698350e03b318cdbb5ef1eccc#page=15)

For each retained cell, Lemma 5.2 compares the smoothed $U_e(\mathcal A)$ with $\kappa\widehat U^{(m,0)}(\mathcal B)$ with error $O_F(m^{-1}\eta^{5/2}X^2(\log X)^C)$. Across these cells $\sum 1/m=O_\delta(1)$. The parameter $c_0$ in $\eta$ can be chosen sufficiently large, as in the proof of Theorem 2.1, to make this total $o(\eta^2 X^2/\log X)$. For the complementary $U_g(\mathcal A)$ split the norm of $B$ into dyadic ranges. Proposition 6.1(i) supplies its equidistribution up to any fixed logarithmic power $Q_1=(\log X)^L$. Proposition 6.1(ii) then gives $O_F(X^2 Q_1^{-1/160}(\log X)^C)$ per cell and dyadic range. At dyadic endpoints, use the full dyadic intervals, since $g_0$ is supported in its own cell by (5.1), (5.9)–(5.10). The total number of terms is $O(\xi^{-1}\log X)$. Choosing $L$ sufficiently large after $c_0$ absorbs this total error as well. Each cell stays strictly inside the allowed Type II range. This use of the individual estimates preserves arbitrary fixed interior exponent intervals, without subtracting asymptotics for a larger union. It gives
\[
 \#\{(u,v)\in I(X): F(u,v)=pq\text{ in these ranges}\}
       \gg_{F,\delta} \eta^2 X^2/\log X .
\]
[Comparison at each cell, Lemma 5.2](https://ora.ox.ac.uk/objects/uuid%3Ae1fc87e1-42f5-4827-9b1e-acbc13c8bc99/files/m55653d0698350e03b318cdbb5ef1eccc#page=21) · [Proposition 6.1(i),(ii)](https://ora.ox.ac.uk/objects/uuid%3Ae1fc87e1-42f5-4827-9b1e-acbc13c8bc99/files/m55653d0698350e03b318cdbb5ef1eccc#page=26)

## Removing exceptional primes using the upper sieve

For each semiprime parameter, $n(pq)^3$ is represented. If either $np^3$ or $nq^3$ is represented, its prime gives a failure with witness 1. In the remaining case the larger $p$ gives a failure with the smaller $q$ as witness. All these primes exceed $|n|$ and have a projective root of $F$, since the parameter pair is primitive.

Set $z=X^{\delta/4}$. For each dyadic interval $(N,2N]$ covering the two prime ranges, take $\mathcal Q$ to be precisely the exceptional rational primes there that occur inside the indicated ranges. By Lemma 4.3 the number of selected parameters divisible by such a prime is at most
\[
 \ll_F \sum_{r\in\mathcal Q}
  \frac{\eta^2X^2}{r\log\min(z,X^{2-\tau}/N)} + X^{2-\tau/5}.
\]
Indeed an ideal of degree one above $r$ divides the corresponding ideal of $\mathcal A$, the complementary factor has prime norm exceeding $z$, and all primes here are nonsingular for large $X$. The lemma sums over all suitable ideals above the chosen rational norms. Since $N\ll_F X^{2-\delta}$, the logarithm in the denominator is $\gg_\delta\log X$. The total of the additive errors over $O(\log X)$ dyadic ranges is $o(\eta^2X^2/\log X)$. Comparing with the lower count yields
\[
 \sum_{X^{1+\delta/2}<r\le X^{2-\delta/2},\ r\in E_{n,\varepsilon},
               \ F\text{ has a projective root modulo }r}\frac1r\gg_{F,\delta}1
\]
for every sufficiently large $X$. Choosing disjoint adjacent intervals on this logarithmic scale proves the positive lower harmonic density. This application uses published analytic estimates outside Lean. [Uniform upper sieve, Lemma 4.3](https://ora.ox.ac.uk/objects/uuid%3Ae1fc87e1-42f5-4827-9b1e-acbc13c8bc99/files/m55653d0698350e03b318cdbb5ef1eccc#page=18)

## Approaching the square-root cutoff

One can let the exponent decrease with the prime size and still force divergence. Take the retained smaller-prime cells inside $[X^{1+3\tau},X^{1+4\tau}]$. Their total exponent width is asymptotic to $\tau$, since $\xi=\tau^5$. The prime ideal theorem gives a reciprocal-norm sum $\gg_F\tau$ on the interior subinterval $[X^{1+(13/4)\tau},X^{1+(15/4)\tau}]$. The per-cell comparison errors remain smaller than $\tau\eta^2X^2/\log X$ after the same parameter choices. The larger prime is at most $C_F X^{2-3\tau}<X^{2-(5/2)\tau}$ eventually. Choose $z=X^{2\tau}$ in Lemma 4.3, giving a logarithmic denominator $\gg\tau\log X$. These two factors of $\tau$ yield
\[
 \sum_{X<r<X^2,\ r\in E'} 1/r\gg_F(\log\log X)^{-1/3},
\]
where a witness for $r\in E'$ has $q=1$ or $q$ prime with $q\le r^{1/2+10(\log\log r)^{-1/6}}$. To check the exponent, for the larger prime $p$ we have $\log q/\log p\le(1+4\tau)/(2-5\tau)$ for large $X$, and $\log\log p=\log\log X+O(1)$. A one-prime witness automatically satisfies the bound. Summing disjoint intervals with $X_{j+1}=X_j^2$ gives $\sum_{r\le T,\ r\in E'}1/r\gg_F(\log\log T)^{2/3}$. The Type II range starts strictly above $X$, which leaves the exact $q\le\sqrt p$ bound open. [Uniform Type II range](https://ora.ox.ac.uk/objects/uuid%3Ae1fc87e1-42f5-4827-9b1e-acbc13c8bc99/files/m55653d0698350e03b318cdbb5ef1eccc#page=26)

Lean verifies the deduction from a single represented semiprime twist and the finite weighted counting implication in [SemiprimeHarmonicCancellation.lean](SemiprimeHarmonicCancellation.lean). Its theorem `finite_mass` takes the lower bound for represented pairs and the uniform upper bound for subsets of primes as explicit premises. The estimates establishing these premises above use the published analytic results of Heath-Brown and Moroz.

At the square-root scale the larger primes supplied directly by any fixed finite set of binary cubic charts have convergent reciprocal sum, even with a small logarithmic enlargement in the prime cofactor bound. This limits the direct-chart argument. [Global counting bound for the larger prime](semiprime_chart_endpoint.md)
