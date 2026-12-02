# Clusters of exact denominators on each admissible surface

Let $n$ be an integer outside the two excluded classes modulo nine. Given any positive integer $h$, there is a constant $C=C(n,h)>0$ such that for every modulus $M>0$ there are arbitrarily large sets of $h$ distinct exact denominators $D_i$ for rational representations of $n$ satisfying
$$
 \gcd(D_i,M)=1,\qquad \gcd(D_i,D_j)=1\quad(i\ne j),\qquad
 (\max_iD_i-\min_iD_i)^3\le C\min_iD_i .
$$
The same coordinate witnesses exactness at every point. If $n$ is unrepresented, all three coordinates of each point can be taken in lowest terms with denominator $D_i$. The constant is fixed before $M$ is chosen. In particular, adding all denominators from earlier sets into $M$ gives arbitrarily many mutually disjoint sets with pairwise coprime denominators across sets. [Lean theorem](CubicDenominatorClusters.lean)

The binary cubic construction uses $F(X,Y)=aX^3+bX^2Y+cXY^2+dY^3$ with $a\ne0$, coprime endpoint coefficients and $F(X,1)$ irreducible over the rationals. Fix $r,s$ and distinct shifts $t_i$, and consider
$$
 f_i(k)=F(k+r+bt_i,s-3at_i).
$$
All these integral polynomials have the same coefficients of $k^3$ and $k^2$, namely $a$ and $3ar+bs$. Their differences grow at most linearly in $k$, while each $|f_i(k)|$ grows cubically. The proof compares the cube of each difference with each individual absolute value. At $k=-(3ar+bs)/(3a)$, the values are proportional to the distinct cubes $(s-3at_i)^3$ with a nonzero proportionality constant. Thus the polynomials are distinct. Choosing $s-3at_i\ne0$ makes each irreducible, so any common prime divisor of two simultaneous values divides a fixed resultant. [Irreducible rows](CubicClusterRows.lean) · [Width estimate](CubicClusterSize.lean)

One can choose the shifts once for all moduli. At the primes dividing $a(3h)!$, choose a single primitive residue giving a unit value for $F$ and make all shifts agree there at $k=0$. At any other prime $p$, the product of the polynomials has degree $3h<p$ and nonzero leading coefficient modulo $p$. Some value of $k$ therefore avoids all its roots. The Chinese remainder theorem gives one progression avoiding every prime dividing $M$, the pairwise resultants, and the second coordinates. On that progression the parameter pairs are primitive and every two values are coprime. The surface chart has a further fixed resultant that ensures the prescribed denominators really are reduced. [Local sieve](CubicClusterSieve.lean) · [Progression](CubicClusterProgressions.lean) · [Cubic value theorem](CubicClusterValues.lean)

For example, for the irreducible $F(X,Y)=X^3+XY^2+Y^3$, at $X=105$ and $Y=1,2,4,8$ the four values are $1,157,731$, $1,158,053$, $1,159,369$ and $1,164,857$. They are pairwise coprime. This example illustrates the binary cubic construction. For pairs, the separate Pell construction on every admissible surface gives a fixed gap independent of height. A bound independent of height for larger clusters on every surface and the passage to an integral point remain open. [Fixed-gap theorem for pairs](CubicDenominatorGaps.lean)

Run this from the repository root with the pinned Formal Conjectures checkout available.

```sh
bash research/SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9/check_research_corpus.sh CubicDenominatorClusters
```
