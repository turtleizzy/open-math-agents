# Squarefree denominators for a prescribed sum of three cubes

For each integer $n\not\equiv4,5\pmod 9$ and each cutoff $L$, there are a positive squarefree integer $D$ and integers $x,y,z$ satisfying

$$
x^3+y^3+z^3=nD^3,\qquad
\gcd(x,D)=\gcd(y,D)=\gcd(z,D)=1.
$$

Every prime factor of $D$ exceeds $L$ and is coprime to $n$. When $n$ has an integral representation, the theorem permits $D=1$. The proof uses an elementary finite sieve and the previously checked tangent-pencil construction. The pinned Lean kernel reports only `propext`, `Classical.choice`, and `Quot.sound`. [Linked Lean theorems](SquarefreeCubeCancellationTheorem.lean)

## The remaining integral statement

The original conjecture is equivalent to the existence of an absolute bound $B$ with the following property. Let $p>B$ be prime and greater than every prime divisor of an integer $m$. If $p^3m$ is a sum of three integer cubes, then $m$ is a sum of three integer cubes. For the forward implication one can take $B=3$. For the reverse implication, choose $L\ge\max(B,|n|)$, remove the largest prime in $D$, and repeat. Squarefreeness ensures each prime occurs to exponent exactly one in the current denominator. This cancellation statement remains open. [Equivalence and original project type](SquarefreeCubeCancellationTheorem.lean)

For a fixed admissible $n$, the cutoff may depend on $n$. A hypothetical counterexample would have infinitely many pairwise coprime squarefree denominators $D>1$ at which $D^3n$ is represented and $d^3n$ is unrepresented for every proper positive divisor $d\mid D$. [Minimal denominators](SquarefreeMinimalObstructions.lean)

## The squarefree sieve

Let $F(u,v)=a u^3+b u^2v+cuv^2+d v^3$ be irreducible over $\mathbb Q$, with $a\ne0$ and $(a,d)=1$. At each of finitely many exceptional primes we can choose $(1,0)$ or $(0,1)$ to make $F$ a unit. Congruences at these primes select a grid of $Y^2$ parameter pairs in a box $[X,2X)^2$, with $X=MY$ and $M$ fixed. Outside the exceptional primes, every primitive pair with $p^2\mid F(u,v)$ has $v$ a unit modulo $p$. The slope $u/v$ is one of at most three roots modulo $p^2$. [Parameter grid](SquarefreeCubicParameters.lean) · [Simple roots](SquarefreeCubicLocalRoots.lean)

In one slope class, the determinant of two distinct primitive pairs is a nonzero multiple of $p^2$. Their real slopes therefore differ by at least $p^2/(4X^2)$, and at most $1+\lfloor8X^2/p^2\rfloor$ pairs occur. Irreducibility gives $F(u,v)\ne0$, so a prime whose square divides (F(u,v)) satisfies $p\ll_F X^{3/2}$. Summing the spacing bound over $p>W$ costs $O_F(X^{3/2}+X^2/W)$. Pairs having a common prime divisor $p>W$ cost $O(X^2/W)$. [Spacing bound](SquarefreeCubicSpacing.lean) · [Grid counts](SquarefreeCubicGrid.lean)

For $K<p\le W$, choose $Y$ divisible by every $p^2$ under consideration. Each slope costs at most $Y^2/p^2$ points, and a common divisor costs at most another $Y^2/p^2$. The sum over these primes is at most $4Y^2/K$. First take $K\ge16$ containing all excluded primes, then $W\ge256M^2$, then $Y$ large enough to leave a point outside the union. The Lean argument uses finite sums and natural-number division throughout. [Finite sieve](SquarefreeCubicSieveBounds.lean) · [Squarefree value existence](SquarefreeCubicSieve.lean)

For a hypothetical unrepresented $n$, the tangent pencil supplies $F$ and three cubic numerators. At primitive parameter pairs, every common divisor of $F$ and an individual numerator divides a fixed nonzero resultant. Taking $K$ beyond those primes gives the claimed reduced fractions. [Tangent-pencil resultants](CubicCancellation.lean) · [Application to three cubes](SquarefreeCubicApplication.lean)

## Exact denominators in prescribed classes

Fix a positive modulus $M$, a unit class $r$ modulo $M$, and a bound $L$. For every admissible $n$ there is a rational representation of $n$ whose exact denominator $D$ satisfies $D>L$, $D\equiv r\pmod M$, and $D$ is squarefree. Every prime divisor of $D$ exceeds $L$. One of the three individual fractions already has denominator $D$ in lowest terms. For $n\ne0$ one may additionally avoid every prime dividing $n$. The proof changes variables in a binary cubic so that its values grow positively on the sieve box, and uses the fixed resultant of one numerator to certify the exact denominator. [Positive cubic values](SquarefreeCubicPositive.lean) · [Theorem for every unit class](SquarefreeDenominatorProgressions.lean)

The sieve also applies to finitely many irreducible binary cubics on one parameter lattice. For a family of $k$ forms one can take the exceptional modulus to be $(3k)!$ times the product of their absolute leading coefficients. At larger primes the union of their root sets on the affine line has at most $3k$ elements. At primes in the exceptional modulus one can prescribe arbitrary primitive parameter residues, including residues that make a form divisible by a prime power. Dividing each form by a fixed factor preserves squarefreeness of its quotient on suitable lattices through an initial primitive point with squarefree quotients. [Simultaneous sieve](SimultaneousSquarefreeCubics.lean) · [Exceptional primes](SquarefreeCubicExceptional.lean) · [Quotient deformation](SquarefreeCubicDeformation.lean)

A quantitative sieve gives a squarefree $D$ with at most 42 prime factors above $L$. This implies that it suffices to prove the large-prime cancellation implication in the range $|m|<p^{124}$, with every prime factor of $m$ below $p$. The quantitative proof uses the formalized Mertens theorem. [The bound and its converse](SquarefreeBoundedCancellationTheorem.lean) · [Quantitative argument](quantitative_squarefree_cancellation.md)

## Preserving inequalities and coprimality on several forms

Let $F_1,\ldots,F_k$ be integral irreducible binary cubics of degree three, pairwise coprime over the rationals. Suppose at a primitive vector $v$ their values are $C_iD_i$, where $C_i>0$ and the $|D_i|$ are squarefree and pairwise coprime. Fix a scalar modulus, a small-prime cutoff, and any finite list of cubic forms $H_j$ positive at $v$. There are new primitive vectors congruent to $v$ for which every $H_j$ is arbitrarily large and positive. Simultaneously, $F_i=C_iW_i$ with the $|W_i|$ squarefree and pairwise coprime. Each $W_i$ retains the residue of $D_i$, and any small prime dividing $W_i$ already divided $D_i$. The inequalities can encode relative bounds on consecutive quotients by taking integral linear combinations of the $F_i$. [Oriented sector theorem](SquarefreeCubicSector.lean) · [Pairwise coprimality theorem](SquarefreeCubicSeparation.lean)

## A square factor removed by one linear congruence

Write $a^3+b^3+c^3=nd^3$, and use the tangent parameterization in [CoprimeTangentTransfer.lean](CoprimeTangentTransfer.lean). Take $M\ne0$ dividing $a^3+b^3$, with $\gcd(M,b^2d)=1$. If $(b^2d)s\equiv (ac^2)t\pmod M$, all four tangent coordinates at $(s,t)$ are divisible by $M^2$. At $(s,t)=(ac^2,b^2d)$ the values vanish modulo $M^2$ and the first derivatives in $s$ vanish modulo $M$. Taylor expansion and homogeneity give the claim throughout the lattice, including at composite $M$. [Double-base calculation](QuarticTangentSquareLattice.lean)

Writing the congruence lattice as $(s,t)=(Mx+ky,y)$ and dividing by $M^2$ gives an integral binary cubic $G$ such that $nG(x,y)^3$ is represented for every integer pair $(x,y)$. For $M=a^3+b^3$ satisfying the stated coprimality hypothesis its discriminant equals
$$
27nd\,(nd^3-2a^3)(nd^3-2b^3)(nd^3-2c^3).
$$
A small nonzero value of $G$ gives a smaller denominator whenever $|G|<|d|$. Existence of such a value at every hypothetical minimum remains open. [Normalized cubic and discriminant](QuarticTangentIndexForm.lean)

For the same congruence, write $H$ for the sum of the absolute values of the three nonzero coefficients of the raw tangent denominator. Pigeonhole modulo $M>1$ gives a nonzero direction with both parameters at most $\lfloor\sqrt M\rfloor$ in absolute value. When the three squared numerators of the center are distinct, Fermat's theorem for exponent three ensures the resulting denominator is nonzero. The represented twist has a signed denominator $z$ with $M^2|z|\le H\lfloor\sqrt M\rfloor^3$. In particular, if $d_0$ is the least positive denominator on the level, then $M^2d_0\le H\lfloor\sqrt M\rfloor^3$ at every eligible center. The upper bound still depends on the center. [Short-direction theorem](QuarticTangentShortDescent.lean)
