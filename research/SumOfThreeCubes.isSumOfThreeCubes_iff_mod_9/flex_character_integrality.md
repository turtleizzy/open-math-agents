# A finite character test for integral triples on a radial flex plane

Let $n$ be any nonzero integer. Let $U$ be the affine plane section $Jz=I(x+y)$ of $x^3+y^3+z^3=n$, with coprime integers $I,J$ and $J\ne0$. There is an effectively constructible integer $M$ for which the following statements are equivalent.

1. The plane contains an integer triple.
2. The plane contains an adelic point integral at every finite prime and orthogonal to the cyclic algebras $(\chi,h)$ for the characters $\chi$ of $\operatorname{Gal}(\mathbb Q(\zeta_M)/\mathbb Q)$, where $h=(x+y)/J$.

This holds for every rational rank of the projective elliptic curve. One can take $M=6|J|$ times a product of at most $\lceil\log_2(2\tau(|n|)+1)\rceil$ distinct auxiliary primes, with $\tau$ the number of positive divisors. Primes here can depend on the individual plane. The analogous test using just the closure of the rational point group was established for rank at most one. [Rank-one projective criterion](rank_one_flex_integrality.md) · [Integral Brauer–Manin conditions on curves](https://www.imo.universite-paris-saclay.fr/~david.harari/articles/dhvol.pdf)

## The scale and its two-point fibers

Choose integers $a,b$ with $aI+bJ=1$. In the saturated plane $h=az+b(x+y)$, $z=Ih$ and $x+y=Jh$. Factoring the first two cubes gives
$$
n=h\bigl(J(x^2-xy+y^2)+I^3h^2\bigr).
$$
Thus $h$ is an invertible regular function on $U$ over $\mathbb Q$, and at an integral point over $\mathbb Z_p$ its valuation lies between zero and $v_p(n)$. For a nonzero signed divisor $d$ of $n$, put
$$
A_d=4(n/d)-(J^3+4I^3)d^2,\qquad B_d=A_d/(3J).
$$
An integer triple with $h=d$ exists exactly when $B_d=w^2$ for an integer $w$ satisfying $w\equiv Jd\bmod2$. The triple is $((Jd+w)/2,(Jd-w)/2,Id)$. These formulas follow from $4(x^3+y^3)=(x+y)^3+3(x+y)(x-y)^2$. They give a finite list to test on a supplied plane, independently of its Mordell–Weil group.

## Choosing the auxiliary primes

It suffices to detect the signed divisors for which $B_d$ is an integer of the correct parity and is a nonsquare in $\mathbb Q$. Write $k$ for the number of their distinct nonzero square classes. Choose $j=\lceil\log_2(k+1)\rceil$ elements of the Galois group of the multiquadratic field obtained by adjoining their square roots, so that each class has negative sign on at least one of these elements. Indeed, for $j$ independently uniform elements, the expected number of missed classes is $k/2^j<1$. When $k=0$ take no primes. Each selected sign pattern is realized by infinitely many unramified rational primes by Chebotarev, or by Dirichlet after embedding this multiquadratic field in a cyclotomic field. Choose distinct primes $q$ avoiding $6Jn$ and the numerators of the nonzero tested values. Enumeration of primes and Legendre symbols also constructs the required list, with a finite search for each selected sign pattern. The stated bound follows from $k\le2\tau(|n|)$. [Dirichlet and cyclotomic reciprocity](https://kskedlaya.org/cft/sec_connection.html)

## From reciprocity to a single divisor

Let $(P_v)$ be an integral adelic point as in condition 2. Define $d$ to have the sign of $h(P_\infty)$ and prime valuations $v_p(h(P_p))$. It is a signed divisor of $n$. The finite components $u_p=h(P_p)/d$ are units and the real component is positive. Global reciprocity for the rational factor $d$ leaves the same character evaluations on these units. For $\mathbb Q(\zeta_M)$ the Artin symbol of this idèle in $(\mathbb Z/M)^\times$ has components $u_p^{-1}\bmod p^{v_p(M)}$ for $p\mid M$, using arithmetic Frobenius. All other components act trivially. The characters of this finite abelian group separate its elements. Orthogonality therefore gives $h(P_p)/d\equiv1\bmod p^{v_p(M)}$ for every $p\mid M$. The ratio formulation also applies at primes dividing $d$. [Local cyclotomic reciprocity on units](https://kskedlaya.org/cft/sec_localrecip.html) · [Global compatibility](https://kskedlaya.org/cft/sec_connection.html)

Write $w_p=x(P_p)-y(P_p)$ and $A(h)=4n/h-(J^3+4I^3)h^2$. Both $n/d$ and $d$ are integers, so the unit congruence implies $A(h(P_p))\equiv A_d\bmod p^{v_p(M)}$. On the plane $A(h(P_p))=3Jw_p^2$. At the primes of $3J$ this proves $B_d\in\mathbb Z_p$, hence $B_d$ is an integer. At two the extra factor of two in $6|J|$ gives $B_d\equiv w_2^2\equiv Jd\bmod2$, using the saturated coordinate sum. At each auxiliary prime, $B_d$ reduces to a square. The choice of those primes now forces $B_d$ to be a rational square. An integer rational square has an integer square root and its parity is the required one. The displayed reconstruction gives an integer triple. Conversely an integer triple yields a diagonal adelic point orthogonal to every class by reciprocity.

For example, at $n=163$ on $z=0$, the two rational points $(11,-3,0)/2$ and $(17,-8,0)/3$ give local integrality everywhere between them. The positive divisors $1,163$ give $B_d=217,-8855$, both quadratic nonresidues modulo 19. The negative divisors give nonintegers at three. Thus $M=114$ already detects the absence of an integer triple on this plane. Lean checks the general signed-divisor equivalence and the numerical residues. [The two rational points](sum_plane_composition.md) · [Arithmetic certificates](FlexCharacterDivisors.lean)
