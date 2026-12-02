# Squarefree multipliers and simultaneous integral triples

For every admissible nonzero noncube integer $n$ and every positive integer $M$, there are infinitely many **positive squarefree** integers $k\equiv1\pmod M$, coprime to $nM$, for which $nk$ has the following representations.

1. On each of infinitely many fixed prime directions from the Richmond construction one obtains two different integer triples on the same line, and the third intersection has exact denominator $dq$, where $d=3(9n^2-3n+1)$ is the Richmond denominator and $q$ is the direction's normalized prime. The multipliers can also be taken coprime to $dq$. The direction can satisfy the real and eleven-adic boundary restrictions.
2. A second choice of direction gives **three different integer triples on the same line** for infinitely many such $k$. The cube sum of its primitive direction is $gq$ with $g\mid6$. One can require $q$ to divide $k$ exactly once. In both constructions the direction is fixed while the infinitely many multipliers vary.

The endpoints are inequivalent even after permuting coordinates. Their coordinate sums differ since $a+b+c\ne0$ for each sufficiently large prime direction, by the rational boundary calculation. For squarefree $n$ these are squarefree levels $nk$. The proof restricts a midpoint quadric to a suitable rational conic and applies the squarefree sieve to the resulting binary sextic. It produces no bound forcing $k=1$. The exact target $n$ remains open. [Midpoint quadric and local origins](pairwise_prime_midpoints.md) · [Checked quadratic and local identities](MidpointSquarefreePencil.lean)

## Two integral endpoints and the remaining denominator

For a primitive direction $V$ write $F(X)=\sum X_i^3$, $A(X,Y)=\sum X_i^2Y_i$. Integer coordinates on the cone are $X=(R,h)$, with first two endpoints $R,R+hV$. Equality of their levels for $h\ne0$ gives
$$
 Q(X)=3A(R,V)+3hA(V,R)+h^2F(V)=0.
$$
The third parameter is $s=-3A(V,R)/F(V)-h$. Its exact denominator is that of the third point by primitivity of $V$. Retain all three points distinct. On the Richmond direction $F(V)=dgq$ with $g\mid6$. At the primes of $d$ the original split line has two integral residual points and one point with the exact denominator valuation of $d$. Use the two integral points for $R$ and $R+hV$, in either order. The parameter difference belongs to $\mathbb Z_p$ because $V$ is primitive. At $q$ take the old Richmond point and the integral residual point; the third has denominator valuation one. At the primes of $g$ outside $d$ all three are integral, as the normalized leading coefficient is a unit. At any other place in the original prescribed set all three are integral too. Outside those places and $q$, the fixed-level local result supplies two integral endpoints at every sufficiently large prime, and $s$ is integral since $F(V)$ is a unit. Include the small primes and those dividing $nMd$ in the original prescribed set, and discard the finitely many $q\mid nMd$.

We now have integral cone points at each desired prime with $F(R)=n$ locally and an open condition on the third denominator. We may enlarge this finite list after choosing $V$, using the everywhere local result. At $q$ multiplication of the entire cone point by a $q$-adic unit preserves all denominator valuations and keeps $F(R)$ a unit. Use this freedom in the squarefree specialization below. The other primes of $dq$ can retain $k\equiv1$ at that prime if it divides $d$, so $k$ is coprime to $dq$.

## Directions with three integral endpoints

Here the starting triples are chosen locally at the initially prescribed primes; a common rational starting triple is unnecessary. Include the small primes, all primes of $6nM$ and infinity. At each prescribed prime $p\ge5$, choose a smooth local integral $T$ of level $n$ with some coordinate a unit. At $p\mid n$ the residue $(1,-1,0)$ suffices; at the other good primes the sum of three cube sets covers the residue field by the finite-field sumset bound. Choose a tangent residue $V$ with $F(V)$ a unit and at least two nonzero coordinates. Lift within $A(T,V)=0$ with $A(V,T)\ne0$. One can choose $T$ generically within the smooth local level before lifting. At the tangent the remaining roots relative to $T$ are $0,-3A(V,T)/F(V)$ and are integral. Close directions preserve splitting and integrality, and a perturbation avoids repeated intersections. [Tangent residue construction](PairwisePrimeDirectionCharts.lean)

At two, for even $n$ choose the local source of pattern odd, odd, even with tangent direction all odd. For odd $n$ use an all-odd source and a tangent direction congruent to $(1,1,2)\bmod4$; $T_i^2\equiv1\bmod4$ makes this tangent residue liftable. Here $v_2(F(V))=1$ and both $3A(T,V),3A(V,T)$ are even. At three choose a primitive integral source using the seven local residue seeds. If just one source coordinate is a unit, take direction residues $(0,1,1)$ with that zero at the unit position. For two units, use opposite nonzero residues in their two positions and a nonzero third residue. These directions have unit cube sum modulo three. For three units the tangent vector $(T_2^2,-(T_1^2+T_3^2),T_2^2)$ is all ones modulo three and $v_3(F(V))=1$. The other coefficients are multiples of three. Small perturbations about a tangent with nonzero second polar give three distinct integral local points. At infinity use an ordinary real split direction with positive cube sum.

Use the pairwise-coordinate construction with these neighborhoods and $D_0=g$, where the valuations of $g\mid6$ are the specified corrections at two and three. Its binary form has no fixed prime divisor and is irreducible. The homogeneous prime-values theorem supplies $V$ with $F(V)=gq$. The local conditions here are projective: a unit rescaling of $V$ at any prescribed prime preserves all three intersection points and their integrality. Discard primes of the resultants with the three coordinate linear forms on the binary chart, so $q\nmid abc$. The same uniform good-prime argument gives local solutions of $F(R)=n$ with all three endpoints integral at subsequent good primes. [Binary prime construction](pairwise_prime_midpoints.md) · [Small-prime seeds](FixedDenominatorSmallPlaces.lean)

At the moving prime set $h=1$ and $R=V+qW$. The exact quadric equation divided by $q$ is
$$
 7g+9A(V,W)+3qA(W,V)=0 .
$$
For $q>11$ a unit coordinate of $V$ gives a unit partial derivative. Thus one can solve for $W$ in $\mathbb Z_q$. The cube sum is
$$
 F(R)=q\{g+3A(V,W)+3qA(W,V)+q^2F(W)\}.
$$
Modulo $q$ the expression in braces is $-4g/3$, a unit. The third parameter is integral and congruent to $-5/3$, different from $0,1$. All three triples are integral and have cube sum of valuation one. Multiplying $R,h$ by any $q$-adic unit preserves these properties. [Exact expansion and residue identities](MidpointSquarefreePencil.lean)

For this construction take the full-rank lattice
$$
 L=\{(R,h)\in\mathbb Z^4:F(V)\mid3A(V,R)\}.
$$
Every cone point in it gives three integral triples. The index involves only primes of $gq$. For the preceding construction take $L=\mathbb Z^4$ and keep the third-denominator tests at the finite places. In either lattice the discriminant of $Q$ has squareclass $3abcF(V)$ by completing the square. It has odd valuation at $q$.

## From local vectors to an integral binary sextic

All coordinates in this section refer to a fixed integral basis of $L$. The smooth rational projective quadric $Q=0$ has its rational point by the midpoint local argument and Hasse–Minkowski. The section $f(R,h)=F(R)$ has a smooth irreducible projective zero curve on this quadric: it is the ordered curve of the simply branched projection from $[V]$ of $F=0$. For large $q$ a flex tangent and $F(V)=D_0q$ are incompatible. [Smoothness and the branch curve](fixed_level_midpoint_cover.md)

Fix an integral primitive isotropic vector $B$ with $f(B)\ne0$, available by rationality and scaling. Write $b(U,W)=Q(U+W)-Q(U)-Q(W)$. The quadratic parametrization
$$
 \Phi(W)=Q(W)B-b(B,W)W
$$
has $Q(\Phi(W))=0$. For isotropic $X$ it satisfies $\Phi(tX)=-t^2 b(B,X)X$. Let $S$ include all primes used above, bad reduction of the quadric and its branch curve, and all sufficiently small primes. At each $p\in S$ choose the desired integral $X_p$ as above, with $b(B,X_p)\ne0$. A sufficiently small perturbation on the smooth cone achieves the latter while retaining all requested valuations and congruences. We can prescribe $f(X_p)\equiv n$ to arbitrary precision at $p\mid nMd$ in the first construction and at $p\mid nM$ in the second. At the other auxiliary primes the local value can stay a unit, except for the chosen valuation one at $q$ in the three-integral construction.

Choose a rational scalar $\alpha=c/r$ in the squareclass of $-b(B,X_p)$ in every $\mathbb Q_p$ for $p\in S$. Here $c$ is a signed product of primes in $S$, and $r$ is one new large prime at which the quadric has two rational rulings over $\mathbb F_r$. To construct it, choose the prime exponents of $c$ with the required parities. The remaining local unit squareclasses give reduced congruence classes for $r$ at the odd primes of $S$ and modulo eight. The quadratic character of the quadric discriminant has conductor supported in $S$ and is nontrivial on the units at $q$ because its $q$-valuation is odd. At $q$ we may scale $X_q$ by a nonsquare unit. This changes the required quadratic character at $q$ and preserves the prescribed cube-sum valuation and all endpoint valuations. Choose the sign that gives split Frobenius for $r$, then apply Dirichlet in the resulting progression. One may fix the real sign of $c$ in advance. This step prevents a new fixed cube factor in the values caused by a common integral scaling of all coordinates.

At $p\in S$ approximate $W_0=t_p X_p$ with $-\alpha t_p^2 b(B,X_p)=1$, so that $\alpha\Phi(W_0)$ is close to $X_p$. Take $W_1$ sufficiently close to zero that both the mixed and the pure $W_1$ coefficients of $\alpha\Phi(uW_0+vW_1)$ are integral in the chosen lattice. To enforce the multiplier congruence at $p\mid M$, keep the cube sum congruent to $n$ modulo $p^{v_p(n)+v_p(M)}$. To handle the denominator $r$, choose a primitive $r$-adic vector $T$ on a ruling through $B$ with $B,T$ independent modulo $r$. Then $Q(T)=b(B,T)=0$. For $W_0=T+rU$,
$$
 \Phi(W_0)/r\equiv b(T,U)B-b(B,U)T\pmod r.
$$
The two linear forms in $U$ are independent. The smooth genus-four branch curve contains no ruling line at this good prime, so one can choose $U$ such that $f(c\Phi(W_0)/r)$ is a unit. Prescribe $W_1\equiv W_0\bmod r$. Then every coefficient of $\Phi(W_0u+W_1v)$ is divisible by $r$ at this prime. [Parametrization and ruling identity](MidpointSquarefreePencil.lean)

Choose $W_0$ over $\mathbb Z[S^{-1}]$ by CRT to the required precisions, generic in a real cone. For each $p\notin S\cup\{r\}$ dividing the nonzero $f(\alpha\Phi(W_0))$, choose $W_1\bmod p$ such that $f(\alpha\Phi(W_1))$ is a unit. Indeed there is an isotropic $X\bmod p$ off both $f(X)=0$ and $b(B,X)=0$: the projective quadric has $p^2+O(p)$ points, and either excluded section has $O(p)$ points with absolute constants of these fixed degrees. Take $W_1=X$. At the remaining primes $f(\alpha\Phi(W_0))$ itself is a unit. All conditions on $W_1$ are finite. Choose a global $W_1$ satisfying them and generic in characteristic zero. The parametrized vector
$$
 Y(u,v)=\alpha\Phi(uW_0+vW_1)
$$
has coefficients in $L$ by the local checks at $S,r$ and integrality elsewhere. Its projective image is the smooth conic in the plane spanned by $B,W_0,W_1$ on $Q$. Projection from $B$ parametrizes it by binary quadratics without a common zero. The pencil of possible planes with fixed $B,W_0$ has no base point on the branch curve: its fixed line meets $Q$ at $B$ and $\Phi(W_0)$ with $f$ nonzero at both, by the generic choice of $W_0$. Hence a generic plane cuts that smooth curve in six distinct points in characteristic zero. The integer binary sextic $H(u,v)=f(Y(u,v))$ has nonzero discriminant.

In the first construction set $N=n$; in the second set $N=nq$. Enforce $v_p(H(1,0))=v_p(N)$ at the primes of $N$. Set $K$ divisible by $|N|$ and high powers of all primes at which parameter congruences are required, with support in $S\cup\{r\}$. Then
$$
 G(u,v)=H(u,Kv)/N
$$
has integer coefficients. It is a squarefree polynomial over $\mathbb Q$, and every irreducible factor has degree at most six. On the class $u\equiv1,v\equiv0$ to the chosen finite precisions its value is a unit at the primes supported on $N$; we may keep it a unit at the other primes of $S$ and at $r$. Outside those primes the two seed parameters $(1,0)$ and $(0,K^{-1})$ modulo $p$ ensure that no fixed prime square divides all values in the progression. Choose the real cone and sign of $c$ to keep $G>0$. Greaves's squarefree sieve gives a positive proportion of parameter pairs with $G$ squarefree in a fixed box inside this cone. The box can avoid the finitely many directions giving coincident intersections or a zero of the sextic. Its values grow on expanding boxes there, giving infinitely many distinct levels. At $p\mid M$ retain the earlier precision high enough to give $H(u,Kv)/n\equiv1\pmod M$. Thus $k=G$ in the first case and $k=qG$ in the second, with all the claimed congruences, denominators and squarefreeness. [Greaves, Power-free values of binary forms](https://academic.oup.com/qjmath/article-abstract/43/1/45/1705827) · [Congruence-restricted squarefree sextic sieve, Lemma 6.2](https://academic.oup.com/imrn/article/2021/24/18411/5673238)
