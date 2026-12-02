# One prime-direction test for both denominator cancellations

Let $F(X)=\sum_{i=1}^3X_i^3$ and $A(U,V)=\sum_i U_i^2 V_i$. Fix an admissible integer $n$ and an integer vector $P$ with $F(P)=nd^3$, where $d\ge2$ is the exact common denominator of $P/d$. A prime dividing $d$ therefore leaves at least one coordinate of $P$ nonzero modulo that prime. The cases $n=0$ and $n$ a cube already have integer triples. Below $n$ is nonzero and not a cube.

For any finite set of places, there are infinitely many rational lines through $P/d$ with the following properties. Each line is parametrized by $O+sV$ with integral $O,V$, and the old point has parameter $1/d$. The quadratic for its two other intersections has prime leading coefficient after dividing a common factor $g\in\{1,2,3,6\}$. It splits into distinct roots over the prescribed completions, over the reals and over the completion at the varying prime. If its discriminant is a square in $\mathbb Q$, it gives an integer triple on the original target. This covers both a prime denominator on $27m$ and denominator three on an admissible $n$. The global existence of such a square is open. An explicit Richmond point specializes this test to a single polynomial system depending only on the target. [Criterion for the original declaration](richmond_prime_square_criterion.md)

## The residual quadratic in integer coordinates

Choose $V=P+dW$ and $O=-W$. Then $P=dO+V$. Set
$$
 N=n-F(O),\qquad M=dN-3A(O,V),\qquad L=dM-3A(V,O).
$$
The old point identity gives
$$
 dL=F(V),\qquad F(O+sV)-n=(ds-1)(Ls^2+Ms+N).
$$
If $L=gq$, where $q$ is prime, $g\ne0$ divides $M,N$, and $M^2-4LN$ is a square, the divided quadratic has an integer root. Indeed its two integer halves $r,s$ satisfy $r+s=M/g$ and $rs=qN/g$, so one is divisible by $q$. Every integer root gives an integer triple $O+sV$. These identities also give
$$
 d^2M=3A(V,P)-2F(V),\qquad
 d^3N=F(V)-3A(V,P)+3A(P,V).
$$
They transfer content tests at primes prime to $d$ to the same polars used in the denominator-three argument. [General line factorization and implication in Lean](FixedDenominatorPrimeDirection.lean) · [Quadratic content in Lean](PrimeQuadraticContent.lean)

## Choosing local directions at the primes of the denominator

At a prime $p\mid d$ choose a local integral point $R$ with $F(R)=n$ and $A(P,R)$ a $p$-adic unit. Start with $W=-R$. Here $N=0$, so the residual discriminant is $M^2$. We can take $M\ne0$. On $F(W)=-n$ its vanishing would require $A(W,P)+d F(W)=0$, a quadratic equation on that surface. The smooth affine cubic is geometrically irreducible and does not lie on this quadric. A neighborhood of a smooth point over $\mathbb Q_p$ is Zariski dense, so a perturbation on the surface preserves the unit condition and avoids $M=0$. Nonsingular splitting is open in the coefficients over $\mathbb Q_p$, including for $p=2$. Nearby $W$ retain it and have $N$ divisible by any prescribed fixed power of $p$.

For $p\ne3$ a residue point for $n$ exists by local solubility. We can choose one off $A(P,R)=0$. When $n=0\bmod p$, use a permutation of $(1,-1,0)$. The three squares $P_i^2$ cannot all agree, since $F(P)=0\bmod p$, $P$ is primitive at $p$, and $3\ne0$ in the residue field. When $n\ne0\bmod p$ and cubing is bijective, put a cube root into a single coordinate where $P_i\ne0$. Otherwise a nontrivial cube root of unity can multiply one nonzero coordinate of a solution without changing its cube. Permute that coordinate to an index with $P_i\ne0$. This makes at least one of the two polar values nonzero. A nonzero coordinate gives a unit derivative $3R_i^2$, so Hensel's lemma lifts the residue point. These arguments include $p=2$. [Unit-polar selection over finite fields in Lean](OldDenominatorLocalPoints.lean) · [Integral local solubility](LocalSolutions.lean)

For $3\mid d$, exactly two coordinates of $P$ are units modulo three. An all-unit triple cannot sum to zero modulo nine, and a single unit cannot sum to zero modulo three. Reorder them as the first two. It suffices that $R_1+R_2$ be a unit. If $n\equiv0\bmod9$, take $(1,0,\sqrt[3]{n-1})$. For $n\equiv e,2e,3e\bmod9$ with $e\in\{1,-1\}$ respectively take $(\sqrt[3]n,0,0)$, $(e,\sqrt[3]{n-e},0)$ and $(e,e,\sqrt[3]{n-2e})$. The cube roots exist in $\mathbb Z_3$ because the units being extracted are congruent to $1$ or $-1$ modulo nine. [Residue seed for all seven target classes](FixedDenominatorSmallPlaces.lean)

The identity
$$
 L=d^2(n+F(W))+3A(P,W)+3dA(W,P)
$$
shows $L$ is a unit at every $p\mid d$ other than three. At $3\mid d$ the same argument gives $v_3(L)=1$ and $3\mid M,N$. Thus three contributes exactly one factor to $g$ in this case. There is no squarefreeness assumption on $d$. [Old-prime identities in Lean](FixedDenominatorPrimeDirection.lean)

## Choosing local directions away from the denominator

At $p\nmid d$, divide $P$ by the common $p$-power of its coordinates for the choice of tangent direction. This scaling preserves the tangent hyperplane $A(P,V)=0$. Take $V$ in it with $A(V,P)\ne0$. At that tangent the original residual discriminant $9A(V,P)^2-12A(P,V)F(V)$ is a nonzero square. It differs from the discriminant of the integral quadratic above by a nonzero rational square factor, with exact factor $d^4$ by the discriminant identity. [Discriminant identity](FixedDenominatorPrimeDirection.lean) A sufficiently close direction retains splitting.

For $p\ge5$, choose a tangent residue with $F(V)$ a unit using the finite-field tangent lemma. One unit source coordinate lifts the linear tangent equation. At $p=2$ or $3$, if a normalized source coordinate vanishes modulo $p$, take the corresponding coordinate direction modulo $p$ and again lift the linear equation. A tangent with nonzero second polar is available in these neighborhoods. Indeed for a pair of nonzero coordinates $a,b$ the tangent direction $(b^2,-a^2,0)$ has second polar $ab(a^3+b^3)$. Some pair makes this nonzero for a noncube, nonzero source. [Finite-field tangent construction](RamifiedPrimeLocalCharts.lean)

If all normalized source coordinates are odd at $2\nmid d$, the parity correction uses a tangent with $F(V)\equiv2\bmod4$. On its primitive residue class both $A(P,V)$ and $A(V,P)$ are even. This includes a source with a common power of two. Hence $2\mid M,N$ by the old polar identities, and $v_2(L)=1$. If all normalized source coordinates are units at $3\nmid d$, write them as $a,b,c$ and take the tangent vector $(b^2,-(a^2+c^2),b^2)$, which satisfies $A((a,b,c),V)=0$. All three entries are $1\bmod3$, so $F(V)\equiv3\bmod9$. A generic tangent lift in this class has nonzero second polar. Then $3\mid M,N$ and $v_3(L)=1$. Include these factors in $g$. Directions in the specified neighborhoods have $L/g$ a unit at all chosen finite places. [Parity correction in Lean](RamifiedParityContent.lean) · [All-unit tangent at three](FixedDenominatorSmallPlaces.lean)

## Prime values and the remaining global square

Include the primes of $6d$ in the prescribed set. Use the local neighborhoods to choose an integral base vector $\beta=(a,b,c)$ with $\beta\equiv P\bmod d$. At $p\mid d$ impose the conditions on $(\beta-P)/d$ to sufficient precision. At the other primes impose conditions directly on $\beta$. Over the reals a small open cone around a nondegenerate tangent with $F\ne0$ gives distinct real roots. Take the half with $F>0$. Integer vectors on the finite CRT lattice approach every real direction, so $\beta$ may be chosen in this cone with $ac(a+c)\ne0$. Choose the labeling with $P_2\ne0$ before selecting the base vector.

Let $D=dg$, $H$ be a positive multiple of $D$ and of the prescribed prime powers, and consider
$$
 V=(aU,bU+H Z,cU),\qquad
 G(U,Z)=\frac{F(\beta)}D U^3+\frac{3b^2 H}D U^2 Z+
          \frac{3b H^2}D U Z^2+\frac{H^3}D Z^3 .
$$
Then $F(V)=D G$. Use only primes from the prescribed set in $H$. Take $U\equiv1$ to sufficiently high precision at those primes. This preserves the chosen finite neighborhoods for $V$ and ensures $V\equiv P\bmod d$. The binary cubic is irreducible over $\mathbb Q$. A rational root with $U\ne0$ would make $a^3+c^3$ a rational cube, which contradicts Fermat's theorem for exponent three and $ac(a+c)\ne0$. At $U=0$ the coefficient of $Z^3$ is nonzero. On the translated lattice the value at $(1,0)$ is a unit at the prescribed primes, and the residue $(0,1)$ is available and gives a unit at every other prime. Take a fixed real subcone close to $(1,0)$, where $G$ is positive and the residual quadratic splits. The Heath-Brown–Moroz theorem for a translated binary cubic gives infinitely many prime values $q$ there. Explicitly take $(U,Z)=(1+Ki,K(j-i))$, with $K$ supported at the prescribed primes and divisible by all their required powers. This is a scalar translated lattice after the unimodular change $(i,j)\mapsto(i,j-i)$. The expanding diagonal box used in the theorem approaches the ray $(1,0)$ in these parameters. This prime-values step is external to Lean. [Heath-Brown and Moroz, prime values of translated binary cubics](https://ora.ox.ac.uk/objects/uuid:f9bbed32-c170-427e-b683-8fd72a426827)

At these parameters the actual leading coefficient equals $gq$, and $g$ divides both other coefficients. A prime-valued parameter pair is primitive. The homogeneous cubic $G$ and the nonzero homogeneous quadratic $A(V,P)$ have no common projective root in characteristic zero. The latter has nonzero $Z^2$ coefficient $P_2 H^2$. Outside the finite set of primes of their resultant, $A(V,P)$ is a unit at $q$. The formula for $d^2 M$ and $q\nmid6d$ give the same conclusion for $M/g$. Thus the normalized discriminant is a nonzero square modulo $q$ and is a square over $\mathbb Q_q$.

This supplies one global prime direction for each of arbitrarily many prescribed finite local tests at once, for either outstanding reduction or any other exact denominator. The local tests leave the rational square unresolved. In a fixed cone away from $F=0$ these prime values have $q\asymp H(V)^3$ for the coordinate height $H(V)$. If $A(P,V)\ne0$, the necessary size bound $q\le23\|P\|_\infty H(V)^2$ rules out global splitting for all sufficiently large such values. The finite list with $A(P,V)=0$ on a fixed binary chart can be avoided by choice of parameters, provided the linear polar is nonzero on that chart. Its $Z$ coefficient is $P_2^2 H\ne0$. [Checked height inequality](RamifiedDirectionHeight.lean)
