# Fixed integer coordinates with odd Selmer corank

For every fixed noncube integer $n\not\equiv4,5\pmod9$, there are a sign $s\in\{1,-1\}$ and positive integers $r,L$ with the following properties. Set $t=r+Lk$, $z=-st$, and $M=sn+t^3=s(n-z^3)$. Every sufficiently large $k$ has $M>2$. A positive proportion of positive integers $k$, and a positive proportion of primes $k$, give simultaneously

- $M$ squarefree, coprime to $42n$, and congruent to 7 or 8 modulo 9,
- integral solutions to $a^3+b^3=n-z^3$ over every $\mathbb Z_p$,
- global root number $-1$ and odd, positive $3^\infty$-Selmer corank for the elliptic curve $a^3+b^3=n-z^3$.

The two density assertions concern the input $k$ in this single progression for the fixed target. The parameter $k$ can be prime while $M$ has several prime factors. An integer cube target $n=c^3$, including zero, already has the integral triple $(c,0,0)$.

## Choosing the progression

For each admissible $n\bmod9$ one can choose a sign $s$ and a residue $u\bmod9$ such that $sn+u^3\in\{7,8\}\pmod9$. For $n\bmod9=0,1,2,3,6,7,8$, respectively, valid choices of $(s,u)$ are $(1,-1),(-1,0),(-1,0),(-1,1),(1,1),(1,0),(1,0)$. Modulo 7 one can choose $v$ such that $sn+v^3\in\{1,2,5,6\}\pmod7$, since the translates of this set by $0,1,-1$ cover the field. One representative of the simultaneous progression is

$$
r_0=63(n+1)+28u+36v\pmod {126}.
$$

It gives $t\equiv n+1\pmod2$, $t\equiv u\pmod9$, and $t\equiv v\pmod7$, so $M$ is a unit at 2, 3 and 7. For every further prime dividing $n$, require $t\equiv1\pmod p$. CRT provides a positive representative $r$ and the enlarged modulus $L=126\prod_{p\mid n,\,p\nmid42}p$. This gives $\gcd(M,42n)=1$.

For a direct local check, at 3 the residues 8 and 7 are respectively $-1$ and $-2$. A 3-adic unit in class $-1\bmod9$ is a cube, and in class $-2$ it is a sum of two equal cubes. At 7 the allowed classes are smooth sums of $0,\pm1$ cubes. At 2 and 5 every unit is a cube, and a zero value mod 5 has the smooth solution $(1,-1)$. At any $p\ne3$ dividing $M$, the same solution works modulo $p$. At every good $p\ge11$ the smooth projective Fermat cubic has at least $p+1-2\sqrt p>3$ points by Hasse's bound, whereas there are at most three points at infinity. Hensel lifting gives the claimed integral affine points. Multiplying both coordinates by $s$ handles $n-z^3=sM$. The progression modulo 126 and all $p$-adic integral points, simultaneously for every $n$, are kernel-checked in [UniformFermatSlices.lean](UniformFermatSlices.lean). The proof there uses the independently checked finite-field surjectivity theorem.

## Squarefree sieve and root number

The polynomial $f(T)=sn+(r+LT)^3$ is separable and irreducible over $\mathbb Q$ because $n$ is a noncube. It has no fixed prime-square obstruction even when $T$ is restricted to primes. If $q\mid L$, every $f(T)$ is a unit modulo $q$. If $q\nmid L$, one has $q\ge5$, and at most three of the $q-1\ge4$ nonzero residues $T\bmod q$ can be roots. A nonroot gives a unit class modulo $q^2$ on which $f$ is a unit. For almost every $q$ the three-root bound extends to $q^2$ by separability and lifting, making the Euler products positive. Hooley's cubic squarefree-value theorem gives positive density on all positive integer inputs. Helfgott's main theorem gives positive relative density among all prime inputs to this same polynomial. Both are external published theorems. [Hooley](https://doi.org/10.1515/crll.1968.229.147) · [Helfgott](https://arxiv.org/abs/1112.3820)

For $M>2$ positive, odd, squarefree and prime to 3, Kezuka's Proposition A.2 gives

$$
W(C_M)=-W_3(C_M)\prod_{p\mid M}\left(\frac{-3}{p}\right)
       =-W_3(C_M)\left(\frac{M}{3}\right),
\qquad C_M:\ X^3+Y^3=M Z^3.
$$

Here $W_3=-1$ in classes 1 and 8 modulo 9 and $W_3=1$ in the remaining unit classes. The factor at 2 is 1. Quadratic reciprocity and squarefreeness justify the second equality. For $M=7\bmod9$, the two factors after the minus sign are both $+1$; for $M=8\bmod9$ both are $-1$. In either case $W=-1$. The map $(X,Y)\mapsto(sX,sY)$ identifies the signed slice with $C_M$. [Kezuka, Appendix A, Proposition A.2](https://doi.org/10.5802/jtnb.1183)

The Weierstrass equation $Y^2=X^3-432M^2$ has a rational 3-isogeny since its order-three subgroup with nonzero points at $X=0$ is Galois-stable. The proved parity theorem for a rational 3-isogeny gives an odd $\mathbb Z_3$-corank of the full $3^\infty$-Selmer group. The functional equation gives odd analytic rank as well. The Selmer corank equals the rational rank plus the corank of the $3$-primary Tate–Shafarevich group. Deducing positive rational rank for every selected slice would therefore require additional input. [Česnavičius, introduction, Theorem 1.4 and the earlier cases](https://arxiv.org/abs/1207.0431)

## An integral-point criterion on one rank-one slice

There is a further choice of integer parameters, satisfying all the preceding squarefree and local conditions, for which $M$ has at most four prime factors. Booker and Browning's Theorem 1.1 and Table 1 give $\gg_n X/\log X$ such parameters up to $X$ for a single irreducible cubic with no fixed prime divisor. There are then at most sixteen positive divisors $d$ to check for $4M/d-d^2=3b^2$. This is a uniform bound on the number of exact tests per surviving slice. A prime output is especially restrictive. For prime $M>2$, the pair sum must be $d=1$ because $d^3\le4M$, excluding $d=M$. Consequently an integral pair would give $4M-1=3b^2$ and $M\equiv1\pmod3$. With $M=t^3+sn$ and fixed $n$ these points lie on the smooth affine elliptic curve $3b^2=4t^3+4sn-1$. Siegel finiteness bounds their number for the fixed target. [Booker and Browning, Table 1](https://arxiv.org/pdf/1511.00601)

For $M>2$ squarefree, odd and prime to 3, $C_M(\mathbb Q)$ is torsion free. A rational point of order two would require $432M^2$ to be a cube, which fails at each $p\mid M$. The 3-division polynomial has its nonzero roots at $X^3=1728M^2$, impossible for the same reason, and $X=0$ has negative right side. For a proposed prime torsion order $\ell\ge5$, Dirichlet supplies an odd prime $p\nmid6M\ell$ with $p\equiv2\pmod3$ and $p\equiv1\pmod\ell$. The good reduction has $p+1\equiv2\pmod\ell$ points because cubing is bijective modulo $p$. Injectivity of prime-to-$p$ torsion on reduction excludes order $\ell$.

Suppose a selected slice has rational rank one, with generator $G$. Write $W_k>0$ for the reduced common denominator of the affine coordinates of $kG$, where $k\ne0$. Then $W_1\mid W_k$. Negation on the Fermat model exchanges the two coordinates. Thus $W_1$ equals the common gcd of the reduced denominators of all affine rational points on that slice. In particular, if two such points have coprime denominators, $G$ itself is integral and gives an integral three-cube representation of $n$; a finite collection with gcd one also suffices. This is a statement about rational points on one fixed curve. Local integral points or positive Selmer corank by themselves supply neither the rank-one condition nor the coprime denominators. [Everest, Ingram and Stevens, equation $2$](https://arxiv.org/abs/math/0703553)
