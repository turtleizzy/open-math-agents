# Sextic families for all admissible noncubes

Let \(Q(x,y)=x^2-xy+y^2\). Then \(x^3+y^3=(x+y)Q(x,y)\).

**Theorem on paper.** Fix any noncube integer \(n\not\equiv4,5\bmod9\) and any positive integer \(M\). For infinitely many signed integers \(m\) there are \(X,Y,Z\in\mathbb Z[t]\) such that
\[
 Z^3+mQ(X,Y)=n,\qquad X+Y\equiv m\bmod M
\]
at every integer parameter, and
\[
 \deg X=\deg Y=9,\qquad \deg Z=6,\qquad \deg(X+Y)\le6.
\]
In particular \(|X+Y|=O(H^{2/3})\) as \(H=\max(|X|,|Y|)\to\infty\). Here the family and \(m\) can depend on \(M\), and the constant can depend on the family. The [earlier construction](Dec26LiftApplications.md) allows a set of fixed multipliers for every modulus and has exponent \(7/9\).

The congruence and size bound leave the exact requirement \(X+Y=m\) open. Taking a larger \(M\) entails no absolute bound on the height of a specialization. The argument below uses [control of the prime divisors of a cubic residual](Dec26Primitive.md). The algebraic identities and the prime avoidance step have Lean proofs. The local existence arguments and the global construction here are written mathematics.

## 1. A free multiplier and one exact cubic condition

Take rational \(u,a,g,h\) and put
\[
 K=g^2+3h^2/4,\qquad P=nK^2-u^3g-uha.
\]
Define
\[
\begin{aligned}
 Z_0&=-(a^2+3u^4/4+6nugK)/3,\\
 S_0&=-a^2u^2+3ahnuK-2n^2K^3-5g^3nu^3+9gh^2nu^3/4+u^6/4,\\
 D_0&=2a^3/9+2anguK-au^4/2+9g^2hnu^3/2+3h^3nu^3/8.
\end{aligned}
\]
For any \(w\ne0\), assuming \(P\ne0\), set
\[
 m=Pw^2,\quad Z=Z_0/P,\quad
 X=\frac{S_0+D_0}{2P^2w},\quad Y=\frac{S_0-D_0}{2P^2w}.
\]
The [identity in Lean](Dec26SexticNorm.lean)
\[
                  S_0^2+3D_0^2=4(n P^3-Z_0^3)
\]
gives \(Z^3+mQ(X,Y)=n\). Thus the exact pair sum condition is
\[
                         S_0=(P w)^3.                           \tag{1}
\]

For an integral specialization in §2 with \(n\) a noncube, (1) is equivalent to \(X^3+Y^3+Z^3=n\). Indeed \(Q(X,Y)=0\) would imply \(Z^3=n\). Thus a strict bound \(|X+Y-m|<M\) at one of the congruent specializations below would suffice. [Lean verification for integer coordinates](Dec26SexticIntegral.lean)

Here is the origin of these formulas. With \(J^2=-3,\ \theta^3=n\), write
\[
 B=a-Ju^2/2+(-3uh/2+Jug)\theta+JK\theta^2 .
\]
Conjugating only \(J\) gives \(B\bar B=3(P\theta-Z_0)\). The cubic norm of \(B\) over \(\mathbb Q(J)\) is \((9D_0+3J S_0)/2\). Taking both norms proves the identity.

## 2. Holding \(P\) fixed

Choose \(u\ne0\). Take rational parameters \(d,h\) and set
\[
 g=1+dh,\qquad E=d^2+3/4,\qquad
 a=\frac{n(2d+Eh)(K+1)-u^3d}{u}.
\]
Then \(K=1+2dh+Eh^2\), so \(P=n-u^3\) independently of \(d,h\). For fixed \(d\), \(a\) is cubic in \(h\), with leading coefficient \(n E^2/u\). Hence \(D_0,Z_0\) have degrees nine and six, respectively, and \(S_0\) has degree at most six. Its coefficient of \(h^6\) is \(n^2E^3(1/4-d^2)\).

We use three [identities checked in Lean](Dec26SexticBranches.lean).

* At \(h=0\), \(a=d(4n-u^3)/u\). Write \(T=2a/3\). Then
\[
\begin{aligned}
 4P Z&=-(3T^2+u^4+8nu),\\
 4 S_0&=F_n(u)-9u^2 T^2,\qquad F_n(u)=u^6-20nu^3-8n^2,\\
 S_0/P&=3u^2 Z-u^3-2n,\qquad D_0/P=T(u-Z).
\end{aligned}                                                   \tag{2}
\]
* At \(h=1,\ d=-3/2\), we get \(Z=u,\ S_0=-2P^2,\ D_0=0\). This gives \(X=Y=-1/w\). Thus (1) holds when \((uw)^3=nw^3+2\).
* Replacing \((n,u)\) by \((nw^3,uw)\) with \(d,h\) unchanged multiplies \(P,a,S_0,D_0,Z_0\) by \(w^3,w^2,w^6,w^6,w^4\), respectively. Consequently, at a prime where \(w\) is a unit, we can work with \(N=n w^3,\ U=u w\) and scale parameter one. The corresponding \(X,Y,Z,m\) are those for \(n,u,w\) multiplied by \(w\).

## 3. Choice of sign and scale

Dividing a level by \(b^3\) for a nonzero integer \(b\) is harmless if the quotient is integral and admissible. A family at the smaller level scales back by multiplying \(X,Y,Z,m\) by \(b\), preserving the congruence. First remove powers of eight. Remove powers of twenty-seven as long as the next quotient is admissible. After choosing a sign we have \(v_2(n)\le2\) and one of the following cases.

* \(n\equiv6,7,8\bmod9\).
* \(n=9k,\ 3\nmid k\).
* \(n=27k,\ k\equiv4\bmod9\). Here dividing once more would put us in a forbidden class.

Fix \(w=1\), except in the following two cases. For \(n=27k\) as above take \(w=1/3\). For \(n\equiv7\bmod9\) we want a positive integer \(w\) prime to \(6nM\) with
\[
                         n w^3+2\equiv27\bmod243.
\]
In addition, every prime power of \(w\) should divide \(F_n(b)\) for some \(b\) prime to that prime. Choose an odd integer \(c\) divisible by three, a unit at every prime of \(n\), and zero modulo all odd primes dividing \(M\) but not \(n\). Then \(F_n(c)\) is prime to \(6nM\) and is \(4\bmod9\). Its cube generates the group of units \(1\bmod9\) modulo 243, since \(v_3(F_n(c)^3-1)=2\) and further cubing raises the valuation by one. Thus a suitable even positive exponent gives \(w=F_n(c)^r\) as required. The even powers still generate the same group of odd order. Each root \(c\) modulo a prime of \(w\) is simple, since the quadratic in \(c^3\) has discriminant \(432 n^2\). Lift to the required exponent. In particular \(n-c^3\) is a unit at these primes, by \(F_n(c)\equiv-27n^2\) when \(c^3\equiv n\).

Write \(N=n w^3,\ U=u w\). These letters denote the scaled level and parameter below. In every case \(N\) is an integer. The desired equation locally is \(S_0=(N-U^3)^3\) in the scaled variables. The actual output at level \(n\) is obtained by dividing the scaled coordinates by \(w\).

## 4. The local choices at two and three

In this section use the formulas of §2 at \(N,U\), with \(P'=N-U^3\) and scale one. In addition to the pair sum we need integral scaled coordinates, except where a factor three in \(1/w\) clears a denominator.

### At two

If \(N\) is odd, take \(U^3=N+2\) in \(\mathbb Z_2\) and use the repeated pair \(X=Y=-1\) in the scaled variables. Here \(v_2(P')=1\).

If \(N\) is even, write \(N=2B,\ U=2t\) with \(t\) odd and use (2). We require that
\[
 \frac{F_N(U)-4(P')^3}{64}
 = t^6-5Bt^3-\frac{B^2+(B-4t^3)^3}{2}                       \tag{3}
\]
be a square in \(\mathbb Z_2\). The polynomial on the right has integral coefficients. For \(B\) odd its derivative is odd at \(t=1\). Lift to make its value exactly 1 or 4 according to its parity there. For \(B=2B'\) with \(B'\) odd choose \(t\equiv B'\bmod4\). The value is \(3-2B't^3\equiv1\bmod8\) and hence a square. This gives a nonzero \(T\) with \(3UT\) a square root of the numerator in (3). We have \(v_2(T)\ge2\) and \(v_2(P')=v_2(N)=1\) or 2.

The formula for \(Z\) in (2) now gives even \(Z\). When \(v_2(N)=2\), use \(v_2(T)=2\) to get \(3T^2+U^4\equiv0\bmod64\). Also \(D_0/(P')^2=T(U-Z)/P'\) is even. Thus both half sums are integral. Move \(t\) slightly if necessary to avoid \(4N=U^3\). Being a nonzero square is an open condition. Then take \(d=3UT/(2(4N-U^3))\).

### At three

* For \(n\equiv6,7,8\bmod9\), take \(U^3=N+2\) and the repeated pair. When \(n\equiv7\bmod9\), we arranged that \((N+2)/27\equiv1\bmod9\). In the other cases \(N+2\) is a unit congruent to a sign modulo nine. Such units are cubes in \(\mathbb Z_3\) by lifting the identity \((1+3x)^3=1+9(x+3x^2+3x^3)\). We have \(n-u^3\equiv1\bmod3\).
* For \(n=9k,\ 3\nmid k\), set \(h=1/3,\ d=-3\), giving \(g=0\). Use \(u=-1+3v\), so \(P\) is a unit. Here \(a=3l\) with \(l=(16u^3-143k)/(16u)\) integral. Substitution gives
\[
 32 S_0=-3k^2+72klu-288l^2u^2+8u^6,\quad
 8D_0=k u^3+48l^3-12lu^4,\quad 4Z_0=-12l^2-u^4.
\]
  The polynomial \(32(S_0-P^3)\) in \(v\) is divisible coefficientwise by nine. After division its reduction modulo three is affine with nonzero slope. Indeed the constant before division is zero modulo nine since \(k^2\equiv1\bmod3\). The only nonconstant contribution after division and reduction is the linear term of \(8u^6/9\), of coefficient \(-16\). Hence a root lifts.
* For \(n=27k,\ k\equiv4\bmod9\), work at \(N=k,\ U=1\). Then \(P'=k-1\) is three times a unit. In (2), \(F_N(1)=-27-36P'-8(P')^2\). Thus \((F_N(1)-4(P')^3)/9\equiv1\bmod3\), giving a unit \(T\) and a 3-adic value of \(d\). By (2), \(3Z=(P')^2+1+2N\), so \(Z\) is integral and \(T(U-Z)/P'\) has denominator dividing three. Multiplication of the scaled coordinates by \(1/w=3\) gives integral coordinates.

These choices enforce the exact pair sum over the two local fields. We only use finite approximations of the parameters.

## 5. Other prescribed primes

For \(p\ge5,\ p\nmid w\) we can arrange that \(U,P'\) are units and solve (1) over \(\mathbb Q_p\), with integral output. First try to find \(U\bmod p\) with \(U(N-U^3)\ne0\) and
\[
                        F_N(U)-4(N-U^3)^3
\]
a nonzero square. A lift to \(\mathbb Z_p\) can avoid \(4N=U^3\), and (2) then supplies \(T,d\). We may need a denominator in \(d\), which is allowed.

For \(p>100\) the polynomial has degree nine with leading coefficient four, so cannot be a constant times a square. By the [Weil bound for multiplicative characters](https://people.cs.uchicago.edu/~laci/reu02/paley.pdf#page=3), the absolute value of the sum of the quadratic character over all \(U\) is at most \(8\sqrt p\). If the desired \(U\) did not exist, the sum would be at most \(-p+17\), allowing nine zeros and four excluded inputs. This contradicts the bound.

For \(5\le p\le100\) the only exceptions are in the following table. Use \(U=1\) and the indicated \(g,h\). The last column is the gradient of \(4(S_0-(P')^3)\) in \(U,g,h\) after putting \(a=(N(K^2-1)-U^3(g-1))/(Uh)\). In every case the value is zero modulo \(p\) and a derivative is a unit. Hensel lifting and \(d=(g-1)/h\) finish the construction. [Finite checks](Dec26SexticChecks.py)

| \(p\) | \(N\bmod p\) | \(g\) | \(h\) | Gradient |
|---|---|---|---|---|
| 5 | 3 | 0 | 2 | (4,0,0) |
| 7 | 3 | 1 | 3 | (6,1,1) |
| 7 | 4 | 1 | 2 | (4,5,3) |
| 7 | 5 | 0 | 1 | (0,1,1) |
| 7 | 6 | 0 | 1 | (1,1,1) |
| 13 | 9 | 1 | 3 | (5,7,6) |
| 13 | 10 | 0 | 1 | (10,12,5) |

At a prime \(p\ge5\) dividing the numerator of \(w\), we only need integrality since \(p\nmid M\). Work back at \(n,u,w\). Choose \(u\) a unit with \(F_n(u)\equiv0\bmod p^{v_p(w)}\) as in §3. Then \(P\) is a unit and \(d=h=0\) gives \(S_0=F_n(u)/4,\ D_0=0\), as required.

## 6. Choosing an integral \(u\)

Let \(\mathcal S\) consist of the primes dividing \(6nM\) and the numerator of \(w\). We have specified \(u\) locally, with \(P=n-u^3\) a unit at each \(p\in\mathcal S\) greater than three. At two put \(e=v_2(P)\), equal to one or two. Take \(L=-2\) for \(e=1\), and \(L=1\) for \(e=2\).

We check the local hypotheses of the [prime divisor theorem](Dec26Primitive.md) with this \(L\). In the algebra with \(\theta^3=n\) we need \(B\bar B=L(\theta-u)\). At \(p>3\) this right side is a unit in the order. The Eisenstein extension is split or unramified, so every such unit is a norm. In detail, reduce the finite order modulo \(p\) and then by its nilradical. On each residue field this is the norm of a quadratic finite field extension or a split algebra, hence surjective on units. Lift across nilpotents and then powers of \(p\). A norm correct up to a factor \(1+b\) can be multiplied by \((1+b/2)^2\), which gives the desired correction modulo \(b^2\).

At two, \(\mathbb Q_2(\omega)\) is the unramified quadratic extension. If \(n\) is odd, the cubic algebra is the product of \(\mathbb Q_2\) with this extension. Indeed \(n\) has a cube root in \(\mathbb Q_2\) and the other two roots differ from it by the cube roots of unity. On the quadratic component the norm problem splits. On the rational component \(v_2(\theta-u)=v_2(n-u^3)=1\), giving even valuation after multiplication by \(-2\). For even \(n\) the cubic field at two is totally ramified of degree three, since \(v_2(n)=1\) or \(2\). With its integer normalization of the valuation, the right side has valuation \(4\) or \(2\), respectively. Even valuation suffices here. Norms of units from an unramified quadratic extension are surjective, by residue field norms and successive corrections using the surjective residue trace.

At three in the first two cases of §3 we have \(P\equiv1\bmod3\), and \(L\equiv1\bmod3\). Thus \(L(\theta-u)\) reduces to one in the residue field of the complete local order \(\mathbb Z_3[\theta]\), since \(\theta\equiv n\bmod\mathfrak m\). Take a square root by Hensel lifting. In the last case write \(\eta=\theta/3,\ \pi=\eta-1\). The polynomial for \(\pi\) is Eisenstein at three, and \(\pi^3/3\equiv(k-1)/3\equiv1\bmod\pi\). Our local \(u\) is three. Now \(L(\theta-u)=3L\pi\) is \(\pi^4\) times a unit with square residue, again a square.

We can therefore obtain infinitely many integers \(u\) approximating the chosen local values to any fixed finite precisions and with **all prime factors of \(P\) outside \(\mathcal S\) split in the Eisenstein field**. Avoid the finitely many choices \(u=0,\ 4n=u^3\). All rational formulas at the prescribed places are continuous at the chosen data, with nonzero denominators after the polynomial substitutions of §2. Hence sufficiently close approximations preserve integrality and the required congruences.

## 7. Final patch and polynomial progression

Fix one such integer \(u\). At any new prime \(p\mid P\) outside \(\mathcal S\), \(u\) and \(n\) are units. Put \(h=0\). We can solve
\[
             9u^2 T^2=F_n(u)-4P^3w^3
\]
because the right side is \(-27n^2\bmod p\), a nonzero square since \(p\equiv1\bmod3\). Here \(d=3uT/(2(4n-u^3))\) is integral locally. Formula (2) yields
\[
      3u^2 Z=P^2w^3+u^3+2n,\qquad
      3u^2(u-Z)=-P(Pw^3+2).
\]
Thus both \(Z\) and \(T(u-Z)/(Pw)\) are integral there, even at repeated prime factors of \(P\). At primes dividing \(u\) outside \(\mathcal S\), choose \(d=h=0\), so \(P\) is a unit and (2) is integral.

Combine the finite conditions on \(d\) and \(h\) by CRT with denominators supported on these same primes. Use sufficiently close approximations to preserve all integrality and congruence conditions. Outside this enlarged set every denominator in the formulas is a unit. Now fix \(d\) and let \(h=h_0+Bt\) with an integer \(B>0\) sufficiently divisible at the finitely many prescribed primes. This gives rational polynomials whose specializations are always integral and satisfy \(X+Y\equiv m\bmod M\). Multiplying \(B\) further by a common denominator of their coefficients, and by \(M\), gives integral coefficients with the congruence holding coefficientwise. The degrees computed in §2 are unchanged. The values \(m=(n-u^3)w^2\) are distinct for distinct \(u\), proving the claim.

[Five exact polynomial examples](Dec26SexticExamples.py) check the different cases at three with \(M=27\). For instance at \(n=108\) the multiplier is \(8244\), and the pair-sum discrepancy at parameter zero is \(-231005520\). It is a multiple of 27. The magnitude shows why a congruence alone leaves a gap.
