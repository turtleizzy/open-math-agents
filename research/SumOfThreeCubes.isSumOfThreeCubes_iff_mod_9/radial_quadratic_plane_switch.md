# A same-level linear switch between three radial planes

Let a rational triple of nonzero level have pair sum \(s=x+y\ne0\), difference \(w=x-y\) and \(\lambda=z/s\). Suppose \(5+8\lambda\) is a rational square. Equivalently \(\lambda=(u^2+u-1)/2\) for a rational \(u\). Choose a root with \(u\ne0\); for the three-plane statement also omit \(u=-1\). Set \(v=(1+u-u^2)/2\). The plane at \(\lambda\) maps to the plane at \(\lambda(1/u)\) by
\[
 (s,w,z)\longmapsto (u^2s,\ w/u,\ vs),
\]
where the displayed first two coordinates denote the new pair sum and difference. This preserves the *given* level exactly. Indeed \(\lambda-v=u^2-1,\ \lambda+v=u\), giving \(u^6+4v^3=1+4\lambda^3\), while \(s w^2\) stays fixed. The inverse uses \(1/u\). The level and quadratic-test identities have kernel certificates. [Lean identities and local tables](RadialQuadraticPlaneSwitch.lean)

Write \(u=a/b\) in lowest terms, \(b>0\), \(a(a+b)\ne0\). Selecting the other root \(-1-u\) and taking the reciprocal only permutes the three indices \(j\in\{b,a,a+b\}\), up to signs. In fact the two involutions on \(u\) have product of order three. Define
\[
 C_b=a^2+ab-b^2,\quad C_a=b^2+ab-a^2,\quad C_{a+b}=-a^2-3ab-b^2,
 \quad L=a^2+ab+b^2,\quad V=ab(a+b).
\]
For any \(h,T\in\mathbb Q\), the following three triples have the same level:
\[
 P_j=(j^2h+T/j,\ j^2h-T/j,\ C_jh),\qquad
               n=(L^3-6V^2)h^3+6hT^2 .
\]
Swaps of the first two coordinates account for signs of \(T\). All affine points of the original plane occur at \(j=b\). For each index \(\gcd(C_j,2j^2)=1\): \(C_j\) is odd by primitivity, and modulo a prime of \(j\) it is a nonzero square up to sign. A positive integer \(d\) clears \(P_j\) if and only if it clears both \(h,T/j\), since it clears both \(2j^2h,C_jh\), and then \(T/j\) follows from the first coordinate. Thus
\[
 D(P_j)=\operatorname{lcm}(\operatorname{den}(h),\operatorname{den}(T/j)).
\]
In particular if \(a=1\), the \(j=b\) to \(j=1\) step never increases the denominator. For any given point in this chart with \(h,T\) integers and \((b,T)=1\), its exact denominator \(b\) becomes one with no change in target. More generally the three displayed denominators give the exact outcome of using only these two changes of parameter.

There is a uniform restriction on the reached integer points. Integrality at even one index forces \(h,T\) integral. The integer \(S=L^3-6V^2\) is odd and satisfies \(9S-L^3=2((a-b)(2a+b)(a+2b))^2\ge0\). Hence \(h\) has the sign of \(n\), \(L|h|\le(9|n|)^{1/3}\), and \(6|h|T^2\le|n|\). Also \(n\not\equiv2\bmod4\): odd \(h\) gives odd \(n\), while even \(h\) gives \(4\mid n\).

For each of the hard classes \(3,6\bmod9\), there are \(\gg X^{2/3}/\log X\) distinct positive \(n\le X\) with a successful same-level prime-to-one step of the preceding type. Take \(a=1\), primes \(b\equiv1\bmod3\) of size a sufficiently small fixed multiple of \(X^{1/6}\), and positive \(T\) of size a sufficiently small fixed multiple of \(X^{1/2}\) with \(3\mid T,\ b\nmid T\). Take \(h=1\) for the class 3 and \(h=5\) for 6. Here \(3\mid L,\ 3\nmid V\), so \(S\equiv3\bmod9\). The parameters give \(\gg X^{2/3}/\log X\) pairs by the fixed-progression prime number theorem. For large \(b>0\), \(S(1,b)\) is strictly increasing. A coincidence for \(b\ne b'\) requires \(6(T-T')(T+T')=h^2(S(1,b')-S(1,b))\), a nonzero integer of size \(O(X)\). Each ordered prime pair contributes \(O_\epsilon(X^\epsilon)\) coincidences. Altogether \(O_\epsilon(X^{1/3+\epsilon})\) coincidences can be discarded.

## An integral-slope switch beyond the dyadic restriction

For any odd integer \(b>1\) and integers \(I,J\) with \(b^6+4I^3=1+4J^3\), the entire rational planes admit the same-level linear transfer
\[
 (s_{\rm old},w_{\rm old},z_{\rm old})=(b^2s,w/b,Is),\qquad
 (s_{\rm new},w_{\rm new},z_{\rm new})=(s,w,Js).
\]
If \((I,b)=1\), the output denominator always divides the input denominator. Indeed a clearing integer for the old triple makes both \(b^2s\) and \(Is\) integral after scaling, hence also \(s\), and likewise makes \(w\) integral. Parity of the new pair follows from that of the old pair since \(b\) is odd. If the new point is integral and \(w\) is a unit at all primes of \(b\), the old denominator is exactly \(b\).

When \(b\) is an odd prime, \((I,b)=1\), and the level is integral, this transfer satisfies the exact law
\[
             D(P_{\rm new})=\frac{D(P_{\rm old})}{\gcd(D(P_{\rm old}),b)}
\]
for **every rational input on the old plane**. To prove the terminal case, write the old point as \((A,B,C)/b\) of integral level \(n\). The old plane gives \(b^2 C=I(A+B)\), hence \(b\mid A+B\). Its cube equation modulo \(b\) now forces \(b\mid C\). The plane and coprimality then give \(b^3\mid A+B\). The new pair sum \(s=(A+B)/b^3\) and difference \(w=A-B\) are integers of the same parity. Thus the new mark is integral. The converse has exact old denominator \(b\) precisely when \(b\nmid w\); in an exact prime-denominator input \(C\equiv0,\ A+B\equiv0\bmod b\), so primitivity forces \(A-B\ne0\bmod b\). The kernel theorem includes both directions for actual integers and the original prescribed level. [Exact prime deletion in Lean](RadialIntegralPrimeDeletion.lean)

For the denominator formula when \(b\mid d=D(P_{\rm old})\), scale all spatial coordinates by \(d/b\). The level is still an integer and the old mark now has denominator \(b\); the terminal result shows \(D(P_{\rm new})\mid d/b\). For the reverse divisibility write \(e=(b^3-1)/2\). If \(x,y\) are the new spatial coordinates, the old triple has numerators \(x+e(x+y),y+e(x+y), bI(x+y)\) over denominator \(b\). Thus \(d\mid b D(P_{\rm new})\). If \(b\nmid d\), the forward map preserves integrality by the previous lattice argument, and the same reverse divisibility gives equality. The exact law removes one prime power on a prescribed target with a mark on a specified plane. Finding such a global mark for an arbitrary target remains open.

One example with different dyadic behavior is \(47^6+4(-2620)^3=1+4(-2482)^3\). It arises by imposing \(\lambda-v=(u^2-1)/16\) on \(u^6+4v^3=1+4\lambda^3\); the resulting square condition has a rational point at \(u=1/47\). On this pair of fixed planes the old denominator 47 reaches one for \(\gg_\epsilon X^{2/3-\epsilon}\) distinct positive levels \(n\le X\) in each of the simultaneous classes \(n\equiv2\bmod4,\ n\equiv\pm3\bmod9\). Indeed take integer \(s\equiv2\bmod4\), \(w\) divisible by 12 and prime to 47. Choose \(s\bmod3\) to set the desired common sign of the three unit coordinates, since \(J=-2482\equiv-1\bmod3\). Take \(s,w\) in a fixed rectangle scaled by \(X^{1/3}\) on which \(0<N<X\); the ratio \(w/s\) may be taken sufficiently large for this fixed negative \(K=1+4J^3\). There are \(\gg X^{2/3}\) parameter pairs. Each \(s\) divides \(N\); fixing \(N,s\) fixes \(w^2\), so the elementary divisor bound controls multiplicity.

## Four fixed planes with local prime-to-one transfers

The following four choices cover every prescribed nonzero admissible \(n\) except possibly the simultaneous conditions
\[
                n\equiv\pm3,\pm12\bmod27,\qquad n\equiv\pm2\bmod7 .
\]
Precisely, for at least \(139\) of the \(147\) admissible classes modulo 189 there is a row on which the new plane at the actual level \(n\) has an integral local point at **every** finite prime. The old point supplied by the same fixed linear map is integral away from \(b\), and has a pole of exact order one at \(b\). The four integer equalities and residue data at 7 and 27 have Lean certificates.

| \(b\) | \(I\) | \(J\) | Levels addressed at 3 | Levels addressed at 7 |
|---:|---:|---:|---|---|
| 17 | 120 | 198 | \(n\equiv0,\pm1,\pm2\bmod9\) | all |
| 17 | −184 | −58 | \(n\equiv\pm3\bmod27\) | \(n\not\equiv\pm2\bmod7\) |
| 47 | −2620 | −2482 | \(n\equiv\pm12\bmod27\) | \(n\not\equiv\pm2\bmod7\) |
| 257 | −56734 | −47998 | \(n\equiv\pm21\bmod27\) | all |

Write \(F_J(x,y)=x^3+y^3+J^3(x+y)^3\). At 2 each \(J\) is even, so choosing \(x\) odd and the parity of \(y\) gives a residue point with odd first derivative. At 3 with \(J=198\), each indicated residue has a solution modulo 9 with \(x\) a unit, including \((1,-1)\) at zero. Varying \(x\) by \(3t\), the increment divided by 9 is \(t(x^2+J^3(x+y)^2)\bmod3\), with a unit coefficient. This lifts to exact equality at all 3-adic precisions. On each of the other three planes \(F_J(1,1)=2+8J^3\) has valuation one and takes the value in the table modulo 27. A 3-adic unit congruent to 1 modulo 9 is a cube, so unit scaling and negation cover precisely the asserted classes. At 7 the finite tables suffice for unit \(n\) since Euler's identity gives a unit derivative. At any odd \(p>3\) dividing \(n\), take \(w=x-y=1\) and solve \(s((1+4J^3)s^2+3)=4n\) near \(s=0\). This works also when \(p=b\) and gives unit \(w\).

For \(p>3,\ p\nmid n\) dividing \(K=1+4J^3\), use the unit root \(s=4n/3,\ w=1\bmod p\). At 5 in the remaining cases cubing is bijective, so any nonzero value of the nonzero binary cubic gives all unit values by scaling. For \(p\ge11,\ p\nmid Kn\), the smooth projective plane cubic \(F_J(x,y)=nt^3\) has at least \(p+1-2\sqrt p>3\) points. Removing its at most three points on \(t=0\) leaves an affine point. If \(p=b\), then \(p\ge17\), so one can also omit the at most three points \(x=y\), retaining unit \(w\). All these nonsingular residual points lift. At the real place take \(s\) sufficiently small of the sign of \(n\) and solve for a real \(w\).

For each covered \(n\) and any \(M\ge1\), these same fixed planes give \(\gg_{n,M}X^{2/3}/(\log X)^3\) distinct squarefree \(1\le k\le X\), congruent to 1 modulo \(M\) and prime to \(6bnM\), with every prime divisor exceeding \(X^\eta\) for an absolute \(\eta>0\), **on which the given same-level linear prime-to-one transfer succeeds globally at level \(nk\)**. Use integer \(x,y\) in fixed local progressions through the prescribed primitive points, retaining \(v_p(N)=v_p(n)\) and \(N/n\equiv1\bmod p^{v_p(M)}\) at the required primes, and \(p=b\) difference a unit. Apply the degree-three sieve to \(N=F_J(x,y)\) in a real box of scale \(H\asymp_{n}X^{1/3}\) of the correct sign. The cubic has a distinct linear and separable quadratic factor. At extra fixed bad primes a primitive unit value exists: for \(p\ge5\) it is a nonzero polynomial of degree three on the projective line, even when \(K=0\bmod p\). At the good primes the forbidden density is at most \(3/p+1/p^2\); a squarefree sieve modulus \(e\) has error \(O(4^{\omega(e)}(H+e))\) from rectangular residue counting. The dimension-three lower sieve to level \(H^{1/3}\) leaves \(\gg H^2/(\log H)^3\) pairs free of primes up to \(H^\theta\), outside the fixed local data. Explicitly remove nonprimitive pairs and prime squares in the remaining linear or quadratic factor by determinant spacing at the at most three simple projective roots modulo \(p^2\); the total removal is \(O(H^{2-\theta}+H\log H)\) since \(p\ll H\). For each surviving \(N\), \(s=x+y\) is a nonzero signed divisor of \(N\) and determines \(w^2\). Here \(\tau(|N|)=O_n(1)\) since the new squarefree factors are all large. This gives the distinct count. [Same local sieve with four rather than three roots](prescribed_radial_prime_summand.md#four-rational-factors-and-the-count)

Even for the eight remaining classes, this multiplier statement applies if \(63\nmid M\). If \(7\nmid M\), choose the correct row at 3 and a local unit \(k\) at 7 so \(nk\bmod7\) is represented. If \(7\mid M,\ 9\nmid M\), choose the fourth row at hard \(n\) and prescribe the sign at 3 so its local level divided by \(n\) is \(1\bmod3\) when necessary. No mod-9 condition on the quotient is then required. The excluded residue classes for the all-local prescribed level concern these four fixed planes. Even in the covered classes, obtaining a global mark at \(k=1\) remains an arithmetic question: on each fixed integral slope one must find a signed divisor \(s\mid n\) for which \(3sw^2=4n-(1+4J^3)s^3\) with the required integer parity.

For example, the first row is everywhere locally soluble at \(n=2\) with the stated old prime behavior. Its specific output plane has no integer point of that level: \(K=1+4\cdot198^3>8\), and \(8=Ks^3+3sw^2\) would require a positive integer \(s\), making the right side at least \(K\). The level itself has the elementary triple \((1,1,0)\). The gap between this plane's local and global assertions is thus already visible on a represented level.
