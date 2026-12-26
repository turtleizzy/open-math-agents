# Large least denominators on locally integral slices

For \(D>0\) write \(d(D)\) for the least positive common denominator of any rational pair on
\[
                      x^3+y^3=D,
\]
taking the value \(+\infty\) if there is no pair. The two reduced denominators coincide by taking denominators of \(x^3=D-y^3\). Changing the sign of \(D\) changes neither the heights in question nor the denominator primes.

We prove the following quantitative results. Here \(p\) is prime, \(X\ge 3\), \(1\le T\le X^A\), and implied constants may depend on \(A\).

* For \(X\le p\le2X\), in either of the following two families, at most
\[
                    O_A\big(X^{3/4}\log X+(T^3/X^2)^{1/9}\big)            \tag{1}
\]
  primes satisfy \(d(D)\le T\).

| \(D\) | Condition | Pointwise bound |
| --- | --- | --- |
| \(p\) | \(p\equiv8\bmod9\) | \(4d(D)^3\ge p^2\) |
| \(9p\) | \(p\equiv1\bmod9,\ 3\) a noncube modulo \(p\) | \(4d(D)^3\ge3p^2\) |

  In both rows, every least pair is integral at 2, at 3 and at every prime \(q\equiv2,5\bmod9\). Further, \(q\equiv4,7\bmod9\) never divides its denominator when \(D\) is a cube modulo \(q\). These are simultaneous conclusions at infinitely many primes. In both rows \(d(D)\) is finite with the external inputs below. For any \(\Delta(p)\to\infty\), outside a relative density zero set in the respective family,
\[
                       d(D)>\frac{p^{11/3}}{(\log p)^3\Delta(p)}.         \tag{2}
\]

* For **all cubefree** \(X\le D\le2X\), the number with \(d(D)\le T\) is
\[
                         O_A\big(X^{3/4}(\log X)^2+T\log X\big).         \tag{3}
\]
  Even allowing arbitrary cube factors, all but \(o(X)\) integers in this range have \(d(D)>X/((\log X)\Delta(X))\) for every fixed function \(\Delta(X)\to\infty\).

* The last section transfers these statements to integer coordinates \(z\) on levels \(n=x^3+y^3+z^3\). For almost all admissible \(0<|n|\le X\) there are \(\gg X^{1/3}/(\log X(\log\log X)^2)\) different locally integral slices with rational pairs but **every** rational pair there has denominator
\[
       > \begin{cases}
        X^{11/3}/((\log X)^3(\log\log X)^9), & n\equiv0,\pm1,\pm2\bmod9,\\
        X/((\log X)^2(\log\log X)^3), & n\equiv\pm3\bmod9 .
       \end{cases}                                                     \tag{4}
\]
  The least pairs also obey several specified local constraints. A separate version keeps the [growing set of local conditions](Dec26PowerSaving.md) at the cost of weakening (4) to \(X^{1-\varepsilon}\) and reducing the number of slices. These restrictions on the chosen coordinates leave the original integral problem open.

The arithmetic bounds in the table and the prime exclusions are proved in Lean with the existence hypotheses explicit. The counting and transfer are paper proofs. For the first row use the [Burungale–Tian preprint on Sylvester's conjecture](https://arxiv.org/abs/2609.14893) as an external theorem. For the second row the argument works for every split \(p\) at which 3 is a noncube until the restriction \(p\equiv1\bmod9\) is indicated. Then \(9p\) has no inert prime factor and has valuation two at 3, giving root number \(-1\) by [Kezuka, Proposition 4.1](https://arxiv.org/pdf/2110.05521#page=13). Use [three-isogeny parity and the external finiteness theorem](Dec26IntegerCoordinateBSD.md) for positive rank. The same parity argument would also suffice in the first row.

## A prime \(p\equiv8\bmod9\)

Put \(\omega^2+\omega+1=0\), write \(R=\mathbb Z[\omega]\), \(Q(r,l)=r^2-rl+l^2\), and write \(C_{\rm re},C_{\rm im}\) for the two integral coefficients of \(C\in R\). As in the [previous descent](Dec26Image63Frequency.md), primary means the norm is prime to 3 and \(3\mid C_{\rm im}\). We recall the descent step used here and at \(9p\).

Suppose \(a^3+b^3=Dd^3\) is a least pair, with \(D\) cubefree, so \(\gcd(a,b)=1\). For \(a+b=3s\) put
\[
                  T_0=(a-s)+s\omega,\qquad M=N(T_0).
\]
Then \((s,M)=1,\ 3\nmid M,\ 9sM=Dd^3\). Suppose \(3\mid d\), hence \(s=3v,\ vM=D(d/3)^3\). If \((D,M)=1\), then \(M=w^3,\ v=Dh^3,\ d=3hw\). The primary factor \(T_0\) is coprime to its conjugate and therefore is a cube \(B^3\). Writing \(B=r+l\omega\) gives \(rl(r-l)=Dh^3\). The three factors are pairwise coprime. If one contains the full coefficient \(D\), that factor is \(D\) times a cube and the others are cubes, with signs allowed. The additive relation \(l+(r-l)=r\) then yields a pair representing \(D\) with denominator at most \(|h|<d\), impossible. This is the [descent at three](Dec26Image63Descent.lean).

For \(D=p\) with \(p\equiv8\bmod9\), primitivity and inertness imply \(p\nmid M\). The descent excludes \(3\mid d\), and also \(3\mid a+b\). Exactly one of \(a,b\) is a multiple of three by reduction modulo nine. Interchange them if needed to make \(C=a+b\omega\) primary. Inertness again forces \(p\nmid N(C)\). Hence
\[
        a+b=p u^3,\qquad N(C)=w^3,\qquad C=B^3,\qquad d=uw,
\]
with \(u,w>0\). The cube assertion uses coprimality with the conjugate as above. Its possible unit factor is a sign by primarity and can be absorbed in the cube. For \(B=r+l\omega\) this gives
\[
   G(r,l)=r^3+l^3+3r^2l-6rl^2=p u^3,\qquad
   d=u Q(r,l),\qquad 4d^3\ge p^2u^9.                                  \tag{5}
\]
The inequality follows from \(4Q(a,b)=(a+b)^2+3(a-b)^2\). We have \((r,l)=1,\ 3\nmid u\). [Lean proof of (5) and the lower bound for any pair](Dec26Image63Inert.lean)

Set \(T_1=\omega C\). Its trace is \(-p u^3\). At an inert \(q\mid d\), the norm is nonzero modulo \(q\) by primitivity, so \(q\mid u\) and \(T_1^2\) reduces to a nonzero rational residue. Every rational residue is a cube in \(\mathbb F_{q^2}\). Thus \(T_1\) and consequently \(\omega\) are cubes there, forcing \(9\mid q^2-1\), or \(q\equiv8\bmod9\). At a split \(q\mid d\), choose a reduction \(f:R\to\mathbb F_q\) with \(f(T_1)\ne0\). If \(q\mid u\) then \(f(T_1)^2=-w^3\), so \(f(T_1)\) is a cube. If \(q\mid w\) then \(f(T_1)=-p u^3\), a cube when \(p\) is. In each such case \(f(\omega)\) is a cube, forcing \(9\mid q-1\). This proves the [denominator exclusions](Dec26Image63InertLocal.lean).

## The level \(9p\) for \(p\equiv1\bmod3\), with 3 a noncube modulo \(p\)

For \(D=9p\) the minimizing pair necessarily has \(3\mid a+b\), so \(sM=pd^3\) in the earlier notation. If \(3\mid d\) and \(p\nmid M\), we can use the descent. Indeed in a pairwise coprime product with additive relation and product \(9p h^3\), the factors containing 9 and \(p\) must coincide. Otherwise, reduction modulo \(p\) forces 9 to be a signed cube of a ratio of units, contrary to 3 being a noncube. [Concentration and primitivity](Dec26Image63Nine.lean)

If \(3\mid d\) and \(p\mid M\), we have \(27\mid s,\ M=pw^3\). The primary element \(T_0\) has the form \(JB^3\), for \(J=J(\chi,\chi)\) the Jacobi sum of one of the two cubic characters modulo \(p\). This follows from primitivity and \(N(J)=p\) as in the [prime case](Dec26Image63Frequency.md). The second coefficient of \(B^3\) is divisible by 9 since \(3\nmid N(B)\). Thus \(9\mid s\) forces \(9\mid J_{\rm im}\), equivalent by the [supplementary law](Dec26Image63Supplement.lean) to \(\chi(3)=1\). This is also impossible. Hence [\(3\nmid d\)](Dec26Image63NineThree.lean).

Now \(s\) is a unit at three. Swap \(a,b\) if needed to get \(a\equiv s\bmod3\), and normalize
\[
       T_0=\omega C,\qquad C=(2s-a)+(s-a)\omega,\qquad C_{\rm re}-C_{\rm im}=s.
\]
This \(C\) is primary. Write \(M=Kw^3,\ s=L u^3,\ d=uw,\ KL=p\), with all factors positive. If \(K=1\) then \(C=B^3\), and put \(\psi=1\). If \(K=p\) then \(C=J B^3\), and put \(\psi=\chi\) with \(J\) as above. In both cases the [ramified multiplication law](Dec26RamifiedSymbol.lean) and the supplementary law give
\[
        C_{\rm im}\equiv3 C_{\rm re}\,\psi(3)_{\rm im}\pmod9,
  \qquad M\equiv s^2(1+3\psi(3)_{\rm im})\pmod9.
\]
Since \(w^3\equiv1\bmod9\) by reduction first modulo three, and \(u^6\equiv1\bmod9\), this determines the choice.
* If \(K=1\) then \(p^2\equiv1\bmod9\), so \(p\equiv1\bmod9\).
* If \(K=p\) then \(\chi(3)=\omega^{(p-1)/3}\), so \(p\not\equiv1\bmod9\).

[Congruence proof](Dec26Image63NineClass.lean) · [Factorization with the choice of character](Dec26Image63NineMark.lean)

Here is the denominator criterion for the full split family. For \(q\ne3,p\) prime, put \(E(q)=(q^2-1)/3,\ e=(p-1)/3\). Then
\[
      q\mid d,\quad 9p\text{ a cube modulo }q
          \quad\Longrightarrow\quad
      3^{E(q)\bmod3} q^{e\bmod3}\text{ a cube modulo }p.                \tag{6}
\]
To prove this, use \(T_0-\overline{T_0}=\delta L u^3\), where \(\delta=1+2\omega,\ \delta^2=-3\). At an inert \(q\mid d\) the norm is nonzero, \(q\mid u\), and \(T_0\) reduces to a nonzero rational residue. The [twofold Frobenius identity](Dec26CubicReciprocity.lean) gives \(\omega^{E(q)}\psi(q)=1\), also valid for \(K=1\) by the cube formula. At a split \(q\mid d\) choose \(f(T_0)\ne0\) as before. If \(q\mid u\), the identity \(f(T_0)^2=Kw^3\) makes \(Kf(T_0)=(f(T_0)/w)^3\). If \(q\mid w\), then \(Kf(T_0)=p f(\delta)u^3\), a cube because \(\delta^4=9\) and \(9p\) is a cube. Thus the [onefold Frobenius identity](Dec26Image63Split.lean) gives \(\psi(q)=\omega^{(q-1)/3}\), also valid for \(K=1\). Equivalently \(\omega^{E(q)}\psi(q)=1\). Raise to \(e\) and use \(\chi(3)=\omega^e\) if \(K=p\). If \(K=1\) both \(e,E(q)\) are multiples of three. This proves (6). [Local computations](Dec26Image63NineLocal.lean) · [Single test and coordinate theorem](Dec26Image63NinePrime.lean)

For \(p\equiv1\bmod9\) the test (6) forces \(q\equiv\pm1\bmod9\) whenever \(9p\) is a cube modulo \(q\) and \(q\mid d\), including trivially \(q=p\). This proves the simultaneous exclusions. In this case \(K=1\). Setting \(B=r+l\omega\) yields
\[
     F(r,l)=r^3+l^3-3r^2l=p u^3,\qquad
     d=u Q(r,l),\qquad 4d^3\ge3p^2u^9.                               \tag{7}
\]
Indeed \(4N(C)=3s^2+(C_{\rm re}+C_{\rm im})^2\), and again \((r,l)=1,\ 3\nmid u\). [Lean proof of (7) and the lower bound for any pair](Dec26Image63NineHeight.lean)

## Counting primitive binary cubic values

Use \(H=F,G\) in (7) or (5), and for (3) use \(H(r,l)=r^3+l^3\). In the last case take \(r,l\) to be the primitive cleared numerators and \(u=d\). In each case count
\[
      (r,l)=1,\quad 1\le u\le U,\quad
      H(r,l)=j u^3,\quad X\le j\le 2X ,
\]
where \(U=(4T^3/X^2)^{1/9}\) for \(F,G\), and \(U=T\) in the last case. Restrict to \(3\nmid u\) for \(F,G\). We may suppose \(U\ge1\). The Euclidean length \(R\) of \((r,l)\) satisfies
\[
                       X^{1/3}u\ll R\ll_A X^{O_A(1)}.
\]
The upper bound follows from \(Q(r,l)\le T\) for \(F,G\). In the last case \(r+l\ge1\), so \(Q(r,l)\le 2X T^3\). Thus all these bounds allow arbitrary real cancellation in a rational pair.

For fixed \(u\), primitivity and monicity give \((l,u)=1\). Count the solutions in classes
\[
          r\equiv \rho l\bmod u^3,\qquad H(\rho,1)\equiv0\bmod u^3 .
\]
Write \(a(u)\) for the number of such classes, zero at excluded \(u\) and one at \(u=1\). The determinant of any two vectors in one class is divisible by \(u^3\).

We need the following elementary means, for \(Y\ge1\).
\[
    \sum_{u\le Y}a(u)\ll
       \begin{cases}
           Y,& H=F,G,\\
           Y\log(2Y),& H(r,l)=r^3+l^3 .
       \end{cases}                                                    \tag{8}
\]
For \(F,G\) at a prime \(q\ne3\) the two root conditions each reduce to \(y^3-3y+1=0\) by \(x=1-y\) and \(x=3/(1+y)-1\), respectively. The fractional change loses no root since \(G(-1,1)=9\) and \((-1)^3-3(-1)+1=3\). The three distinct roots are \(\zeta+\zeta^{-1}\) for inverse pairs of primitive ninth roots of unity. Frobenius fixes one exactly when \(q\equiv\pm1\bmod9\), in which case it fixes all three. Lifting uniquely and applying CRT shows that \(a\) is multiplicative, with \(a(q^j)=3\) for \(j\ge1\) at those primes and zero otherwise.

Take a Dirichlet character \(\theta\) of order three modulo nine. Then \(a\) is bounded coefficientwise by \({\bf1}*\theta*\bar\theta\) under Dirichlet convolution. The local generating functions for the majorant are \((1-t)^{-3}\) for \(q\equiv\pm1\bmod9\), \((1-t^3)^{-1}\) at the other \(q\ne3\), and \((1-t)^{-1}\) at 3. The partial sums of \(\theta*\bar\theta\) are \(O(\sqrt Y)\) by splitting the hyperbola at \(\sqrt Y\) and using bounded partial sums of both characters. Convolution with the constant function \({\bf1}\) now gives \(O(Y)\).

For \(r^3+l^3\) the local counts at \(q\ne3\) are three for \(q\equiv1\bmod3\) and one otherwise. At \(3^j\) the count modulo \(3^{3j}\) is three for \(j\ge1\) since \(v_3(x^3+1)=1+v_3(x+1)\) for \(x\equiv-1\bmod3\). Away from three a coefficientwise majorant is \({\bf1}*{\bf1}*\theta_2\) with \(\theta_2\) the quadratic character modulo three. Its local generating functions there are \((1-t)^{-3}\) and \((1-t)^{-1}(1-t^2)^{-1}\). The bounded partial sums of \(\theta_2\) give the \(O(Y\log(2Y))\) bound for this majorant by summing the divisor function. Summing over the possible powers of three, with weights at most three, proves (8).

All three binary forms have simple zeros on the circle. On a dyadic annulus of inner radius \(R_0\), the relevant directions therefore lie in \(O(1)\) arcs of length
\[
                        \ll \min(1,Xu^3/R_0^3).
\]
We may split into arcs shorter than \(\pi/2\). Distinct primitive vectors in one such arc are noncollinear and in one residue class their directions differ by at least \(u^3/(4R_0^2)\) by the determinant bound. Thus we count \(O(1+X/R_0)\) per class. Summing the annuli gives \(O_A(\log X+X^{2/3}/u)\) per class for \(u\le X^{3/4}\).

For \(u>X^{3/4}\), the first possible radius already satisfies \(R\gg X^{13/12}\). We can improve to \(O_A(1)\) per class as follows. Work in a fixed small arc about each real zero separately. Outside these arcs \(R\ll X^{1/3}u\) and there are only \(O(1)\) annuli, each with \(O(1)\) vectors. Inside one arc, two distinct vectors of lengths \(R_1\le R_2\) have angular distance \(O(Xu^3/R_1^3)\) by the simple zero. Hence
\[
                    u^3\ll X u^3 R_2/R_1^2,\qquad R_2\gg R_1^2/X .
\]
After dividing lengths by a sufficiently large constant times \(X\), each successive length is at least the square of its predecessor. The first normalized length is \(\ge X^{1/13}\) for large \(X\), and the last is \(X^{O_A(1)}\), proving the claim.

Summing both ranges by (8) and partial summation gives (1) and (3), including the cases \(U<X^{3/4}\). In (1) at the threshold in (2) the second term is \(o(X/\log X)\), taking the infimum of \(\Delta\) on the dyadic interval. Each family has \(\gg X/\log X\) primes there by the prime number theorem in progressions and the [fixed cubic nonresidue estimate](Dec26Image63Frequency.md). This proves (2) by dyadic summation.

To remove cubefreeness from the density assertion after (3), write \(g\) for the positive gcd of the two cleared numerators. Then \((g,d)=1,\ g^3\mid D\), and the primitive numerator argument applies at \(D/g^3\) with the same denominator, regardless of any remaining cube factors. For \(g\le G_0=\min(X^{1/12},\Delta(X)^{1/3})\), use (3) with \(X/g^3\) in place of \(X\) and \(T=X/((\log X)\Delta(X))\), enlarging \(A\) to 2 if needed. Summing gives
\[
                   O\big(X^{3/4}(\log X)^2+G_0 T\log X\big)=o(X).
\]
The remaining \(D\) number \(O(X/G_0^2)\) by summing over cube divisors. This proves the assertion.

## Integer coordinates and simultaneous local conditions

In (4) we can require \(2X^{1/3}\le |z|\le3X^{1/3}\). In the first row the residual is a signed prime \(p\equiv8\bmod9\) and all the simultaneous prime exclusions in the table apply. For \(v_3(n)=2\) or \(n\equiv\pm1\bmod9\), there is also the option of a signed residual \(9p\) in the second family of the table, with the same conclusion as in the first row of (4). In these cases one can additionally demand integrality of the least pair throughout **any fixed finite set** of primes \(q\equiv4,7\bmod9\), excluding 7 when \(n\equiv\pm3\bmod7\).

In the last row of (4), the residual is a signed prime \(p\equiv7\bmod9\). Here one can require \(9\nmid d(p)\) and integrality of the least pair throughout **any fixed finite set** of primes other than 3, again excluding 7 when \(n\equiv\pm3\bmod7\). In all versions the count constant can depend on the fixed set. Only this last row requires the [prime denominator test at \(p\equiv7\bmod9\)](Dec26Image63Prime.lean) and the [Dasgupta–Voight rank theorem](https://arxiv.org/pdf/1707.05874#page=1).

Here are the choices for the transfer. Set \(sn+v^3=hp,\ z=-sv\), with \(s\in\{1,-1\}\), \(h=1\) or \(9\), and \(2X^{1/3}\le v\le3X^{1/3}\). At 3 choose \(v\) as follows.

* For \(h=1,\ p\equiv8\bmod9\) choose \(sn\equiv0,7,8\bmod9\) and add the cube residue \(-1,1,0\), respectively.
* For \(h=1,\ p\equiv7\bmod9\) choose \(sn\equiv6\bmod9\) and add 1.
* For \(h=9\) arrange \(sn+v^3\equiv9\bmod81\). For \(n\equiv\pm1\bmod9\) this uses that the unit cubes modulo 81 are precisely the units \(\pm1\bmod9\), by cyclicity. For \(v_3(n)=2\) choose \(s\) so \(sn/9\equiv1\bmod3\). Then \(v=3w\) with \(w\equiv(1-sn/9)/3\bmod3\) works.

Require \(sn+v^3\) odd. At 7 take a nonzero cube residue for this sum unless \(n\equiv\pm3\bmod7\), in which case take \(\pm2\bmod7\). At every additional tested prime require a nonzero cube, using [the same Hasse argument](Dec26Image63Frequency.md). These choices give finitely many fixed progressions \(v\equiv r\bmod M\) with \(81\mid M\). At \(h=9\) the affine local points at 3 are supplied by \(x=1,\ y=3t-1\) and Hensel lifting \(t(1-3t+3t^2)=p\) with unit derivative modulo three. The other local claims follow from [the prime-by-prime proof](fixed_coordinate_rank.md).

For \(p\equiv8\bmod9\) no cubic tests at \(p\) are needed. For \(h=9\) require 3 to be a noncube modulo \(p\). For \(p\equiv7\bmod9\) require 3 and the fixed set of tested primes all to be noncubes modulo \(p\). Every selected prime slice therefore has all the claimed properties apart from the size bound.

For completeness the [uniform prime estimate and transfer](Dec26Image63Frequency.md) give the asserted logarithmic counts with the following parameter changes. Put \(L=\log X,\ R_0=L^{1000},\ Q_0=3R_0\). Use the same \(g,g_0\) on \([\sqrt X,40X]\) with the fixed tests, dropping the factor \(1_{j\equiv1\bmod3}\) for \(p\equiv8\bmod9\) and omitting the exceptional term in all cases. The prescribed polynomial values themselves already fix the progression modulo nine. Estimate (2) there still holds for \(d\le R_0\). For the constant term use the same prime theorem and Siegel's bound \(1-\beta\gg_\epsilon f^{-\epsilon}\) with \(\epsilon=1/4000\) for \(f\le Q_0\), giving error \(O(X\exp(-c L^{3/4}))\) from an exceptional zero on this interval. The nonconstant terms use just the fixed nonreal Hecke characters twisted by norm characters as in that estimate. The sieve model requires only the same inclusion–exclusion up to order \(\lfloor\sqrt L\rfloor+O(1)\). Its lower bound on the polynomial progression is now \(\gg N/(\log L)^2\) by the normalized product there, since the density of the fixed tests is a positive constant. Here \(N\asymp X^{1/3}/M\) is the number of inputs. In the minor arc bound the fourth power divided by \(N^4\) is
\[
              \ll N^{-1}+(\log N)^{3/2}(R_0^{-1/4}+N^{-1/2}),
\]
which still gives \(|U|\ll N R_0^{-1/20}\) in the notation there. The major arc bound and Parseval thus give \(O(XN^2R_0^{-9/100})\) for the summed square error over shifts. Since \(M,h,r,s\) have only finitely many choices and \(n\mapsto (sn+r^3)/h\) is injective at fixed choices, the weighted lower bound survives up to an absolute factor for all but \(o(X)\) levels. Dividing by \(\log(40X)\) gives the claimed number of primes.

All the \(p\) are comparable to \(X\). At the thresholds in (4), (1) and (3) bound the number of bad primes by \(O(X/(L(\log L)^3))\). Each bad prime accounts for at most \(O(X^{1/3})\) pairs \((n,z)\). Therefore only \(O(X/\log L)\) levels can lose half the count. This finishes (4).

Two further consequences use exactly the same incidence bound.

1. In the [power-saving theorem](Dec26PowerSaving.md), require also \(d(|n-z^3|)>X^{1-\varepsilon}\), for any fixed \(\varepsilon>0\). The selected residuals are cubefree, of size comparable to \(X\), so (3) removes only \(O_\varepsilon(X^{1-\min(\varepsilon/2,1/8)})\) possible residuals. After multiplying by \(O(X^{1/3})\) and dividing by half the lower count \(X^{1/3-o(1)}\), the number of levels lost still has a power saving. This conclusion inherits the external finiteness input for the two-prime case.
2. In the [two-place theorem](Dec26Image63TwoPlaces.md), one can simultaneously require \(d(|n-z^3|)>X/((\log X)\Delta(X))\), with each fixed \(\Delta(X)\to\infty\). Use the unrestricted version of (3) and the \(\gg X^{1/3}\) lower count. This also inherits the external finiteness input. It bounds the denominator of every pair from below, including those realizing the local requirements.

These statements describe many slices on which rational points survive strong simultaneous local restrictions and yet require large denominators. Other coordinates on a given level may still have integral pairs.
