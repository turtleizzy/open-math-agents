# Coupled descent on three reciprocal twists

This is a paper argument about the [primitive reciprocal construction](Dec27Reciprocal.md). It provides necessary conditions for matching. It addresses the hard branch \(d\equiv\pm2\bmod9\), which includes \(v_3(n)=1\) with \(z\equiv n/3\bmod3\).

Assume \(d\equiv\pm2\bmod9\), \(6\mid a\), \(c\) coprime to \(ad\), \(g\) prime to six. Let
\[
 H=da^3-c^3,\quad D=dH,\qquad u=dg a^2-cr,\quad v=ar-g c^2,
 \qquad (u,v)=1.
\]
All source coefficients are integral. In particular \(au+cv=gH\). Take \(acg\ne0\). Suppose a match exists with
\[
 R^3+C^3=dc^3,\quad R^3+A^3=d^2a^3,\quad
 X=gC+\frac{aud}{A^2+AC+C^2}\in\mathbb Z,\qquad R,A,C\in\mathbb Q.
\]
The other output conditions may be dropped for the results of this note. In the primitive unit construction the hypotheses on \(a,c,g\) can be secured by making the auxiliary modulus divisible by \(6d\).

Write \(F_m:x^3+y^3=m\), with origin \(O=[1:-1:0]\). Take
\[
 P=(R/c,C/c)\in F_d,\quad Q=(R/a,A/a)\in F_{d^2},\qquad
 L=(A,-C)\in F_D.
\]
Let \(K=\mathbb Q(\omega)\) with \(\omega^2+\omega+1=0\) and write
\[
 \kappa(x,y)=-\omega^2\frac{x+\omega y}{x+\omega^2 y}
 \quad\text{in } K^\times/K^{\times3},\qquad \kappa(O)=1.
\]
The subscript \(m\) is suppressed.

**The coupling.** The following hold simultaneously.

* \(\kappa(L)=\kappa(P)\kappa(Q)\). In particular the class of \(L\) is supported on split primes of \(d\), even when \(H\) has many further prime factors.
* If \(d\) is odd, at the inert prime 2 the classes of \(P,L\) agree and are nontrivial. The class of \(Q\) is trivial there. In particular \(v_2(R)<v_2(a)\).
* If \(d\) is odd, some rational prime \(\ell\mid d\) with \(3\nmid v_\ell(d)\) must split in \(K\). If there is only one such prime then \(\kappa(Q)=1\) globally.
* There is a second explicit point \(L'\) of \(F_D\) with \(\kappa(L')=\kappa(Q)\). In particular
\[
 \operatorname{rank}F_D(\mathbb Q)\ \ge\
 \dim_{\mathbb F_3}\langle d,H\rangle-1+
 \dim_{\mathbb F_3}\langle\kappa(P),\kappa(Q)\rangle,                 \tag{1}
\]
where the first span uses rational cube classes. If \(H\) is a noncube then \(d,H\) are independent since \((d,H)=1\). For odd \(d\) the bound is then at least two and becomes three if \(\kappa(Q)\ne1\).

## Global equality

For \(x^3+y^3=m\) and \(\ell\ne3\), after removing common local powers of \(\ell\) the three factors \(x+y,x+\omega y,x+\omega^2 y\) vanish at disjoint primes over \(\ell\). The valuations of \(\kappa\) are therefore multiples of three outside \(3m\). At inert or ramified primes they are zero by norm one.

Let \(\ell\mid d\) split and write \(e=v_\ell(d)\). If \(3\mid e\) all three classes have zero valuation modulo three by the same factorization since \(\ell\nmid H\). Otherwise fix one prime above \(\ell\). In each matching equation the right side has valuation prime to three, so \(R,A,C\) have the same valuation \(k\). Write
\[
 R/C\equiv-\omega^j,\qquad R/A\equiv-\omega^l
\]
in the chosen residue field, with exponents modulo three. The valuations modulo three of \(\kappa(P),\kappa(Q)\) are \(ej,2el\), respectively. For instance when \(j=1\) the numerator of the normalized ratio has valuation \(e-3k\) and the denominator is a unit. Since \(A/C\equiv\omega^{j-l}\) and \(v_\ell(D)=e\), the valuation for \(L\) is \(e(j-l)\), as required.

For \(\ell\mid H\) one has \(\ell\nmid 3dac\) and \(au,cv\) are units by \(au+cv=gH\) and primitivity. Write \(J=A^2+AC+C^2\). If \(C\) is integral there, so is \(A\) and \(X\) forces \(v_\ell(J)\le0\). Thus neither factor \(A-\omega C,A-\omega^2 C\) has positive valuation. If \(C\) has a pole of order \(-k\), \(A\) has the same pole. Unless \(A/C\equiv1\), the equality \((A-C)J=dH\) gives \(v_\ell(d/J)=k-v_\ell(H)<k\), impossible for \(X\). If \(A/C\equiv1\), both factors have valuation \(k\). This proves equality of valuations modulo three at all finite primes.

The residual class is an Eisenstein unit modulo cubes, by Euclidean division in \(\mathbb Z[\omega]\). To fix it use \(\varpi=1-\omega\). At three \(C\) cannot have a pole, since then \(A/C\equiv1\bmod3\) and \(v_3(J)=2v_3(C)+1<0\), contradicting integrality of \(X\). So \(R,A,C\) are integral there. Because \(d\equiv\pm2\bmod9\) and \(3\nmid c\), both \(R,C\) are units with \(R\equiv C\bmod3\). Also \(A\equiv-R\bmod3\). Thus \(P,L\) have congruent unit coordinates, so their displayed \(\kappa\)'s are \(-1\bmod\varpi^2\). In the ratio for \(Q\) one uses \(9\mid R+A\) from \(R^3+A^3=d^2a^3\), giving \(\kappa(Q)\equiv1\bmod\varpi^2\). Cubes of units at \(\varpi\) reduce to \(\pm1\bmod\varpi^2\), so the residual Eisenstein unit is a cube. This proves the global coupling.

Assume now that \(d\) is odd. At two a pole of \(C\) would give \(v_2(J)=2v_2(C)<0\), again impossible. Therefore \(R,C\) have opposite parities, and \(A\equiv R\bmod2\). The reductions in \(\mathbb F_4^\times\) of \(\kappa(P),\kappa(L)\) coincide and are \(\omega\) or \(\omega^2\), both noncubes. Hence \(\kappa(Q)\) is locally trivial. An integral affine point on \(F_{d^2}\) at two would again have opposite parities and nontrivial reduction, proving \(v_2(R)<v_2(a)\). On classes supported at split prime divisors of \(d\) occurring to exponents prime to three, of norm one and congruent to \(\pm1\bmod\varpi^2\), the valuations modulo three at one prime over each such divisor are jointly injective by the same unit argument. Therefore if there is only one split prime, the nonzero reduction map at two on this space has zero kernel.

## The extra point and rank

Set \(m=dac\). An explicit second point \(L'=(X',Y')\) on \(F_D\) is given by
\[
 mX'=A^2R-AC^2-CR^2,\qquad mY'=A^2C+AR^2-C^2R.
\]
Indeed for \(b=1,\omega,\omega^2\),
\[
 m(X'+bY')=(R+bC)(A+bR)(A-b^2 C).
\]
The product is \(m^3D\) by the two matching equations. Dividing the last two identities gives
\[
 \kappa(L')=\kappa(P)/(\kappa(Q)\kappa(L))=\kappa(Q).
\]

For completeness, the dimension argument uses standard elliptic curve facts that a nonconstant morphism sending the origin to the origin is an isogeny, and the Mordell–Weil theorem. Here are the descent details.

On \(T_D: V(V+D)=U^3\) the map \(\delta(U,V)=V+D\) modulo rational cubes has \(\delta(O)=1\) and \(\delta(0,-D)=1/D\). This is a homomorphism by multiplying over a line \(V=lU+b\). The product is \((b+D)^3\) when \(b\ne-D\). For \(b=-D\) and \(l\ne0\) the other two \(U\)'s have product \(lD\), and the exceptional value gives a cube. A vertical line uses the product \(-U^3\). The same line argument for \(\kappa\) on \(F_m\) uses \(x=l y+b\), for which the product of \(x+\omega y\) over the three intersections is \(m(l+\omega)^3/(l^3+1)\) when \(l^3\ne-1\). A line with fixed \(y\) has product \(m\). A line through \(O\) interchanges \(x,y\), which inverts the class.

The isogeny \(\phi:F_D\to T_D\), \((x,y)\mapsto(-xy,-y^3)\), has kernel the three infinity flexes, only \(O\) rational. We have \(\delta\phi=1\). Also \(\kappa\) on \(F_D(\mathbb Q)\) factors through the image of \(\phi\) modulo \(3T_D(\mathbb Q)\). To see this, suppose \(\phi(B)=3S\) for rational \(B,S\) with \(B\ne O\). Lift \(S=(U,V)\) to \(B_0=(x,-U/x)\) with \(x^3=V+D\). Here \(U\ne0\) since the other points with \(U=0\) have order three. All conjugates of \(B_0\) differ by kernel points, so \(3B_0\) is rational and equals \(B\). The line calculation for \(\kappa\) in the real field \(\mathbb Q(x)\) shows \(\kappa(B)\) becomes a cube over \(K(x)\). If \(x\) is irrational, the only classes of \(K^\times\) that become cubes there are powers of \(V+D\) modulo cubes, by the three eigenspaces for \(x\mapsto\omega x\). Norm one excludes both nonzero exponents because \((V+D)^2\) is a rational noncube. This gives the factorization.

The points \((0,0),(dac,-d^2a^3)\) have \(\delta\) classes \(D,d\). The vector space \(T_D(\mathbb Q)/3T_D(\mathbb Q)\) has dimension \(\operatorname{rank}F_D(\mathbb Q)+1\) by isogeny and the one-dimensional rational 3-torsion. Indeed \((0,0)\) has order three and the Weil pairing excludes two independent rational 3-torsion points. Its subspace in the kernel of \(\delta\) has dimension at least the span of \(\kappa(L),\kappa(L')\), giving (1).

This argument supplies a constraint on the third twist and on the two original classes. It does not supply a matched rational pair or any sufficiency assertion for the rank bound.

## A test on the source alone

Suppose \(d\) odd. There is a useful extra restriction at **every** prime \(\ell\mid H\). The proof of global equality shows either \(A,C\) are integral with \(J\) a unit or they have equal poles with \(A/C\equiv1\). In the integral case \(A^3-C^3=dH\) and \(J\) a unit imply \(A\equiv C\) and both are units. Thus \(\kappa(L)\) always reduces to 1 there. At two it must have nontrivial reduction.

Here is a small matrix testing the compatibility of these requirements. For each split prime \(p\mid d\) with \(3\nmid v_p(d)\), choose \(a_p+b_p\omega\) of norm \(p\), rotating by units so that \(3\mid b_p\). This is possible by \(p\equiv1\bmod3\), since then one of \(a_p,b_p,a_p-b_p\) is divisible by three. Put
\[
 \lambda_p=(a_p+b_p\omega)/(a_p+b_p\omega^2).
\]
These classes span all candidates for \(\kappa(L)\) by the valuation and unit argument. For every \(\ell\mid 2H\) form the row vector
\[
 c_{\ell,p}=\log_\omega\left(\lambda_p^{(\ell-\chi_3(\ell))/3}\bmod \ell\right)
 \in\mathbb F_3,\qquad \chi_3(\ell)=\begin{cases}
 1&\ell\equiv1\bmod3,\\ -1&\ell\equiv2\bmod3 .
 \end{cases}
\]
The calculation is in \(\mathbb F_\ell[\omega]/(\omega^2+\omega+1)\). Its norm-one subgroup is cyclic of order \(\ell-\chi_3(\ell)\), both in the split case and in the field case. The logarithm denotes the exponent in the three-element subgroup. Consequently
\[
                  c_2\notin\operatorname{span}\{c_\ell:\ell\mid H\}        \tag{2}
\]
is necessary for any integral match. It uses only \(d,a,c\), before factoring the denominator bound or enumerating any rational points.

For example in the [third inverse family](Dec27ReciprocalBack.lean) take \(n=3,\ k=z=40,\ y=64000\), so \(d=-63997\). The single split prime \(63997\) has \(a_p=292,\ b_p=153\). Also \(683\mid H\) since
\[
 H=-(3y-1)(3y^2-6y-1)(9y^4-72y^3+174y^2-120y+1)
\]
and 683 divides the quadratic factor. In the residue ring at 683, \(\lambda_p^{228}=\omega^2\), so the row at 683 already spans the one-dimensional space. This source cannot yield an integral match. The exclusion applies to a particular choice of source, even on a level with an elementary three-cubes solution.

For the primitive case \(g=1,\ d\mid a,\ d\) squarefree, the nonzero vector tested by (2) also specifies the absolute value of the numerator \(p\) of \(\lambda=(A-C)/H\) in the [finite test](Dec27Reciprocal.md). For \(\ell\mid d\), \(R,A,C\) have the same valuation \(k\le0\), and \(HX=au A+cv C\) forces \(k=0\) since \(\ell\mid a,\ \ell\nmid cvH\). Thus \(\ell\mid p\) if and only if \(A/C\equiv1\bmod\ell\), equivalently the \(\kappa(L)\) valuation is zero modulo three above \(\ell\). This includes all inert primes of \(d\). Since \(|p|\mid |d|\), the omitted primes are exactly the support of the chosen vector.
