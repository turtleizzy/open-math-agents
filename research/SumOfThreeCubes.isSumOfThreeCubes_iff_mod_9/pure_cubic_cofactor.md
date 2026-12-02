# A cube condition on the cubic and sextic factors at 114

Put \(n=114\), \(\theta^3=n\), \(L=\mathbf Q(\theta)\) with \(\theta\) real, and \(K=\mathbf Q(\zeta_3)\). Suppose a cubic polynomial \(H\) admits rational functions \(x,y\) with \(x^3+y^3+H^3=n\). Suppose \(H^3-n=M Q\), where \(M\) is the monic cubic of a chosen \(\beta\in L\) with \(H(\beta)=\theta\), and \(Q\) is irreducible over \(K\). Then, up to rational affine reparametrization, the chosen root is

\[
\beta=\theta+s\theta^2,\qquad s\in3\mathbf Z_3\cap\mathbf Z_{19}.
\]

In those coordinates \(H=R_s+aM_s\) with \(a\in\mathbf Z_2\cap\mathbf Z_3\cap\mathbf Z_{19}\) when \(s\in\mathbf Z_2\). When \(s\) has a pole at 2, the leading coefficient is 2-integral in the alternate normalization \(\beta=s^{-1}\theta+\theta^2\). The restrictions require only the rational-function identity. Factorization over \(K\) matters. Three cubic factors, for example, give three descent exponents.

## The cofactor at a pure cubic root

The closed-point descent for the cubic Fermat curve gives \(Q(\beta)\in L^{\times3}\). Indeed, modulo cubes the descent class has shape \(cM^iQ^j\) with \(c\in\langle\zeta_3\rangle\) because the leading coefficient of \(Q\) is a cube. Translation by boundary torsion makes \(i=0\). For these classes, reduction at \(\beta\) gives 1. When \(j=0\) this also annihilates \(c\), since \(K(\theta)\) contains no ninth root of unity. A nontorsion section therefore requires a class with \(j\ne0\). Reduction now makes \(cQ(\beta)^j\) a cube in \(K(\theta)\). Complex conjugation fixes \(Q(\beta)\) and inverts \(c\), hence \(c\) is a cube. Taking norms in the quadratic extension, and then using coprimality of 2 and 3, descends the cube condition to \(L\). [Isogeny descent and the chosen chart](cubic_coordinate_descent.md)

In the primary chart set \(V=1-ns^3\), \(M_s=t^3-3snt-n(1+ns^3)\), and \(R_s=(t-st^2+2s^2n)/V\). Differentiating \(H^3-n=M_sQ\) at its simple root gives

\[
Q(\beta)=3a\theta^2+\frac{1+2ns^3-3s\theta}{(1-ns^3)^2}.
\]

The other chart sets \(\beta=q\theta+\theta^2\), \(M_q=t^3-3qnt-n(q^3+n)\), and \(R_q=(t^2-q^2t-2nq)/(n-q^3)\). With \(a\) now denoting this chart's leading coefficient, one obtains

\[
Q(\beta)=3a\theta^2+\frac{2n+q^3-3q^2\theta}{(n-q^3)^2}.
\]

For \(s\ne0\), the rational scaling between the two charts multiplies the evaluated cofactor by a rational cube, since each chosen cubic factor is monic. The derivative identities after clearing denominators, the cube expansion, and the two mod-9 deductions have been checked by the Lean kernel. The local-field arguments and isogeny descent are written proofs. [Lean certificate](PureCubicCofactor.lean)

## Restrictions at 3

The Eisenstein uniformizer \(\theta\) gives \(\mathcal O_{L_3}=\mathbf Z_3[\theta]\) and \(v_L(\theta)=1\) for the valuation with \(v_L(3)=3\). Write \(Q(\beta)=g^3\). In an integral cube \(g=u+v\theta+w\theta^2\), the constant coefficient is \(u^3+nv^3+n^2w^3+6nuvw\) and the coefficient of \(\theta\) is \(3(u^2v+nv^2w+nuw^2)\). The coefficient of \(\theta^2\) is also divisible by 3.

If \(s\) is 3-integral, \(V\) is a unit and the constant coefficient of \(Q(\beta)\) is a unit. If \(v_3(a)\le-2\), the term \(3a\theta^2\) has uniquely smallest valuation \(5+3v_3(a)\), which is 2 modulo 3. If \(v_3(a)=-1\), the cube is integral yet the coefficient of \(\theta^2\) is a unit. Hence \(a\in\mathbf Z_3\). Reducing the constant coefficient modulo 3 gives \(u\equiv1\), and reducing the \(\theta\) coefficient divided by 3 gives \(v\equiv-s\). Since \(n\equiv6\pmod 9\) and \(n^2\equiv0\pmod9\), the constant term satisfies

\[
u^3+6v^3\equiv1+4ns^3\equiv1+6s^3\pmod 9.
\]

Inserting the residues of \(u,v\) forces \(3\mid s\).

If the direction has a pole at 3, use \(q\in3\mathbf Z_3\) in the alternate chart. This includes \(q=0\). Apply the cube condition to \(nQ(\beta)\), still a cube. Its rational part is \((2+q^3/n)/(1-q^3/n)^2\equiv2\pmod9\), and its \(\theta\) coefficient divided by 3 is a multiple of 3. The term \(3an\theta^2\) has valuation \(8+3v_3(a)\). For \(v_3(a)\le-3\) this is uniquely smallest and is 2 modulo 3. Otherwise the cube is an integral unit. Its cube root satisfies \(u\equiv-1\), \(v\equiv0\pmod3\), which gives constant coefficient \(-1\) modulo 9 in contradiction with 2.

## Other primes

At 19 the pure cubic extension is again Eisenstein, with \(v_L(\theta)=1\) and \(v_L(19)=3\). In the alternate chart with \(q\in19\mathbf Z_{19}\), the constant coefficient of \(nQ(\beta)\) reduces to 2, and its \(\theta\) coefficient is integral. The term \(3an\theta^2\) has valuation \(5+3v_{19}(a)\). A negative value is 2 modulo 3, and otherwise the residue of the unit cube would be 2. The element 2 is a noncube in \(\mathbf F_{19}\), as \(2^6=7\pmod{19}\). This excludes the entire alternate residue direction. In the primary chart \(s\in\mathbf Z_{19}\), a negative valuation of \(a\) would give uniquely smallest valuation \(2+3v_{19}(a)\). Hence \(a\in\mathbf Z_{19}\).

At 2 the primary fraction is integral for \(s\in\mathbf Z_2\). In the alternate chart with \(q\in2\mathbf Z_2\), both \(2n+q^3\) and \(3q^2\) have valuation at least two while \((n-q^3)^2\) has valuation two. In both charts a pole of \(a\) would give the cube valuation \(2+3v_2(a)\), an impossibility.

If \(p>3\), \(p\equiv1\pmod 3\), and \(n\) is a unit noncube modulo \(p\), the normalized leading coefficient is also \(p\)-integral. In either integral projective chart the displayed denominator is a unit. A pole of \(a\) makes \(3a\theta^2\) the unique leading term. Even if \(v_p(a)\) is divisible by three, its leading residue is a rational residue times \(\bar\theta^2\) in \(\mathbf F_{p^3}\). All rational residues there are cubes, and \(\bar\theta^2\) is a noncube. Indeed \(\bar\theta^{(p^3-1)/3}=n^{(p^3-1)/9}\) is a primitive cube root since \((p^2+p+1)/3\equiv1\pmod3\).

## Consequence for parametrizing these conditions

There cannot be a rational-function cube identity \(G(T)^3=Q(\beta(T))\) over \(L(T)\) in which \(s(T)\in\mathbf Q(T)\) has a rational pole, including a pole at infinity. Specialization outside finitely many exceptions would make \(s(T)\) lie in \(3\mathbf Z_3\) for all rational \(T\). Approaching its rational pole through rational 3-adic parameters gives a contradiction. In particular a rational parametrization taking \(s\) itself as the free parameter cannot solve the cube condition. Curves without a rational pole in \(s\), isolated rational points, and the other factorization types remain possible.

## The reciprocal condition on the sextic field

For each root \(\gamma\) of \(Q\), the same argument gives \(M(\gamma)\in K(\gamma)^{\times3}\). The boundary torsion value used to interchange the two factors has precise class \(F=n-H^3\). At the flex \(X=-\zeta,Y=1\), the leading coefficient of \(h/Z^3\) is
\[
\frac{-\zeta^2 F}{(1-\zeta)(\zeta^2-\zeta)^2}
  =\frac{-F}{(1-\zeta)^3}.
\]
Once reduction at \(\beta\) has killed the constant class, the descent image contains \(Q^j\) for \(j\not\equiv0\pmod3\). Removing \(F^j\) leaves the class \(M^{-j}\), since the sign of \(F\) is a cube. Its reduction at \(\gamma\) is 1. This supplies separate local tests at each residual factor of the sextic. [The calculation at 5](cubic_five/README.md)
