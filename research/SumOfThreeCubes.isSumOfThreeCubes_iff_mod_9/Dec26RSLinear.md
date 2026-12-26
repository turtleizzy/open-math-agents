# Binary linear lifts with one fixed split algebra

Use the fields, the twist parameters \(q,e,\delta=q\bar q\), the lattice denominator \(J=9n^2\delta^2e^2\) and the equations (1) of [Quadratics](Dec26RSQuadratics.md). Put \(k=3|n|\) and \(B_n=2239488n^2\). The integer \(n\) is a noncube with \(n\not\equiv\pm4\bmod9\).

**Theorem.** There are fixed \(0\ne q\in\mathbb Z[\omega]\), \(e\in\mathbb Z_{>0}\), with \(\delta,e\le B_n\) and
\[
            q\in\mathbb Q^\times N_{L/E}(L^\times).                       \tag{1}
\]
For every positive integer \(M\) there exist five homogeneous **linear** forms \(A,B,D,U,V\) in \(x,y\) solving the three quadratics identically. Their coefficients lie in
\[
   A,D\in\mathbb Z[\theta],\quad B\in\mathbb Z[\theta,\omega],
   \quad U\in J^{-1}\mathbb Z[\theta],\quad V\in J^{-1}\mathbb Z[\theta,\omega].
\]
The output forms \(a,b,c,d\) defined by
\[
       \frac{A B\bar B}{\delta}=\theta d-a,\qquad
       \frac{NB}{q}=b+\omega c                                           \tag{2}
\]
are binary cubics with integral coefficients. The cubic \(d\) is irreducible over \(\mathbb Q\) with coprime endpoint values and \(d(1,0)\equiv1\bmod M\). Each of \(a,b,c\) is relatively prime to \(d\) over \(\mathbb Q\). In particular the linear forms can be evaluated at infinitely many integral pairs with \(d\equiv1\bmod M\) positive squarefree, all primes of \(d\) arbitrarily large, and
\[
     \gcd(d,a)=\gcd(d,b)=\gcd(d,c)=1,\qquad a^3+b^3+c^3=n d^3 .
\]
Both the twist parameters and the coefficient lattices are fixed as \(M\) varies.

In particular \(q/\bar q\) is a norm, so the first matrix convention of [Twists](Dec26RSTwists.md) always gives a split algebra over \(E\) here. A solution to \(d(x,y)=1\) on any one of these lines would suffice for the integral problem. The theorem does not prove one exists. Both the line and the Thue form are allowed to depend on \(M\). The proof below is on paper, using the specified properties of the existing Lean constructions. The [Lean checks](Dec26RSLinear.lean) cover (4) and the two elementary valuation comparisons with denominators cleared.

## The starting cubic pencil and its class

Use the pencil in [the squarefree progression construction](SquarefreeDenominatorProgressions.lean), with \(M\) enlarged to a multiple of \(k\) and of all primes \(\le29\). Denote its coordinate cubics temporarily by \(a,b,c,d\). The [pencil construction](UniformPrimeProgressions.lean) gives the desired endpoint conditions and irreducibility of \(d\), as well as coprimality over \(\mathbb Q\) with at least one numerator. Indeed a numerator divisible by \(d\) would be proportional to \(d\), contradicting the nonzero endpoint determinant used there. We will use one more property of this particular construction. After a permutation,
\[
   b(x,y)+\omega c(x,y)\in\mathbb Q^\times N(L^\times)
          \qquad ((x,y)\in\mathbb Q^2\setminus\{0\}).                     \tag{3}
\]
Here and below \(N=N_{L/E}\).

First consider any rational polynomial path \(P=(a,b,c,d)\) on \(a^3+b^3+c^3=nd^3\), with a single indeterminate \(T\). At nonzero specializations the class of \(C(P)=b+\omega c\) modulo \(\mathbb Q^\times N(L^\times)\) is constant. The form cannot vanish there, since \(b=c=0\) would imply \(a=d=0\). Divide out the common polynomial gcd over \(\mathbb Q\), a harmless rational scaling at the points under consideration. Over \(E[T]\) the polynomial \(C\) is a constant times a norm. To see this let \(f\) be a monic irreducible divisor of \(C\) and reduce modulo \(f\). If \(n\) is a cube in \(E[T]/(f)\), that residue field contains \(L\) over \(E\). Then \(f\) is the product of the three conjugates of a monic irreducible over \(L\). Otherwise
\[
  \operatorname{ord}_f(n d^3-a^3)
       =3\min(\operatorname{ord}_f d,\operatorname{ord}_f a).
\]
As \(nd^3-a^3=(b+c)C\bar C\), the polynomial \(f\) must then divide \(d,a\). It cannot divide either of the other two factors, for then it would also divide \(b,c\). Thus \(\operatorname{ord}_f C\) is a multiple of three. This proves the assertion by factorization for the paths with \(d\not\equiv0\) used here.

The [initial Richmond path](UniformRichmondCurve.lean) meets \([1:-1:0:0]\) at the zero value of its last parameter, with the first parameter nonzero. The [seed-center construction](UniformSeedCenter.lean) uses a fixed permutation of its coordinates and a nonzero scaling as the first endpoint of a second polynomial path \(F\). The [splice](UniformSpliceCenter.lean) takes a nonzero value of \(F\) and divides by a nonzero scalar to obtain its center \(P\). Thus after ordering the three coordinates so that \(c\) is the zero at the permuted flex, \(C(P)\) lies in the class of a rational number.

For a tangent direction \(W\) at \(P\), let \(F_n\) be the diagonal cubic \(a^3+b^3+c^3-nd^3\), let \(B(W,P)=W_a^2P_a+W_b^2P_b+W_c^2P_c-n W_d^2P_d\), and set
\[
          Q=F_n(W)P-3 B(W,P) W.
\]
There is a direct norm identity
\[
 N\big(C(W)(P_a-\theta P_d)-C(P)(W_a-\theta W_d)\big)
                       =-C(P)^2 C(Q).                                    \tag{4}
\]
Indeed evaluate \(F_n\) at \(Z=C(W)P-C(P)W\). The terms \(Z_b^3+Z_c^3\) cancel, while \(F_n(P)=B(P,W)=0\) gives the right side on expansion. Thus \(C(Q)/C(P)\) is a norm whenever both points are nonzero. The [first endpoint of the final pencil](UniformPrimeProgressions.lean) is exactly such a \(Q\) divided by a nonzero rational scalar. The constancy argument along the pencil, dehomogenizing at that endpoint and using the other chart if needed, proves (3).

## Linear factors over the splitting field

First \(d\) is relatively prime to each numerator. If \(a=r d\), then \(b^3+c^3=(n-r^3)d^3\). The irreducible cubic \(d\) stays irreducible over \(E\), since any root has degree three. Therefore \(b+\omega c\) and \(b+\omega^2 c\) are proportional to \(d\), contradicting coprimality with at least one numerator. This applies to every ordering.

No two numerator forms have a common projective root. For example a common root of \(b,c\) would have \(d\ne0\) and \(a/d\) a cube root of \(n\), hence would have degree at least three. Then \(b,c\) would be proportional since they are nonzero cubics. Writing \(b=r c\), the relation becomes
\[
           a^3-nd^3=-(1+r^3)c^3 .
\]
The constant on the right is nonzero by coprimality. The three pairwise coprime forms \(a-\omega^i\theta d\) would each be a scalar times the cube of a linear form. Three cubes of pairwise nonproportional binary linear forms are linearly independent in characteristic zero, as is seen by using the first two linear forms as coordinates. But all three cubics lie in the span of \(a,d\).

Let \(P_a=\theta d-a\), \(C_a=b+\omega c\), now viewed as binary cubics. Both factorizations
\[
             P_a\,\sigma P_a\,\sigma^2P_a=(b+c) C_a\bar C_a
\]
have pairwise coprime factors over \(L\). In the \(3\)-by-\(3\) array of gcds, each column of the right side is fixed under \(\sigma\), which permutes the three rows on the left. Hence all nine gcds are linear, including multiplicities. In particular there is a linear form \(B_*\in L[x,y]\) with
\[
   B_*=\gcd(P_a,C_a),\qquad NB_*=\kappa C_a,\qquad
   A_*=\frac{P_a}{B_*\bar B_*}\in K[x,y]
\]
for some \(\kappa\in E^\times\), and \(A_*\) is linear. Fix any normalization of the gcd. Do the same with \(P_c=\theta d-c,\ C_c=a+\omega b\) and write \(D_*,B'_*,\kappa'\) for the corresponding forms and constant.

The last two linear forms are
\[
    U_*=\frac{a+b+c-\theta d}{A_*D_*},\qquad
    V_*=\frac{a+b+\omega c-\theta d}{B_*\sigma^2 D_*}.                    \tag{5}
\]
For either quotient \(T/P\), each denominator factor divides \(T\). For instance \(\sigma^2D_*\) divides \(a+b\) and \(\omega^2\theta d-c\). Moreover \(NP\mid NT\) by the plane norm identities of Quadratics with \(\theta\) replaced by \(\theta d\). At any irreducible factor of \(P\), the polynomial \(d\) is nonvanishing since \(P\) is built from factors of \(P_a,P_c\) and their conjugates. The other two conjugates of \(T\) are therefore nonvanishing at that factor. Thus the multiplicity in \(P\) is at most that in \(NP\), hence at most that in \(NT\), which is its multiplicity in \(T\). This also handles a possible shared factor. The quotients are linear over \(K,L\), respectively.

## Choosing one specialization

For a prime of \(L\) use additive valuation \(w\) normalized by \(w(p)=1\). Take a finite set \(S\) of rational primes containing all those \(\le \max(29,B_n)\), all primes dividing \(3n\), all primes where \(\kappa,\kappa'\) are nonunits or any of the six starred linear forms has a nonintegral coefficient, and all primes where \(d\) and some numerator have a common projective zero after reduction. Finiteness follows from their nonzero resultants.

Choose an integer \(v\) so that \(d(1,v)\) is a unit at every \(p\in S\). We impose the following additional requirements. For a starred linear form \(G=G_0 x+G_1 y\), at each \(w\mid p\) we want
\[
       w(G(1,v))=\min\big(w(G_0),\,w(G_1)+j_p\big),                      \tag{6}
\]
where \(j_p=0\) for \(p>29\) not dividing \(k\) and \(j_p>0\) otherwise. Use \(w(0)=+\infty\). There are at most 27 conditions at a rational prime. Indeed take all conjugates of \(A_*,D_*,U_*\) with three choices each, and \(B_*,B'_*,V_*\) with six each, at a single prime over \(p\).

* For \(p>29\) with \(p\nmid k\), after division by a coefficient of minimal valuation, each form excludes at most one residue of \(v\) modulo \(p\). The denominator \(d(1,v)\) excludes at most three more residues since it has coprime endpoints. This leaves a choice for \(p\ge31\).
* For \(p\le29\) with \(p\nmid k\), choose \(j_p\) among \(1,\ldots,28\) avoiding the at most 27 finite differences \(w(G_0)-w(G_1)\). Prescribe \(v_p(v)=j_p\). Then (6) holds, and \(d(1,v)\equiv1\bmod p\) by the enlarged modulus.
* For \(p\mid k\) choose \(j_p>0\) so large that \(w(G_1)+j_p\ge w(G_0)+v_p(k)\) at every \(w\mid p\) for each form with \(G_0\ne0\). Prescribe \(v_p(v)=j_p\). Again (6) holds and \(d(1,v)\) is a unit.

CRT gives the required \(v\). Write \(t=\prod_{p\in S}p^{j_p}\). By (6) any constant multiple of a starred form which is integral at \((1,v)\) at a place over \(S\) has integral coefficients there after the substitution \(y\mapsto t y\).

## Calibrating both grids

At \((1,v)\) every numerator is coprime to the denominator, by the choice on \(S\) and the resultants away from \(S\). Apply the [scaled short lift](Dec26GridScale.lean) twice, with distinguished coordinates \(a,c\). Denote the resulting twists by \(q,q'\) with \(\delta=q\bar q,\ e=q'\bar q'\). Both are bounded in norm by \(B_n\). By (3) and \(N B_{\rm sample}=q C_a(1,v)\), condition (1) holds.

Define \(\beta=B_{\rm sample}/B_*(1,v)\), and analogously \(\beta'\) for the second grid. Put
\[
 B=\beta B_*,\quad A=\frac{\delta}{\beta\bar\beta}A_*,
 \qquad B'=\beta' B'_*,\quad D=\frac{e}{\beta'\bar\beta'}D_* .
\]
These are the sample lifts at \((1,v)\). Since \(N\beta=q/\kappa\) and \(N\beta'=q'/\kappa'\), we have the identities of binary forms (2) and their analogues for \(c\). Define \(U,V\) by (5) with the stars removed. They are also constant multiples of their starred counterparts. The proof of Quadratics gives the three equations identically, by replacing \(\theta\) by \(\theta d\) in the plane forms there.

At places over \(S\), the sample \(A,B,D,B'\) is integral and the proof of the denominator bound in Quadratics shows that \(JU,JV\) are integral at the sample. Indeed \(d(1,v)\) is a unit there, so the conjugate differences in that argument have unchanged valuations. By (6), after \(y\mapsto t y\) this proves coefficientwise integrality of \(A,B,D,B',JU,JV\) at all those places.

Here is the check away from \(S\). The constant \(\beta\) has valuation zero at every such place. To see this, the two elements \(B_{\rm sample}\), \(B_*(1,v)\) are integral there and divide \(P_a(1,v)\) locally, since \(\delta\) is a unit. Their norms agree up to a unit. Among \(P_a(1,v)\) and its two conjugates, at most one can have positive valuation. Otherwise \(d(1,v)\) and \(a(1,v)\) would both vanish modulo \(p\), since \(p\nmid3n\). Thus the valuations of both elements agree term by term on the three conjugates by the equality of their sums. The same argument works for \(\beta'\). All the new scalar factors are therefore units at these places. Coefficientwise integrality away from \(S\) follows by the choice of \(S\).

We have proved coefficientwise integrality in the rings of integers for \(A,B,D,B',JU,JV\). The power-basis trace argument in Quadratics shows that multiplication by \(k\) sends these rings into the required orders, so it remains to check the orders locally at \(p\mid k\). Before making the substitution let \(H=H_0x+H_1y\) be any of those six scaled forms. The sample \(H(1,v)\) belongs to the order locally, by the scaled short lift and the full denominator argument in Quadratics. If \(H_0\ne0\), our stronger choice of \(j_p\) gives
\[
         w(t H_1)=w(v H_1)\ \ge\ w(H_0)+v_p(k)\ \ge\ v_p(k)
                       \qquad(w\mid p).
\]
So both \(tH_1\) and \(vH_1\) lie in \(k\) times the local ring of integers, hence in the order. Subtracting \(vH_1\) from the sample proves the desired assertion for \(H_0\). If \(H_0=0\), use \(tH_1=(t/v)H(1,v)\) and the fact that \(t/v\) is a \(p\)-adic unit. This proves membership in the exact lattices.

The substitution \(y\mapsto t y\) leaves the leading value unchanged and multiplies the other endpoint by \(t^3\). The leading value is prime to all factors of \(t\), so the two remain coprime. The substitution preserves irreducibility and coprimality over the field.

Only finitely many \(q,e\) are possible. If each failed for a modulus, use the product of the failing moduli as input and obtain a contradiction. With one fixed choice, the [positive squarefree sieve](SquarefreeCubicPositive.lean) applies to \(d\) at its leading endpoint. Taking the excluded primes to include all prime divisors of the resultants for the new forms gives the simultaneous three coprimalities at the asserted evaluations.
