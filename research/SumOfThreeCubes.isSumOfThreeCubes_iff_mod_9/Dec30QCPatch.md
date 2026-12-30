# Finite precision forces integrality at critical growth

Use \(F(U)=\sum U_i^3\), \(J(U)=(U_i^2)_i\), and the maximum norm.
A row at \(n\) assigns \(T(q)\in\mathbb Z^3\) to each positive integer
and satisfies
\[
 q\mid r\implies T(r)\equiv T(q)\pmod q,\qquad
 F(T(q))\equiv n\pmod {q^2}.
\]

**[Effective integrality](Dec30QCPatchIntegral.lean).**
Let \(n\) be a noncube, \(s\ge100000\) an integer,
\(10|n|^2\le s^4\), \(R=2^{s^2}\). Assume a row at \(n\) satisfies
\[
                    \|T(q)\|^3\le s^4q^4\qquad(q>R).
\]
Let \(D\ne0\) be an integer, \(d\) a positive integer and
\(A\in\mathbb Z^3\), with \(\max(d|D|,\|A\|)\le R\). Suppose
\[
                 m\mid d(A-DT(m))\qquad(1\le m\le s^{76000}).
\]
Then there is \(V\in\mathbb Z^3\) with **\(A=DV\) and \(F(V)=n\)**.
No prior equation on the rational center or condition on any local
limit is required. The precision condition uses finitely many moduli.
The hypotheses on the row still concern all positive integers.

**[Joint affine rank](Dec30QCPatchRank.lean).**
Suppose \(\|T(q)\|=O(q^{4/3})\) and \(n\) has no integral representation.
For every sufficiently large integer \(h\), form the family
\[
 \bigl(u,u\cdot T(q)\bigr),\qquad
 h<q\le2^{h^3},\qquad
 u\equiv tJ(T(q))\pmod q\text{ for some integer }t,\qquad
 h^{700000}\|u\|^3\le q^2 .
\]
Its rank is at most two. This applies jointly across all moduli in
the interval, including different primes and composites.

## Normalization and supply of moduli

Put \(X=s^4,\ Z=X^{200},\ Y=X^3,\ H=Z^{95}=s^{76000}\).
The [scale inequalities](Dec30QCPatchFrame.lean) include
\[
        Z^{100}\le R,\qquad R^{105}\le 2^X,\qquad
        (Y+1)R^{2000}Y^X<2^Y .
\]
For \(E=d|D|\), the part \(M\) of \(\operatorname{lcm}(1,\ldots,Y)\)
coprime to \(E\) exceeds \(R^{2000}\). Indeed the full lcm is at least
\(2^Y/(Y+1)\), and [removal](Dec30QCPatchCapacity.lean) loses at most
\(Y^X\), since at most \(X\) primes divide \(E\).
Call \(G\) supplied if coprime to \(E\) and dividing the lcm up to \(H\).
For a supplied \(G\) dividing \(q\),
\[
                          G\mid A-DT(q).
\]
Apply [the tests](Dec30QCPatchTests.lean) at each exact prime power
of \(G\) using compatibility, and cancel \(d\) there. In particular
\(M\mid F(A)-nD^3\), which forces [equality](Dec30QCPatchLevel.lean)
by height.

Cancel common prime factors from \((D,A)\), moving each to \(d\).
This [preserves](Dec30QCPatchReduced.lean) the tests and \(E\).
It suffices to rule out a prime \(p\mid D\) for the reduced pair.
Choose a cyclic order with \(|A_0|=\|A\|=L>0\), write \(C=|n|\) and take
\[
              Q=p^j,\qquad R^{100}<Q\le R^{101},\qquad B=Q^2.
\]
Set \(U=T(MB)\), so \(B\mid F(U)-n\). The second-order identity at
\(A\) gives \(M^2\mid 3(A-DU)\cdot J(A)\).
The [cube of the absolute value](Dec30QCPatchBudget.lean) on the right
is at most \(R^{12}(MB)^4<M^6\). Hence
\[
                      (A-DU)\cdot J(A)=0.
\]

## The projected lattice estimate

Put \(\delta_i(v)=A_0^2v_i-v_0 A_i^2\).
There is [an integer vector](Dec30QCPatchProject.lean) \(v\) with
\[
 v\equiv tJ(U)\pmod B,\qquad
             0<\max_i|\delta_i(v)|\le 10 C^2LQ .
\]
The factor \(L\) in this bound is important when the rational center
varies. Pigeonhole the residues
\[
 (x,\lfloor xA_1^2/L^2\rfloor+y,\lfloor xA_2^2/L^2\rfloor+z)
             - tJ(U)\pmod B
\]
for nonnegative integer inputs up to
\(L^2 B/(2C^2),\ 4C^2Q/L,\ 4C^2Q/L,\ B/(2C)\), respectively for
\(x,y,z,t\). There are [more than](Dec30QCPatchPrism.lean) \(B^3\)
inputs. The vector difference \(v\) is nonzero because if it vanished,
dotting with \(U\) would give \(B\mid n\Delta t\), forcing equal inputs.
The floor errors give the stated upper bound.

If all \(\delta_i(v)\) vanished, use a \(p\)-unit \(A_i\) and
\(U\cdot J(A)=nD^2\) to get
\[
  B\mid tn(A_i^2-D^2U_i^2),\qquad B\mid tn,\qquad B\mid nv
\]
with \(t\) now the coefficient of \(v\bmod B\).
There is [an integral vector](Dec30QCPatchNormal.lean) \(W\) with
\(W\cdot J(A)=n\), since the gcd of the squares divides \(nD^3\)
and is coprime to \(D\). Thus
\(B L^2\mid L^2 n W\cdot v=n^2v_0\), impossible for nonzero \(v\)
by the bound on the first coordinate. The
[formal argument](Dec30QCPatchPole.lean) includes primes dividing \(n\).

## Approximation while avoiding excluded primes

Use [a largest divisor](Dec30QCPatchDivisor.lean) \(G_0\mid M\)
with \(G_0 Z^{100}\le L^3Q\). A remaining prime factor is at most \(Y\),
so
\[
         G_0Z^{100}\le L^3Q\le G_0Z^{100}Y,\qquad
         EG_0\le R^{105}\le 2^X .
\]

The following [selector](Dec30QCPatchChoice.lean) works for arbitrary
\(x\in\mathbb R\), \(1\le e\le 2^X\), \(Z\ge\max(4,X^{200})\),
\(X\ge2\). It gives \(1\le r\le Z^{95}\), \(g\mid r\) positive,
\(\gcd(g,e)=1\), \(t\in\mathbb Z\), with
\[
                r^3\le Z^{99}g^2,\qquad Z^{201}|rx-t|^3\le g^2 .
\]

If some \(1\le r\le Z^{32}\) has \(\|rx\|_{\mathbb R/\mathbb Z}\le Z^{-80}\),
take \(g=1\). Otherwise put
\[
   S=\{r\in[Z^{93},Z^{95}]\cap\mathbb Z:
                  \|rx\|_{\mathbb R/\mathbb Z}\le Z^{-6}\}.
\]
For \(1\le a\le Z^{10}\), a [Dirichlet approximation](Dec30QCPatchApprox.lean)
to \(ax\) has coprime numerator \(c\) and denominator
\(Z^{22}<k\le Z^{80}\), with \(|kax-c|\le Z^{-80}\).
For \(i\le Z^{95}\) the discrepancy between \(iax\) and \(ic/k\)
is at most \(1/(2Z^6)\). Counting the residue grid on blocks of length
\(k\) gives the [lower bound](Dec30QCPatchLower.lean)
\(|S|\ge Z^{89}/4\) at \(a=1\) and
[the uniform bound](Dec30QCPatchFrequency.lean)
\(a|S\cap a\mathbb Z|\le40|S|\).

Sum valuations over prime-power divisibility layers. Up to \(X\)
use \(X/p^i\le 2\lfloor X/p^i\rfloor\), then a geometric tail up to
\(Z^{10}\), and above that use \(p^i|S\cap p^i\mathbb Z|\le Z^{95}\).
This [yields](Dec30QCPatchWeight.lean)
\[
        X\sum_{r\in S}\nu_p(r)\le100|S|(\nu_p(X!)+1).
\]
Writing \(b_e(r)\) for the factor of \(r\) supported on primes of \(e\),
one gets
\((\prod_{r\in S}b_e(r))^X\mid(X!\,e)^{100|S|}\).
Thus [some](Dec30QCPatchProduct.lean) \(r\in S\) has
\(b_e(r)\le X^{200}\le Z\). Take \(g=r/b_e(r)\ge Z^{92}\).
The desired bounds follow.

## Matching the line and eliminating the denominator

Apply the selector to \(x=G_0 v_0/(Q^2L^2)\), \(e=EG_0\).
Put \(G=G_0g,\ q=GB\) and
\[
                       u=rG_0v-tB J(A).
\]
Here \(G\) is supplied because \(g\le H\) and \(\gcd(g,EG_0)=1\).
Modulo \(G\), \(u\) lies on the line of \(J(A)\), hence on that of
\(J(T(q))\). Modulo \(B\), \(u\) lies on the line of \(J(U)\), again
that of \(J(T(q))\). The [combined line](Dec30QCPatchLift.lean)
therefore holds modulo \(q\). The two [scale estimates](Dec30QCPatchScale.lean)
are
\[
 Z|u_0|^3\le q^2Y^2,\qquad Z(rG_0Q)^3\le q^2L^3 .
\]
Since \(\delta_i(u)=rG_0\delta_i(v)\), the transverse estimate
and \(L^2|u_i|\le L^2|u_0|+|\delta_i(u)|\) give
\[
 Z\|u\|^3\le8(Y^2+(10C^2)^3)q^2,\qquad
                     18^3X^{13}\|u\|^3<q^2.
\]
This uses the cancellation of the entire variable height \(L\).

For \(m\le Y\), both \(\|T(q)\|^3,\|T(qm)\|^3\) are bounded by
\(X^{13}q^4\). Taylor expansion gives
\(q^2\mid3u\cdot(T(qm)-T(q))\), so [size forces equality](Dec30QCPatchBrief.lean)
of the two dot products. Hence every \(m\le Y\) divides
\(d u\cdot(A-DT(q))\). Its absolute value is [at most](Dec30QCPatchPin.lean)
\(R^{2000}\), using \(q\le R^{307}\). The lcm bound gives
\(u\cdot(A-DT(q))=0\). In particular \(B\mid u\cdot(A-DU)\).

Write \(u\equiv aJ(U)\pmod B\). With \(A_i\) a \(p\)-unit, the
[fifth-power identity](Dec29BlockEliminate.lean) gives
\[
  B\mid a C_i(A_i-DU_i)^5,\qquad
  C_i=F(A)(F(A)-A_{i+1}^3)(F(A)-A_{i+2}^3)\ne0 .
\]
Nonvanishing follows from \(n\) being a noncube. Hence
\(B\mid a C_i\), so \(B\mid C_i\delta_j(u)\) for every \(j\).
Cancel \(G_0\) to get \(B\mid C_i r\delta_j(v)\).
For a nonzero component this is impossible because
\[
            |C_i r\delta_j(v)|\le R^{17} Q<Q^2=B .
\]
This [rules out every denominator prime](Dec30QCPatchLocal.lean).

## Linear observations

For the joint rank statement use \(s=h^2\). Each coefficient in the
stated strip [satisfies](Dec30QCPatchWave.lean) the dot-product constancy
bound with \(X'=h^{51000}\) in place of \(X\) and the row threshold \(h\)
in place of \(R\), for all sufficiently large \(h\).
The [observation](Dec30QCPatchObservation.lean) \(a=u\cdot T(q)\) then
satisfies \(a\equiv u\cdot T(m)\pmod m\) up to \(s^{76000}\).
Both coefficient and value are at most \(K=2^{8h^3}\) in norm.

For three observations \((u,a),(v,b),(w,c)\), put
\(D=\det(u,v,w)\) and \(A=a(v\times w)+b(w\times u)+c(u\times v)\).
[Cramer's rule](Dec30QCPatchSignal.lean) gives the tests with \(d=1\)
and height at most \(6K^3\le R\). If \(D\ne0\) effective integrality
gives a common integral cubic solution. If \(D=0\), the lcm forces
\(A=0\). This [proves](Dec30QCPatchRigid.lean) the rank assertion.

## Lean scope

The 41 modules with prefix `Dec30QCPatch` culminate in the
[effective theorem](Dec30QCPatchIntegral.lean), the
[rank theorem](Dec30QCPatchRank.lean) and an
[exact equivalent criterion](Dec30QCPatchCriterion.lean). All are in
`ThreeCubesResearch.QC.Patch`. Lean 4.33.1 reported only
`propext`, `Classical.choice` and `Quot.sound` on these theorems.
The converse in the criterion takes a constant row from an integral
point. Constructing qualifying rows and centers for all admissible
integers remains open.
