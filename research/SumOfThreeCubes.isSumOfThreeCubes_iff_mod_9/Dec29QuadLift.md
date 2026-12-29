# Compatible triples at every positive modulus

Write \(F(X)=\sum X_i^3,\ [V,X]=\sum V_i X_i^2\), and take maximum norms.

**Theorem.** Let \(n\ne0\) be any signed integer outside \(4,5\bmod9\).
Fix any positive \(m\). There are \(A\in\mathbb Z^3,\ D\in\mathbb Z\)
with \(F(A)=nD^3,\ |D|>1,\ \gcd(D,6mnA_1A_2A_3)=1\),
a constant \(C>0\), and one family \(T(q)\in\mathbb Z^3\) for
**all** positive integers \(q\) such that
\[
 \begin{gathered}
 q\mid r\quad\Longrightarrow\quad T(r)\equiv T(q)\pmod q,\\
 F(T(q))\equiv n\pmod{q^2},\qquad [T(q),A]=nD^2,\qquad
 \|T(q)\|\le C q\lfloor\sqrt{B(q)}\rfloor,
 \end{gathered}
\]
where \(B(q)\) is the largest divisor of \(q\) supported on the primes
of \(D\). The constants and the family can depend on \(n,m\).

[Lean theorem](Dec29QuadLiftUniversal.lean) ·
[Family and its construction](Dec29QuadLiftFamily.lean) ·
[Divisor split](Dec29QuadLiftCut.lean)

In particular \(\|T(ar)\|\le Car\sqrt r\) whenever \((a,D)=1\).
For the [block moduli](Dec29Block.md), take \(a=2^j,\ r=R_j\le a\).
Then \(r^2\le q_j\), giving
\[
                      \|T(q_j)\|\le C q_j^{5/4}.
\]
[This corollary](Dec29QuadLiftMain.lean) also covers zero by taking
the constant zero path. The estimate is weaker than the hypothesis
of the block recovery theorem. A congruence for each modulus, even
with this compatibility, does not yet furnish an integral solution.

## A variable chord

The [finite avoidance theorem](UniformPrimeDenominatorTheorem.lean)
at modulus \(6m|n|\) supplies the center. The construction here is
unconditional. Put \(A=(X,Y,Z),\ L=X^2\),
\[
 u=(Y^2,-X^2,0),\quad e=L A-(nD^3,0,0),\qquad
 V(t)=tu+(nD^2,0,0).
\]
Both directions satisfy \([u,A]=[e,A]=0\). They are independent.
Define
\[
 \begin{aligned}
 f(t)&=F(V(t))-nL^3,& w(t)&=-3([A,V(t)]-nDL^2),\\
 R(t)&=f(t)A+w(t)V(t),& E(t)&=f(t)D+w(t)L .
 \end{aligned}
\]
Since \([V(t),A]=nLD^2\), the tangent intersection identity gives
\(F(R(t))=nE(t)^3,\ [R(t),A]=nE(t)D^2\).
When \(t\equiv1\bmod D\), \(E(t)\) is coprime to \(D\), since
\[
 M=[A,u]=XY(X^3+Y^3)\equiv-XYZ^3\bmod D,\qquad E(t)\equiv-3ML\bmod D.
\]
[Plane](Dec29QuadLiftShape.lean) · [Chord](Dec29QuadLiftChord.lean)

Set \(\delta=1-D^2<0\). We can impose \(t^2\equiv\delta\bmod B(q)\)
while retaining \(t\equiv1\bmod D\). Starting with \(1\), take
\(t\mapsto t-h(t^2-\delta)\) for \(2h\equiv1\bmod D\).
The exponent of divisibility by \(D\) increases by at least one at
each step, and earlier residues persist. Use nondecreasing indices
large enough that \(B(q)\) divides the power attained at \(q\).
Thus \(t(r)\equiv t(q)\bmod B(q)\) if \(q\mid r\).
[Lifting](Dec29QuadLiftRoot.lean)

## Two short directions at once

Reduce \([e,R(t)]\) and \([u,R(t)]\) modulo \(t^2-\delta\),
obtaining \(a+bt\) and \(c+dt\) respectively. The coefficients are
fixed integers. Evaluating at \(t=\pm1\) and reducing modulo \(D\)
gives
\[
 a+b\equiv a-b\equiv9X^2M^3,\qquad (c+d)-(c-d)\equiv12nX^6M^2 .
\]
In fact \(R(\pm1)\equiv(\pm F(u)-nL^3)A\mp3M u\bmod D\).
The displayed right sides are units, hence \(ad-bc\ne0\).
[Polynomial reduction](Dec29QuadLiftReduce.lean) ·
[Evaluations](Dec29QuadLiftGradient.lean) · [Determinant](Dec29QuadLiftDet.lean)

Consequently \(P=ce-au,\ W=de-bu\) are independent and
\([P+tW,R(t)]\equiv0\bmod B\), where \(B=B(q)\) and \(t=t(q)\).
The grid \(\{0,\ldots,\lfloor\sqrt B\rfloor\}^2\) contains more than
\(B\) points. Subtract two with equal second coordinate minus \(t\)
times first coordinate modulo \(B\). This gives a nonzero pair
\((k,l)\) with \(|k|,|l|\le\sqrt B,\ l\equiv tk\bmod B\).
The pair \((l,\delta k)\) also satisfies this congruence. Their
determinant \(\delta k^2-l^2\) is negative, so
\[
               H=kP+lW,\qquad J=lP+\delta kW
\]
are independent. Both have size \(O(\sqrt B)\), are tangent at \(A\),
and are tangent at \(R(t)\) modulo \(B\).
[Grid](Dec29QuadLiftShort.lean) · [Two directions](Dec29QuadLiftBasis.lean)

## Preserving double precision while reducing the size

Write \(q=GB\) with \((G,D)=1\), and abbreviate \(E=E(t), R=R(t)\).
Use [interpolation](Dec29Splice.md) to choose
\(\alpha D+\beta E=1,\ B^2\mid\alpha,\ G\mid\beta\). Then
\(T_0=\alpha A+\beta R\) satisfies
\[
 [T_0,A]=nD^2,\quad q^2\mid F(T_0)-n,\quad
 DT_0\equiv A\bmod G,\quad ET_0\equiv R\bmod B .
\]
Thus \(q\mid[H,T_0],[J,T_0]\) by cancellation at the two coprime
parts. Replacing \(T_0\) by \(T=T_0+q(sH+t'J)\) for any integers
\(s,t'\) preserves all four conditions by cubic expansion.
[Endpoint classes](Dec29QuadLiftEndpoints.lean) ·
[Taylor expansion](Dec29QuadLiftShift.lean)

The vector \(DT_0-A\) lies in the plane spanned by \(H,J\).
By taking a nonzero minor we get
\(d_0(DT_0-A)=k_0 H+l_0 J,\ d_0\ne0\). Choose \(s,t'\)
by Euclidean division so that both coefficients on the right for
\(T\) have absolute value at most \(|d_0Dq|\).
Then \(\|T\|\le\|A\|+q(\|H\|+\|J\|)\). The two endpoint classes
determine the residue modulo \(q\), so these choices are compatible
under divisibility regardless of the rounding.
[Reduction](Dec29QuadLiftRound.lean) ·
[Compatibility](Dec29QuadLiftClasses.lean) · [Bounds](Dec29QuadLiftFourth.lean)
