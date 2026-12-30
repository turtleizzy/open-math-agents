# Simultaneous lower bounds for mixed moduli

Write \(F(X)=\sum X_i^3\), \(J(X)=(X_i^2)_i\), and use the maximum norm.
Let \(T\) assign integral triples to positive integers. Assume
\[
 d\mid q\ \Longrightarrow\ T(q)\equiv T(d)\pmod d,\qquad
 F(T(q))\equiv n\pmod {q^2},\qquad
 \|T(q)\|^3\le Cq^4
\]
with any fixed \(C\). An eventual height bound suffices, by increasing
\(C\). A prime \(p\) is called active if the local point is irrational.
In integer terms there are no integral \(A,D\) with \(D\ne0\) and
\(A\equiv DT(p^j)\pmod{p^j}\) for every \(j\). A positive modulus is
supported on \(S\) if all its prime factors are in \(S\). Let
\[
 \Lambda(q)=\{v\in\mathbb Z^3 : v\equiv cJ(T(q))\pmod q
                         \text{ for some }c\in\mathbb Z\}.
\]

**[Simultaneous recurrence](Dec30QCLeapRecurrence.lean).** Assume \(n\)
has no integral representation as a sum of three cubes. For every fixed
finite set \(S\) of active primes and every integer \(k\ge100\), there are
arbitrarily large integers \(b\) for which
\[
 \begin{gathered}
 q\text{ supported on }S,\qquad
 2^{(2k+110)b}\le q\le 2^{(2k+120)b},\qquad 0\ne v\in\Lambda(q)\\
 \Longrightarrow\qquad \|v\|>2^{kb},\qquad q^k<\|v\|^{2k+120}.
 \end{gathered}
\]
The exponent \(k/(2k+120)\) tends to \(1/2\). This is a simultaneous
interval statement, including mixed powers and primes dividing \(3n\).
The [local criterion](Dec30QCLocal.md) ensures that under the hypothesis
all but at most two odd primes are active. The earlier
[one-prime recurrence](Dec30QCReturn.md) reaches a stronger exponent at
isolated indices.

**Consequences with rational limits.** On a noncube level, if any prime
has a rational local point then
[the pointwise bound](Dec30QCBandOne.lean) \(q\ll\|v\|^3\) holds over
every fixed finite active support. If two distinct primes have rational
local points, [the bound improves](Dec30QCBandTwo.lean) to
\(q^4\ll\|v\|^9\). Under nonrepresentation and one rational limit,
[simultaneous logarithmic recurrence](Dec30QCBandRecurrence.lean) gives
arbitrarily large \(a\) for which every such observation with
\(2^a\le q\le 2^{a^2}\) satisfies
\[
                         q^2<a^{1400000}\|v\|^3 .
\]
The constants for the pointwise bounds depend on the row, the chosen
anchors and \(S\).

## Transferring a linear observation

Fix a nonzero observation \(v\in\Lambda(q)\), let \(H=\|v\|\), and
put \(t_v=v\cdot T(q)\). If \(R>0\), then
\(Rv\in\Lambda(qR)\) by compatibility. For \(1\le p\le M\), Taylor
expansion of the two level congruences gives
\[
 (qR)^2\mid 3R\,v\cdot(T(qRp)-T(qR)).
\]
Consequently the dot products agree when
\(18^3CM^4H^3R<q^2\). This
[one-step estimate](Dec30QCBandStep.lean) works with repeated primes
across the factors. A chain of steps gives
\[
             v\cdot T(qR)=t_v\quad
             \text{if }R\text{ is supported on }S,\quad
             R\le c_S q^2/H^3
\]
with a sufficiently small constant. For bounded prime factors in \(q\),
[remove them](Dec30QCBandPeel.lean) successively as long as the same
estimate applies at the smaller modulus. At the stopping divisor \(d\)
one has \(d^2\ll H^3\), hence \(\|T(d)\|\ll H^2\). Thus
[the charge](Dec30QCBandUpper.lean) satisfies
\[
               |t_v|\ll H^3,\qquad |v\cdot A-Dt_v|\ll_{A,D}H^3 .
\]

With a rational limit \(A/D\) at \(p\), transfer along powers of \(p\)
until the first inequality fails. This gives
\(p^j\gg q^2/H^3\) dividing \(v\cdot A-Dt_v\). The same center works
at any second rational prime by [mutual tangency](Dec30QCRotorTwo.lean).
When the charge difference is nonzero, the upper bound gives the claimed
pointwise estimates. If it vanishes, the [tangent lift](Dec30QCRotorAnchor.lean)
at \(q\) and the fifth-power identity imply \(q\mid cK\) for fixed
\(K\ne0\) and the coefficient \(c\) of \(v\bmod q\). Indeed the defect
\(A-DT(p^j)\) is nonzero modulo a fixed prime power at each active prime.
One [eliminant](Dec30QCBandAnchor.lean) per prime and
[reassembly](Dec30QCBandSupport.lean) suffice. Thus \(q\ll H\) in this case.

## Rank one and the last modulus

For every fixed nonzero integral \(L\), each active prime has a depth at
which \(L\cdot J(T(p^j))\) is nonzero modulo \(p^j\), by the
[local theorem](Dec30QCLocalClassify.lean). As above, multiplying the
fixed prime powers gives a uniform bound
\[
                 L\cdot v=0\quad\Longrightarrow\quad q\ll_L H .
\]
This [plane bound](Dec30QCBandPlane.lean) also excludes each zero
coordinate and each pair of equal coordinates for very short observations.

Suppose throughout the rest of the note that \(n\) has no integral
representation. For arbitrarily large \(a\), every nonzero observation
on the support \(S\) satisfying
\[
        a^2<q\le2^{a^5},\qquad a^{1400000}H^3\le q^2
\]
lies on one common vector line. Otherwise every sufficiently late
strip has an independent pair. The [joint rank theorem](Dec30QCPatchRank.lean)
at parameter \(a^2\) covers this strip and the next, so the pair spans
one fixed plane for all later observations. Its normal contradicts
the plane bound. See [sparse](Dec30QCBandSparse.lean).

For a primitive \(N\), if \(v=mN\) then cancelling \(\gcd(q,m)\)
in the cross product with the gradient gives a divisor \(d\mid q\)
with \(q\le d|m|\) and \(nN\in\Lambda(d)\). This
[content argument](Dec30QCBandContent.lean) includes primes dividing \(n\).
Any such \(N\) has a [last supported modulus](Dec30QCRimLast.lean)
\(r\) with \(nN\in\Lambda(r)\), by applying the plane bound to a
nonzero vector orthogonal to \(N\). In particular every observation
parallel to \(N\) has \(q\le rH\).

If \(q\ll H^3\) holds pointwise, two parallel short observations at
\(q,Q\), of heights at most \(q^{2/3},Q^{2/3}\), must satisfy
[the distance bound](Dec30QCBandDistance.lean) \(Q\ll q^4\).
Indeed the primitive height is at most \(q^{2/3}\) and
\(Q\ll\|N\|^2 Q^{2/3}\) by content cancellation.
The successive intervals with parameters \(a,6a^2\) both fit in the
rank-one strip, so at least one is clear. This proves the logarithmic
recurrence with a rational limit.

## The two independent observations

To prove the main result, suppose every sufficiently late test interval
contains a nonzero observation of height at most \(2^{kb}\).
In a rank-one strip with parameter \(a\), use these tests first at
\(b=a^2\) and \(a^4\). For large \(a\) both fit. Take \(N\) primitive
on the common line, put \(W=nN\) and take its last modulus \(r\).
Then
\[
       \|W\|\le2^{a+ka^2},\qquad r\ge2^{(k+100)a^4}.
\]
[Round](Dec30QCLeapRound.lean) to a new integer \(b\ge a^4\) with
\(2^{(k+100)b}\le r\le 2^{(k+101)b}\). Write \(h=a+ka^2\), so
\(120000h\le b\) for large \(a\). Let \(V\in\Lambda(q)\) be the
assumed small observation for this new test interval.
Since \(q>r\|V\|\), its direction differs from \(W\).
Put \(t=W\cdot T(r)\), \(w=V\cdot T(q)\), \(L=W\times V\).
The transfer estimate works both ways. Thus \(Y=T(rq)\) satisfies
\[
             W\cdot Y=t,\qquad V\cdot Y=w .
\]

There is a [rational center](Dec30QCRimObserve.lean) \(A/D\) with
\(D\ne0,\ F(A)=nD^3,\ W\cdot A=Dt,\ tJ(A)=nD^2W,\ A\equiv DT(r)\pmod r\)
and maximum height at most \(2^{240h}\). The
[radical formula](Dec30QCRimRadical.lean) from the one-prime proof
applies directly modulo the composite \(r\), since \(t\ll\|W\|^3\)
and \(W\) has nonzero distinct entries. No reduction of this common
denominator is necessary.

## Why a second tangency is impossible

Suppose there were a rational point \(P/E\) on the intersection line
with \(E\ne0\),
\[
 F(P)=nE^3,\qquad W\cdot P=Et,\qquad V\cdot P=Ew,\qquad L\cdot J(P)=0.
\]
Then \(\delta=Dw-V\cdot A\) is divisible by \(r\). Moreover, for
\(B\ge\max(1000,\|A\|)\), the [reverse defect bound](Dec30QCLeapTangent.lean)
is
\[
              |\delta|\le |F(A)|\,\|L\times A\| B^{476}.
\]
To see this, the case \(DP=EA\) is immediate. Otherwise write
\(DP-EA=zv\) with \(z\ne0\). Put \(f=F(v)\), \(c=A\cdot J(v)\),
\(S'=L\times A\). The chord equation is \(zf=-3Ec\).
The quartic normal \(M\) in the [earlier separation proof](Dec30QCReturn.md)
is parallel to \(S'\). Retaining both factors of the projective ratio
in the [degree-36 identity](Dec30QCLeapRatio.lean) gives
\[
        mS'=lM,\qquad |l|\|v\|^4\le |m|\|S'\|B^{472},\qquad l\ne0 .
\]
Contract with \(v\). Since \(M\cdot v=-F(A)cf\),
\(W\cdot v=0\), and \(z V\cdot v=E\delta\), one gets
\[
                       m(W\cdot A)\delta=3lF(A)c^2 .
\]
The noncube level excludes \(c=0\) by the fifth-power identity.
The estimate follows from \(|3c|\le B^2\|v\|^2\).
Thus \(|\delta|\le 2^{120000h+kb}<r\), forcing \(\delta=0\).

The full second-order precision gives a useful
[square divisibility](Dec30QCLeapProjection.lean).
Write \(A-DY=gU\) with \(U\) primitive when the difference is nonzero.
Let \(c'=A\cdot J(U)\), \(f'=F(U)\), and \(V\equiv xJ(Y)\pmod q\).
Both \(J(A)\) and \(V\) annihilate \(U\). The level and gradient give
\[
            q^2\mid g^2(3c'-gf'),\qquad q\mid xg(-2c'+gf').
\]
Squaring \(g(3c'-gf')\) shows that \(q\) divides it. Combining the
relations yields \(q\mid xg^2c'\) and \(q\mid xg^2f'\). Put
\(K=\prod_i F(A)(F(A)-A_{i+1}^3)(F(A)-A_{i+2}^3)\), with indices modulo
three. The fifth-power identity and primitivity give \(q\mid xg^2K\).
Since every entry of \(D^2(J(A)\times V)\) is a multiple of \(xg\bmod q\),
\[
                  q\mid K\big(D^2(J(A)\times V)_i\big)^2 .
\]
The same conclusion is immediate if \(A=DY\). Here \(K\ne0\), and the
right side is smaller than \(q\) in absolute value by the height bounds.
This forces parallelism, a [contradiction](Dec30QCLeapConflict.lean).
The intermediate [Rim recurrence](Dec30QCRimRecurrence.lean) gives
exponents tending to \(1/4\) by the cruder cubic bound on the charge.

## Forcing that tangency

Apply the strip rank theorem with parameter \(b\). Its window contains
\(W,V\) and the assumed test at \(b^2\). Thus \(L\) annihilates the
late observation. By cancelling one nonzero coordinate, the modulus of
that observation divided by at most its height still divides
\(L\cdot J\) at the corresponding local solution. Since \(S\) is fixed,
[some prime](Dec30QCLeapPrime.lean) \(p\in S\) has this relation through
at least \(10^{10}(k+100)b\) digits for large \(b\).

Let \(x\) be minimal with \(p^x\ge2^b\), put \(I=kx\), and define
\[
 j_0=6I+40x,\quad j_1=10^{10}(I+100x),\quad j_*=2I+50x .
\]
For \(U_j=T(p^j)\) and \(j_0\le j\le j_1\),
\(p^j\mid L\cdot J(U_j)\). The [two-variable pigeonhole argument](Dec30QCLocalPigeon.lean)
supplies \(Z\) independent of \(L\) with the same relation and
height at most \(p^{\lceil j/2\rceil+1}\). Then \(u_j=n(L\times Z)\)
is a nonzero observation of height at most
\(p^{I+3x+\lceil j/2\rceil+2}\). These observations
[fit](Dec30QCLeapDust.lean) in the same strip with parameter \(b\),
and \(u_j\) is independent of \(W\) by maximality of \(r\).
The first charge also [transfers](Dec30QCLeapPrime.lean) to give
\(W\cdot U_{j_*}\equiv t\pmod{p^{j_*}}\).

Choose the first \(j\) with \(u_j\) parallel to \(u_{j_1}\). If \(j>j_0\),
then \(u_{j-1},u_j\) are independent. Their two charges hold at \(U_j\)
by the one-step estimate. Vanishing of the determinants and Cramer
numerators in the strip gives \(W\cdot U_j=t\) and \(V\cdot U_j=w\).
For \(j\ge10000(I+100x)\), the
[approximate multiple-root calculation](Dec30QCLeapLate.lean) on this
line gives precisely the forbidden tangency. The cubic and its directional
derivative vanish modulo \(p^j\), and the recovered numerator and
denominator are small enough to make both plane equations exact.

For smaller \(j\), the primitive direction of \(u_j\) tracks the
gradient through depth \(2000j\), by cancelling the terminal observation.
The [local recovery](Dec30QCLocalPoint.lean) gives a rational point
\(P/E\) with gradient in that direction and the exact charge of \(u_j\).
Write \(d=I+3x+\lceil j/2\rceil+2\), \(H=\lceil(x+d)/2\rceil\).
Then \(\|P\|\le p^H,\ |E|\le p^{H+1}\). If \(j>j_0\) use the first
charge at \(U_j\). If \(j=j_0\) use the transferred congruence at
\(U_{j_*}\). Either precision exceeds \(x+H+3\), making
\(W\cdot P=Et\) [exact](Dec30QCLeapContact.lean). The two independent
charges of \(W,u_j\) force \(V\cdot P=Ew\) by the same Cramer argument.
Also \(L\cdot J(P)=0\) by rank. This supplies the
[forbidden tangency](Dec30QCLeapEarly.lean) in the remaining case.
The conclusion follows by [joining the two tests](Dec30QCLeapJoin.lean).

## Lean verification and scope

The 17 modules prefixed Dec30QCBand, 18 prefixed Dec30QCRim and 27
prefixed Dec30QCLeap form a single chain from Dec30QCLocalCriterion to
Dec30QCLeapRecurrence. The namespaces are ThreeCubesResearch.QC.Band,
.Rim and .Leap under the same prefix. Lean 4.33.1 checked the modules
with reported axioms confined to propext, Classical.choice and Quot.sound.
These results are conditional constraints on compatible rows. They do
not construct the rows or settle the general three-cubes conjecture.
