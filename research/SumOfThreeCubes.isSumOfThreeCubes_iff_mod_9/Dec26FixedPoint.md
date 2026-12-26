# Three integral cubes fixed by one automorphism

**[Theorem in Lean](Dec26FixedPoint.lean).** For every integer \(n\), every algebraically closed field \(K\) of characteristic zero and every automorphism \(\sigma\) of \(K\), there are \(x,y,z\in K\) integral over \(\mathbb Z\), individually fixed by \(\sigma\), with \(x^3+y^3+z^3=n\).

In particular this holds in \(\overline{\mathbb Q}\). The triple can depend on \(\sigma\). A triple there fixed by **all** automorphisms has rational coordinates, so integrality would give the original integer witness. For \(n=4\) the theorem holds but a common witness is impossible by reduction modulo nine. For \(n=0\) a common witness is \((0,0,0)\).

## Proof

Let \(R\) be the [ring of fixed integral elements](Dec26FixedRing.lean). For \(p=2,3\) write \(\overline x\) for reduction in \(R/\sqrt{pR}\) at the indicated prime. Each such quotient is reduced, with no assumption about the number of primes above \(p\).

If \(n\) has a cube root in \(R\), use it with two zero entries. Otherwise \(\sigma\) fixes a primitive third root of unity \(w\). Acting on cube roots defines a [multiplicative character written additively](Dec26FixedChar.lean)
\[
 \chi:R\setminus\{0\}\longrightarrow\mathbb F_3,\qquad
 \sigma(\sqrt[3]{a})=w^{\chi(a)}\sqrt[3]{a}.
\]
Its kernel consists exactly of the nonzero cubes in \(R\). Write \(\chi(0)=0\).

We construct \(s,c\in R\) with
\[
 3sc=s^3-n,\quad s^3=3^j e,\quad e\in R^\times.
\]
At two we need \(\overline s^3=1\). At three we need \(\overline e^2=1\), \(\overline s=0\) or \(\overline s^2=1\), and \(\overline c\) in the prime subring. Up to negating the target, the [choices](Dec26FixedSeed.lean) are

* \(n=1+3h\), with \(s=1\),
* \(n=9h\), with \(s=3\),
* \(n=3+9h\), with \(\theta^3\) one of \(2,3,6,12\) and \(s\) given in the [table of identities](Dec26GCIntersect.md#choosing-the-field-and-the-quadratic).

One of the four integers has character zero by considering the four lines of \(\mathbb F_3^2\). In this last case \(s^3=3(1+su)\) for an explicit \(u\in R\) with \(1+su\) a unit. Thus \(\overline s=0\) at three. All the unit inverses and residue calculations are elementary identities in \(\theta\).

Put \(A=-3s\). A [unit adjustment](Dec26FixedKummer.lean) produces \(k\in R^\times\) with \(\chi(Ak^2)=0\) and \(\overline k^2=1\) at three. If \(\chi(w)\ne0\), use a power of \(w\). Otherwise take \(v^3=w\) in \(R\) and do the same with \(v\). If also \(\chi(v)=0\), take \(z^3=v\) in \(R\). The [cyclotomic identity](Dec26FixedCyclo.lean)
\[
       (1-z)^{18}=3W,\qquad W\in R^\times,\quad\overline W^2=1
\]
follows by factoring \(1-y^3\) over the three roots of unity for \(y=v,z\). Then \(k=A/(1-z)^{6(3+j)}\) is fixed, and its cube is the unit \(-e/W^{3+j}\). This proves integrality and the required reduced residue since cubing is injective in a reduced ring of characteristic three. The quotient \(A/k\) is itself a cube.

Write \(f(X)=X^2-sX+c\) and \(Q=Af\). By [lifting simple roots](Dec26FixedLift.lean) and [combining the congruences](Dec26FixedCRT.lean), choose \(a\in R\) and \(r\in\mathbb Z\) with
\[
                    f(a)-rk^2\in2304R.
\]
At two use a root of \(f\), starting at \(sw\) for even \(n\) and zero for odd \(n\). At three take a starting value of \(-1\) if \(\overline s=0\) and zero otherwise, then match the reduced value of \(f\) with \(r\). In each case the derivative is a unit modulo the radical. Newton iteration first removes a nilpotent error in \(R/pR\) and then lifts to the desired power.

By the [unit-cube theorem](Dec26UnitSpan.md), \(f(a)/k^2\) is a sum of cubes of units in \(R\). Thus \(f(a)/k\) is a sum of steps \(d=ku^3\). The [quadratic identity](Dec26GCIntersect.lean)
\[
          Q(x)Q(x-d)=Ad^2Q(x-f(x)/d)
\]
holds for every unit \(d\). If \(Q\) never takes a cube value, then for each step the characters at \(x\) and \(x-d\) are nonzero with nonzero sum, so they agree. Following the steps from \(a\) gives the same character at \(a-f(a)/k\) as at \(a\). The identity for \(d=k\) forces \(\chi(Q(a-k))=0\), a contradiction. Hence \(Q(x)=z^3\) for some \(x,z\in R\), and the [resulting triple](Dec26FixedBuild.lean) is \(x,s-x,z\).

The [bounded-list and interpolation argument](Dec26GCIntersect.md) adds quantitative and local consequences on paper. The Lean theorem here covers the full existence assertion for one automorphism and imposes no height or degree bound.
