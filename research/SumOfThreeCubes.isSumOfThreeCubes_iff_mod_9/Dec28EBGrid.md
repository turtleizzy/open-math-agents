# An optimal universal scalar for the simultaneous local norm equations

For signed \(n\), fix a coefficient ring \(R\) and form the free algebras
\[
 K=R[\theta]/(\theta^3-n),\qquad E=R[\omega]/(\omega^2+\omega+1),\qquad
 L=E[\theta]/(\theta^3-n).
\]
Write \(N\) for either cubic norm, so
\(N(r+s\theta+t\theta^2)=r^3+ns^3+n^2t^3-3nrst\).
Let \(\bar{\ }\) fix \(\theta\) and send \(\omega\) to \(\omega^2\).
For \(m\in\mathbb Z\) consider the equations
\[
 \boxed{\quad A B\bar B=m(\theta-z),\qquad NB=m(x+\omega y),\qquad NA=m(x+y).\quad} \tag{1}
\]
Here \(A\in K,\ B\in L,\ x,y,z\in R\). These are equations in twelve scalar coordinates. No cube-sum condition is assumed.

## The local theorem

For \(m=27\) the following are equivalent.

* \(n\) avoids \(4,5\bmod9\).
* Equation (1) is soluble over \(\mathbb Z/D\mathbb Z\) for every positive \(D\).
* Equation (1) is soluble over \(\mathbb Z_p\) for every prime \(p\).

For every \(p\ne3\), scalar \(m=1\) already works over \(\mathbb Z_p\) for every \(n\). On the other hand, if the same scalar works at all moduli at both levels \(3,108\), then \(27\mid m\). Hence **27 is the smallest positive universal scalar** in (1).

[Lean entry point](Dec28EBGridTheorem.lean) in the namespace `ThreeCubesResearch.FixedGrid` contains `uniform_iff`, `padic_iff`, `away`, `minimum`. The underlying definitions are in [Grid](Dec28EBGrid.lean) and [GridLimit](Dec28EBGridLimit.lean). All four theorems check with only the three standard mathematical axioms.

In the [earlier integral grid](Dec26Grid.md) the corresponding twist is \(q=27\) with \(\delta=729\) and first cubic factor \(27A\). The [integral equivalence](Dec28EBGridBridge.lean) makes this change of variables explicit. Thus the [unscaled obstruction](Dec26GridThree.lean) at levels \(3\parallel n\) is respected. The proof selects a local solution at each place and imposes no assertion about the twist needed for a given point. Constructing integral solutions of (1) for every admissible \(n\) remains open.

## Norm identity and cancellation

Set \(Q=x^2-xy+y^2\). Taking norms in the first equation gives
\[
 m^3(n-z^3)=NA\cdot N(B\bar B)=m^3(x+y)Q=m^3(x^3+y^3).
\]
This yields the [cube equation](Dec28EBGridSound.lean) in any domain for \(m\ne0\). Over finite rings one can restore it modulo \(D\) by first taking a solution modulo \(|m|^3D\), cancelling \(m^3\) in the lifted integer congruence, and reducing the full system modulo \(D\). In particular, necessity follows from the cube residues \(0,\pm1\) modulo 9.

Conversely, given a cube-sum solution with \(Q\) a unit and \(NP=Q\), set \(U=(\theta-z)P^\#/Q\), with \(P^\#\) the cubic adjugate. Then \(UP=\theta-z\) and \(NU=x+y\). Thus \(NB=x+\omega y\) suffices when \(Q\) is a unit, by taking \(P=B\bar B\). Multiplying both \(A,B\) by \(c\) [scales](Dec28EBGridScale.lean) \(m\) by \(c^3\).

## Primes away from 3

Work modulo \(p^k\), \(k\ge1\). [GridRegular](Dec28EBGridRegular.lean) constructs solutions at scalar one.

* For \(p\mid n\), lift \(-1\) to a root \(z^3=n-1\). Take \(x=1,y=0,B=1,A=\theta-z\). This covers the split primes dividing \(n\) as well.
* For \(n\) a nonzero cube modulo \(p\), lift \(w^3=n\) and take \(x=1,y=-1,z=w\). Here \(Q=3\). Set \(3a=-\omega\) and \(B=1+a+a\theta/w+a\theta^2/w^2\). Its [norm](Dec28EBGridCube.lean) is \(1+3a=1-\omega\).
* Otherwise \(p\equiv1\bmod3\). First solve \(x^3+y^3+z^3=n\bmod p\) with \(x\ne0\) via [two cubes](Dec26MAHallSum.lean) for \(p\ne7\), or a small table for 7. Lift \(x\) holding \(y,z\) fixed. Here \(Q\) is automatically a unit since \(p\mid Q\) would imply \(n\equiv z^3\bmod p\). The nontrivial root \(n^{(p-1)/3}\) lifts to a cube root \(r\) of unity. Along with \(s=-1-r\) it gives the two projections of \(E\) with \(r-s\) a unit. Each of \(x+ry\) and \(x+sy\) is a unit, hence of the form \(n^i b^3\) with \(i=0,1,2\) by the [cube classes and lifting](Dec28EBGridCosets.lean). Use \(b\theta^i\) for the norm on each side, then [interpolate](Dec28EBGridSplit.lean) the three coefficients to recover \(B\).

## The prime 3

Any integer congruent to \(\pm1\bmod9\) has cube roots modulo all powers of 3 by [lifting](Dec28EBGridRoots.lean).

* For \(n\equiv 0,\pm2\bmod9\), take \(x=\pm1\) so \(n-x^3\equiv\pm1\bmod9\), then \(y=0,\ z^3=n-x^3\). Use \(B=x,\ A=\theta-z\) and scale both by 3.
* For \(n\equiv\pm1\bmod9\), take \(x=-3,y=-6,\ z^3=n+243\). The choice \(B=3(1-\omega), A=\theta-z\) works since \(B\bar B=27\).
* For \(n=3k,\ 3\nmid k\), choose \(s=\pm1\) congruent to \(-k\bmod3\), and put
\[
 B=s\big(3+(2+\omega)\theta^2\big),\qquad x=s(1+k^2),\quad y=2sk^2 .
\]
Then \(NB=27(x+\omega y),\ B\bar B=9P,\ P=1+k\theta+\theta^2\) with \(NP=Q=1+3k^4\) a unit. Since \(x\equiv y\equiv k\bmod3\), we have \(n-x^3-y^3\equiv\pm1\bmod9\). Choose \(z^3=n-x^3-y^3\) and take \(A=3(\theta-z)P^\#/Q\).

[GridPhase](Dec28EBGridPhase.lean) checks these formulas, and [GridThree](Dec28EBGridThree.lean) assembles the residue cases. The [Chinese remainder theorem](Dec28EBGridCRT.lean) gives arbitrary moduli. [Compactness](Dec28EBGridCompact.lean) gives compatible roots in the twelve \(p\)-adic coordinates, since the equations modulo \(p^k\) give nested nonempty closed sets. [GridPadic](Dec28EBGridPadic.lean) recovers the equations by separation.

## Optimality

Take \(m\ne0\) working for levels 3 and 108. At 3, the cube equation modulo 9 forces each coordinate to be a unit modulo 3. But \(\operatorname{Im} NB\) is divisible by 3 since \(3\mid n\) and \(\operatorname{Im}(a+b\omega)^3=3ab(a-b)\). Thus \(3\mid m\).

At 108 take a solution including the cube equation modulo 243. Reducing modulo 27 gives \(n=0\), so \(A_0^3=m(x+y)\) and \(B_0^3=m(x+\omega y)\) for the constant coefficients. The first cube is divisible by 3, hence zero modulo 27. Writing \(B_0=a+b\omega\), the second equation then gives
\[
 0=(a+b)^3-9ab^2\bmod27.
\]
Consequently \(3\mid a+b\), then \(3\mid ab^2\), and hence \(3\mid a,b\). Thus \(mx=my=0\bmod27\). If \(27\nmid m\) then \(3\mid x,y\), so \(3\mid z\) as well. Dividing the cube equation modulo 243 by 27 would represent \(4\bmod9\), a contradiction. See [GridSmall](Dec28EBGridSmall.lean), [GridNine](Dec28EBGridNine.lean) and [GridSharp](Dec28EBGridSharp.lean).
