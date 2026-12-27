# Integral lifts at a cusp and the equation with value −1

Write \(s=x+y,\ d=x-y,\ T=s^3-4n\). We seek
\[
                   T+3s d^2+4z^3=0,\qquad d\equiv s\pmod 2.
\]
The [branch construction](Dec26Branch.md) uses interpolation in a variable \(s\). Here we solve the interpolation problem modulo a large divisor at one integer \(s\). This gives a criterion for the full signed conjecture and a simpler polynomial equation in a primitive case. We classify the local solutions of the latter in the sense of deciding exactly which parameters allow solutions at every finite place.

## 1. A lift without a squarefreeness assumption

For arbitrary integers \(A,B\), [the lift lemma](Dec26CuspLift.lean) gives integers \(f,g,c\) such that
\[
 fg=A^2-B^3,\quad c^2\equiv B,\ c^3\equiv A\bmod f,\quad
 g\mid f^2,\quad g\mid c^4,\quad g\mid B^2.
\]
Every common divisor of \(A,B\) divides \(f\). If \(l\mid B\) and \(l^2\mid A\), then \(l^2\mid g\).

Indeed, split \(A=Ja,B=Jb\) with \((a,b)=1\), then \(L=a^2-Jb^3,\ J=\delta j,\ L=\delta t\) with \((j,t)=1\). This splitting also permits zero inputs. Modulo \(L\), take \(c_0=a/b\), using \((L,b)=1\). It has the requisite square and cube modulo \(L\). Take
\[
       u j+v t=1,\qquad c=ujc_0,\qquad f=Jt,\quad g=J\delta.
\]
For instance \(c^2-B=(uj)^2(c_0^2-B)+((uj)^2-1)B\), with both terms divisible by \(Jt\). The cube works the same way. The last divisibility assertion follows from \(l^2\mid J^2,JL\) and Bézout for \(j,t\).

## 2. Criterion equivalent to the conjecture

Take \(A=36s^2d,\ B=-12s z\) so \(A^2-B^3=-432s^3 T\). Suppose \(sT\ne0\). We can write \(f=12s F,\ g=-36s^2 G\). From [factor](Dec26CuspForm.lean) and [get_pair](Dec26CuspShift.lean) we obtain
\[
 \begin{gathered}
 FG=T,\quad G\mid 4F^2,\quad G\mid 4q^2,\quad c^2=12s q,\quad z=F k-q,\\
 Fu+cz=-3s d,\qquad Fu^2+2czu+12skz^2=-3sG.
 \end{gathered}
\]
In particular every odd prime dividing \(T\) to exponent one divides \(F\). Write
\[
 D=u^3(u+4ck),\qquad E=24sk^3F+u^2+2uck-2c^2 k^2 .
\]

**Exact test.** Fix any natural bound \(N\). A signed integer \(n\) is a sum of three integer cubes if and only if there exist integers \(s,F,G,c,q,k,u\) with

* \(sFGk\ne0,\ FG=s^3-4n,\ G\mid 4F^2,\ G\mid4q^2,\ c^2=12s q\),
* \(D\) nonsquare, and some prime \(p>N\) dividing \(u\) exactly once,
* \(E^2-D=-144s^2 k^3G\),
* \(Fu+c(Fk-q)=-3s(2x-s)\) for some integer \(x\).

The output is \((x,s-x,Fk-q)\). Here \(E\) is prescribed. Solving a norm equation with an unrelated first coordinate would leave a further constraint. [Lean proof and equivalence to the exact target](Dec26CuspTest.lean)

For necessity, [choose an ordering or a new triple](Dec26FlexOrder.lean) with \(sdz\ne0\). When \(T=0\), one has \(s=2v,\ n=2v^3\) and may start again with \((v,0,v)\). After the lift, replace
\[
     (c,k,u)\mapsto (c-12sFa,\ k-2ca+12sFa^2,\ u+12sz a),\qquad q'=Fk'-z .
\]
The two equations in \(u\) are preserved and \(G\mid 4(q')^2\). For any prime \(p>N\) prime to \(12szdG\) we can arrange \(u'\equiv p\bmod p^2\). The two equations then give \(p\nmid c'k'\), so the exponent in \(D'\) is three. [Prime selection](Dec26CuspMark.lean) The norm equality is precisely the second equation in \(u\) after multiplying by \(48sk^3\). The reverse implication uses both equations to recover the level.

For example \(n=3,\ (s,F,G,c,q,k,u)=(-1,-13,1,114,-1083,83,33)\) allows \(p=11\). Here \(E=-35763,\ D=1361329497\) and \(x=4\) gives \((4,-5,4)\).

## 3. The primitive case

Put \(F=s^3-4n,\ Z=Fk-3sv^2\) and form
\[
 \begin{aligned}
 Q(s,F,v,k,w)&=3sF w^2+12s v Z w+4 k Z^2\\
  &=4F^2 k^3+3sF(w^2+4kvw-8k^2v^2)-36s^2v^3(w-kv).
 \end{aligned}
\]
This corresponds to \(G=1,\ c=6sv,\ q=3sv^2,\ u=3sw\) in the two equations, with the auxiliary prime condition dropped.

**[Primitive test](Dec26CuspUnit.lean).** For fixed \(n,s\), \(Q=-1\) has an integer solution in \(v,k,w\) if and only if there is a representation with \(x+y=s\) and \(\gcd(F,2z)=1\).

Indeed \(FQ=3s(-Fw-2vZ)^2+4Z^3\). At value \(-1\), \(F,2Z\) are coprime by the formula for \(Q\). Recover \(d=-Fw-2vZ\) and use parity. Conversely choose \(v\) modulo \(F\) to satisfy \(2zv\equiv-d\bmod F\). The level equation gives \(F\mid z+3sv^2\), by cancellation of \((2z)^2\), and now \(k,w\) are integral.

If \(F\) is squarefree and \(\gcd(F,6s)=1\), every representation at this \(s\) meets the primitive condition. Any common prime of \(F,z\) would divide \(d\) and then its square would divide \(F\). [Lean proof](Dec26CuspSquarefree.lean)

## 4. All finite places with \(v\) fixed

For integers \(n,s,v\), \(Q=-1\) has a solution \(k,w\in\mathbb Z_p\) for every prime \(p\) if and only if

1. \(\gcd(F,6sv)=1\),
2. \(n-s^3\) or \(n-7s^3\) is \(1\) or \(-1\) modulo 9,
3. \(n\) is a cube modulo each prime \(p\ge5\) dividing \(s\).

[Necessity](Dec26CuspPlaces.lean) follows by reduction and the identity for \(FQ\). For [sufficiency](Dec26CuspSufficient.lean), at \(p\mid F\), set \(w=0\) and lift the simple root of \(4k(Fk-3sv^2)^2+1\) modulo \(p\). Elsewhere, \(F\) is a unit so we can [recover \(k,w\)](Dec26CuspLocal.lean) from local solutions at prescribed pair sum. At three take \(x=0\) or \(-s\) and lift a unit cube. At two use the oddness of \(s\). At primes at least five dividing \(s\), take \(x=0\) and lift a nonzero root modulo \(p\). The other primes use [good reduction](PairSumFibers.lean). At the real place, \(w=0\) leaves an odd degree polynomial in \(k\) when \(F\ne0\).

For any admissible \(n\) put
\[
 \varepsilon=\begin{cases}
 -1& n\bmod9\in\{1,3,7\},\\
 +1&\text{otherwise}.
 \end{cases}
\]
The choice \(s=\varepsilon\) works at all finite places for every \(v\) coprime to \(F\). So does **every** \(s=-p\varepsilon\) for a prime \(p\equiv5\bmod6,\ p\nmid n\). Indeed \(s^3\equiv\varepsilon^3\bmod18\) and cubing modulo \(p\) is bijective. [Lean proof including unboundedness for \(n\ne0\)](Dec26CuspPrime.lean)

## 5. Positive density with the squarefree condition

This last argument is on paper. Fix an admissible \(n\ne0\). The primes in the preceding progression for which \(F\) is squarefree have relative density among all primes
\[
  \frac12\prod_{q\ge5\ {\rm prime}}\left(1-\frac{\rho(q^2)}{q(q-1)}\right)>0,
 \qquad
 \rho(q^2)=\#\{t\in(\mathbb Z/q^2)^\times:
                  (-\varepsilon t)^3-4n\equiv0\bmod q^2\}.
\]
Indeed the cubic has no repeated roots over \(\mathbb Q\), since \(n\ne0\). For \(q\ge5\) a unit root is simple modulo \(q\), hence \(\rho(q^2)\le3\). At two there is no unit root, and at three there is none on our chosen progression. The finitely many primes dividing \(n\) have no effect on the density.

For completeness, a restriction to this progression follows from the unrestricted [Main Theorem of Helfgott, *Square-free values of f(p), f cubic*](https://arxiv.org/pdf/1112.3820#page=1). Among all primes, the density passing the square tests up to a fixed bound is the finite product by the prime number theorem in arithmetic progressions and CRT. By Helfgott the density passing all tests is the infinite product. Their difference tends to zero, and bounds the upper density of the error in **any** fixed progression. For \(p\equiv5\bmod6\) the finite products start with \(1/2\) and use only \(q\ge5\). This proves the formula. It gives at least \(1/8\) by bounding \(\sum_{q\ge5}3/(q(q-1))\) by the sum over all integers at least five.

Consequently there are many choices of pair sum for which the primitive equation is exact and soluble everywhere locally even with \(v=1\). Producing a single **integer** solution, allowing \(v\) to vary, remains open in general. The criterion in §2 allows arbitrary pair sums and does not require squarefreeness.
