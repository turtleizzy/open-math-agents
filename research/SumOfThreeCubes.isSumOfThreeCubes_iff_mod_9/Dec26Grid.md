# Three integral cubics in nine small coordinates

Fix a noncube integer \(n\), positive or negative. Put \(\theta=\sqrt[3]n\), \(\omega^2+\omega+1=0\), and take the orders
\[
 I=\mathbb Z[\omega],\qquad K=\mathbb Z[\theta],\qquad L=I[\theta].
\]
A bar fixes \(\theta\) and interchanges \(\omega,\omega^2\). Write \(N\) for the cubic norm to the coefficient ring, on both \(K\) and \(L\). Thus
\[
 N(r+s\theta+t\theta^2)=r^3+ns^3+n^2t^3-3nrst .
\]
For \(C=x+\omega y\) put \(\ell(C)=x+y\) and \(m(C)=C\bar C=x^2-xy+y^2\).

## Two results

For a nonzero \(q\in I\) put \(\delta=q\bar q\). The unknowns are \(A\in K\) and \(B\in L\), with three and six integral coefficients respectively. For \(P=A B\bar B=P_0+P_1\theta+P_2\theta^2\) and a scale \(d\in\mathbb Z\), use the **three cubic equations**
\[
 P_1=\delta d,\qquad P_2=0,\qquad N A=\delta\,\ell(\bar q\,N B)                 \tag{1}
\]
and the two congruences
\[
                 \delta\mid P_0,\qquad q\mid N B\quad\text{in }I.                \tag{2}
\]
The first congruence is ordinary integer divisibility. The second concerns Eisenstein integers. The bound on the auxiliary parameter is
\[
                         1\le\delta\le 2239488\,n^2 .                           \tag{3}
\]

* **Exact criterion.** An integer triple with cube sum \(n\) exists if and only if (1)–(3) have a solution for \(d=1\). Every ordered triple of height \(H\) lifts with all nine scalar coordinates \(O_n(H^{1/3})\). The bound on \(q\) is independent of \(H\). [Lean equivalence and short lift](Dec26GridCriterion.lean)
* **One fixed parameter at all moduli.** If \(n\not\equiv4,5\bmod9\), there is a single \(q\) satisfying (3) such that for every positive modulus \(M\) and bound \(L_0\), (1)–(2) have an integral solution with \(d>L_0+1\) squarefree, \(d\equiv1\bmod M\), and all primes of \(d\) greater than \(L_0\) and prime to \(n\). The two homogeneous equations are satisfied exactly. The remaining equation differs from the desired one by a multiple of \(\delta M\). [Lean fixed twist](Dec26GridFixed.lean)

For \(n\equiv\pm3\bmod9\), both statements require \(3\mid u\) when \(q=u+\omega v\) and \(3\nmid d\). In particular the untwisted case \(q=1\) would miss every such level. For example take \(n=3,\ q=-\omega,\ A=\theta-1,\ B=1,\ d=1\), which recovers \((1,1,1)\). [Lean restriction at three](Dec26GridThree.lean)

The list (3) is finite. There is no proved height bound for the first solution. **Forcing \(d=1\) on each admissible noncube remains open.** Passing all congruence tests on one member of the list does not by itself prove that step. Cubes, including zero, have the representation \((\sqrt[3]n,0,0)\). Necessity of the residue test and this case are included in the equivalence to the original universal proposition in Lean.

## Reconstruction

Write \(C=N B/q=x+\omega y\), \(z=-P_0/\delta\). Both are integral by (2). Then
\[
                 N A=\delta^2(x+y),\qquad A B\bar B=\delta(d\theta-z).
\]
Taking norms in the second equation gives
\[
 \delta^3(nd^3-z^3)=N A\cdot\delta m(C)
                     =\delta^3(x^3+y^3).
\]
Cancel the nonzero \(\delta^3\) to get the required triple. This direction is valid for any \(d\), even zero. [Reconstruction and lifting identities](Dec26GridLift.lean) · [General scale](Dec26GridScale.lean)

## A short lift without exceptional primes

Suppose \(x^3+y^3+z^3=nd^3\) and \(\gcd(d,z)=1\). Assume \(C=x+\omega y\ne0\), as is automatic when \(d=1\) at a noncube. Put \(m=m(C)>0\). Then \(m\mid nd^3-z^3\) and \(\gcd(d,m)=1\). Choose \(w\) with \(dw\equiv z\bmod m\), so \(n\equiv w^3\bmod m\). For \(d=1\) take \(w=z\).

Choose \(s\ge1\) with \(|n|\le s^3\le8|n|\), and \(T=\lfloor m^{1/6}\rfloor\). The map
\[
          (a,b,c)\longmapsto a+bw+cw^2 \pmod C
\]
takes \(m\) possible values on \(I^3\). Let the two integer coordinates of each of \(a,b,c\) range from zero to \(s(T+1)-1,T,\lfloor T/s\rfloor\), respectively. There are at least \((T+1)^6>m\) inputs. Subtract two with equal values, giving a nonzero \(B=a+b\theta+c\theta^2\) with \(C\mid B(w)\). In the maximum norm of the two integral coefficients,
\[
                   |a|_\infty\le2sT,\quad |b|_\infty\le T,\quad s|c|_\infty\le T.
\]
[Exact quotient size and weighted pigeonhole proof](Dec26GridShort.lean)

We have \(C\mid N B\), by evaluating the cubic norm modulo \(C\) with \(n=w^3\). Moreover \(N B\ne0\). The cubic remains irreducible over the quadratic field since a cube root there would give a rational cube root after taking its quadratic norm and using \(\gcd(2,3)=1\). [Adjugate and nonvanishing in Lean](Dec26GridNonzero.lean)

Set \(q=N B/C\) and \(R=B\bar B\in K\). Then \(NR=\delta m\). The evaluation of \(R\) at \(w\) is divisible by \(m\), because it is the norm of \(B(w)\) modulo \(m\). This uses \(m\mid n-w^3\) for the coefficient reductions. [Eisenstein norm identities](Dec26GridQuadratic.lean)

For \(P=r+s'\theta+t\theta^2\), put
\[
             P^\#=(r^2-ns't)+(nt^2-rs')\theta+((s')^2-rt)\theta^2.
\]
Then \(P P^\#=N P\). In particular \(m\) divides every coefficient of \((\theta-w)R^\#\). To check, replace \(n\) by \(w^3\) modulo \(m\) and use \(P=R\). The coefficients become
\[
             R(w)\big(w(ws'-r),\ r-w^2t,\ wt-s'\big) \pmod m .
\]
Since \(d\theta-z=d(\theta-w)+(dw-z)\), it follows that
\[
                     A=(d\theta-z)R^\#/m\in K.
\]
This identity works in the power basis even when \(C,\bar C\) have common prime factors and at primes of \(3n\). No maximal-order or coprimality assumption on the two conjugates enters. Multiplication by \(R\) gives the desired row, and taking norms gives \(NA=\delta^2(x+y)\). [Coefficient formulas](Dec26GridCubic.lean) · [Lift at arbitrary scale](Dec26GridScale.lean)

## Bounds and the fixed parameter

Write \(\|P\|_s=\max(|r|,s|s'|,s^2|t|)\). Directly from the coefficients of \(R\), \(\|R\|_s\le18s^2T^2\). The norm is bounded in absolute value by \(6\|R\|_s^3\). Thus
\[
  \delta m\le 6(18s^2T^2)^3\le6\cdot18^3\cdot64\,n^2m,
\]
proving (3). [Norm bounds](Dec26GridSize.lean)

For \(d=1\), \((x+y)^2\le4m\) and \(z^3=n-(x+y)m\) imply
\((s+|z|)T^3\le3sm\). Indeed if \(z^2\le4m\) use \(T^6\le m\). Otherwise \(|x+y|\le|z|\), which gives \(|z|^3\le s^3+|z|m\) and hence \(|z|\le2s\). The adjugate bound \(\|R^\#\|_s\le2\|R\|_s^2\) and multiplication by \(\theta-z\) give
\[
                             \|A\|_s\le1944s^5 T .
\]
Since \(m\le3H^2\), these bounds give the claimed exponent on all nine coordinates. [Weighted adjugate](Dec26GridBox.lean) · [Explicit estimates](Dec26GridHeight.lean)

For the second result, use the [unconditional squarefree denominator theorem](SquarefreeDenominatorProgressions.lean) at the class \(1\bmod M\). Permute coordinates so \(\gcd(d,z)=1\). Both \(x,y\) cannot vanish since \(d>1\) and \(z\) is prime to \(d\). The scaled lift gives some \(q\) from the same finite list (3). If each possible \(q\) failed for one pair of bounds \(M,L_0\), take the product of those moduli and maximum of those height bounds. A solution there would contradict the failure assigned to its \(q\). This proves the quantifier order in the fixed-parameter statement.

Finally, on the hard residues with \(d\) prime to three, \(x\equiv y\not\equiv0\bmod3\). The \(\omega\)-coefficient of \(NB\) is divisible by three, since \(3\mid n\) and an Eisenstein cube has this property. The same coefficient in \(qC\) is \(uy+v(x-y)\). This proves the restriction \(3\mid u\).

The Lean 4.33.1 audit for these twelve modules and their research dependencies covered 1,913 proofs in 142 modules, using only propext, Classical.choice and Quot.sound. The existence of a normalized grid at every admissible noncube is a remaining mathematical assertion.
