# The exact image of the free sextic construction

Write \(s=-(x+y)\), \(r=x-y\). This sign convention makes the equation
\[
                     4z^3-3sr^2=s^3+4n.                            \tag{1}
\]
The [sextic family](Dec26Sextic.md) has a free version before the multiplier is fixed. Its exact image admits a test on the **output**. This also clarifies what is imposed by working in that family.

For \(s\ne0\) let
\[
 f(X,Y)=X^3-\frac zsXY^2+\frac{r}{3s}Y^3 .
\]
Write \(\mathcal A\) for the condition
\[
             \exists U,V\in\mathbb Q,\qquad f(U,V)=-n.               \tag{2}
\]

**Image theorem.** Suppose \(n\) is a noncube in \(\mathbb Q\) and \(2s^3+9n\ne0\). The rational data \(s,z,r\) come from the free sextic formulas with \(u\ne0\) and the exact pair sum if and only if (1) and (2) hold. This allows either of \(g\pm h/2\) to vanish. [Lean theorem](Dec26SexticWide.lean)

The restriction to \(u\ne0\) costs no unsolved integer levels. In the remaining case the formulas force \(n=2t^3\) for a rational \(t\), necessarily integral when \(n\) is integral since the denominator cubed divides two. If \(2s^3+9n=0\) with \(s,n\) integral, then \(s=3a\) and \((a,a,-2a)\) works. [Lean exceptional case](Dec26SexticTest.lean)

The auxiliary condition genuinely excludes some points. It also permits whole levels beyond the [split test](Dec26GUSplit.md). Neither fact determines whether there is a suitable point at every admissible level.

## An integer criterion with a single congruence

Fix nonzero integers \(n,s\). Seek rationals \(A,B,d,p,q\) with \(d\ne0\) and
\[
 \begin{aligned}
 L&=A+B+9n=sd^2,\\
 M&=AB-27n^2=(sd)^3,\\
 F(p,q)&=-np^3+(B+6n)p^2q+(A+6n)pq^2-nq^3=1 .
 \end{aligned}                                                       \tag{3}
\]
Define the following polynomials.
\[
\begin{aligned}
 K_1 &=p^2-pq+q^2,\\
 h_1 &=(B+3n)p^2+6npq+(A+3n)q^2-s^2d K_1,\\
 C &=-2Bp^3-18np^2q+18npq^2+2Aq^3,\\
 E &=(2A+4B+27n)p^3-3Bp^2q+3Apq^2-(4A+2B+27n)q^3,\\
 j&=dC+sE .
\end{aligned}
\]
The last test is
\[
                              j+9s\in18\mathbb Z .                  \tag{4}
\]
This assertion makes sense even for rational inputs. In fact integral parameters throughout (3) are impossible for even \(n\). If \(sd\) is odd, both \(A,B\) would be odd and their sum even. If \(sd\) is even, both would have to be even, forcing \(F\) even.

**Exact scope.** Conditions (3) and (4) imply the existence of an integer triple of level \(n\) with pair sum \(-s\). When \(2s^3+9n\ne0\) they are equivalent to the existence of such a triple satisfying (2). [Lean equivalence and implication to the Formal Conjectures predicate](Dec26SexticTest.lean)

In more detail, the [binary covariants](Dec26GUCovariant.md) of \(F\) satisfy
\[
 \Delta=M^2+4nL^3,\qquad H=Lh_1,\qquad G=Lsd\,j .
\]
In the last two formulas use the first two rows of (3). Cancelling in \(4H^3-G^2=27\Delta F^2\) gives
\[
               4h_1^3-sj^2=27(s^3+4n)F^2 .
\]
Thus \(z=h_1/3,\ r=j/9\) satisfy (1) at \(F=1\). Test (4) gives \(r\) integral of the correct parity. Now \(4z^3\) is integral and hence so is \(z\). When \(3s\) is squarefree, one can instead require just \(h_1\in3\mathbb Z\). The general normalization \(F=u^3\) replaces \(3,9\) in the two divisions by \(3u^2,9u^3\). Equivalently replace \(p,q\) by \(p/u,q/u\).
[Lean factors and identity](Dec26SexticReduced.lean) · [Integer tests](Dec26SexticOneTest.lean)

## The change of variables

Use \(K,P,S_0,D_0,Z_0\) as in the [free formulas](Dec26Sextic.md), with \(p=g+h/2,\ q=g-h/2\). Put
\[
 \ell=u^3/2+ua-n(p^3+6pq^2-2q^3),\qquad
 R=u^3/2-ua-n(q^3+6qp^2-2p^3).
\]
Then
\[
             S_0=\ell R-27n^2(pq)^3,\qquad
             P=-p\ell-qR-9n(pq)^2 .
\]
For \(pq\ne0\) put \(\ell=Apq^2,\ R=Bp^2q\). Adding and subtracting gives
\[
 u^3=F(p,q),\qquad 2ua=Apq^2-Bp^2q+3n(p-q)K_1.
\]
Now \(S_0=(pq)^3 M,\ P=-(pq)^2 L\). Setting \(d=-1/(pqw)\) changes \(s=-Pw^2,\ S_0=(Pw)^3\) to the first two rows of (3). The coordinate identities are
\[
       3u^2Z_0=-(pq)^2H,\qquad 9u^3 D_0=-(pq)^3G .
\]
These steps reverse. If \(n\) is a noncube, \(F(p,q)=u^3\ne0\) already implies \(pq\ne0\). [Lean polynomial identities](Dec26SexticCubic.lean) · [Change in both directions](Dec26SexticOpen.lean)

## Why the rational condition is necessary

With \(T_\pm=u^2/2\mp a/3\) the identity
\[
 T_\pm^3+Z_0T_\pm+n\big((g\pm h/2)u\big)^3=\pm D_0/3
\]
does not use \(S_0\). With \(pu\ne0\) take \(U=T_+/(pu),\ V=Pw/(pu)\). If \(p=0\) use \(U=T_-/(qu),\ V=-Pw/(qu)\). At least one choice is available since \(P\ne0\). Substitution gives (2) using \(s=-Pw^2,z=Z_0/P,r=D_0/(P^2w)\). In particular **even the approximating progressions** already have this auxiliary point when \(s\) is the negative of the multiplier. They still require the exact pair sum.
[Lean identities](Dec26SexticWide.lean) · [Application to the progressions](Dec26SexticTest.lean)

There is also a short proof from (3). Take \(U=F_p(p,q)/3,\ V=sdq\). Here \(F_p\) denotes a partial derivative. The identity
\[
        F_p^3-3H F_p q^2+Gq^3=-27nF^2
\]
gives (2) directly. [Lean polar identity](Dec26SexticAux.lean)

## Recovering all parameters from one auxiliary point

Suppose (1) and (2) hold, \(ns\ne0,\ 2s^3+9n\ne0\). Put \(x_0=1/s\) and \(I=(U,V)\). Choose the second column \(T\) so that \(\det(I,T)=1\) and
\[
               f(IX+TY)=-nX^3+bXY^2+cY^3 .
\]
For example take \(T=(f_Y(I),-f_X(I))/(3n)\). By discriminant invariance and (1),
\[
                       4nb^3-27n^2c^2=1+4nx_0^3.
\]
Choose \(y_0=\pm1\) with \(D=9ncx_0-y_0(2b+x_0)\ne0\). If both choices fail, \(c=0,\ b=-x_0/2\) would force \(2s^3+9n=0\). Set
\[
 X=\frac{y_0(b-x_0)-9nc(b+x_0)}{D},\qquad
 Y=\frac{6n(b^2+bx_0+x_0^2)}{D},\qquad J=IX+TY .
\]
Then \(Y\ne0\), and direct expansion gives
\[
 \begin{aligned}
 3n(X^2+X+1)&=(b-x_0)Y^2,\\
 (2b+x_0)X+b-x_0+3cY&=0,\\
 3nx_0 X+y_0Y+3n(b+x_0)&=0 .
 \end{aligned}
\]
Consequently \(f(J)=-n\). The binary cubic \(F(p,q)=f(Ip+Jq)\) has parameters
\[
        B=-3nX-6n,\qquad A=-3nX^2+bY^2-6n,
        \qquad L=x_0Y^2,\qquad M=y_0Y^3 .
\]
Use \(d=y_0Y/s\) and \((p,q)=(J_2,-I_2)/Y\). Then \(Ip+Jq=(1,0)\) and (3) holds. The transformed Hessian and Jacobian give \(z\) and \(-y_0 r\). To change the latter sign interchange \(A,B\) and \(p,q\) simultaneously.
[Lean change of basis](Dec26SexticBasis.lean) · [Second point](Dec26SexticChord.lean) · [Both implications](Dec26SexticImage.lean)

## Two comparisons with actual points

* In the [split construction](Dec26GUSplit.md) write \(z=B+3st^2,\ r=-t(B+2z)\), with \(B\ne0\). Taking \(V=s(3Bt+s)/(2B),\ U=-B-tV\) proves (2). For strict separation, let \(x=3a,\ w=1+3b\). The triple \((x,-w,-2w)\) has \(n=x^3-9w^3\) and auxiliary point \((-x,3w)\). These are infinitely many levels divisible by nine but not by twenty-seven, so **no** output of the split test can reach them. [Lean proof](Dec26SexticSplit.lean)
* The triple \((3,2,-1)\) has level \(34\). In each cyclic order the binary cubic \(3sf\) is anisotropic modulo 17. Every nonzero rational value therefore has 17-adic valuation divisible by three, by clearing denominators and repeatedly dividing both arguments by 17. But \(-3s\cdot34\) has valuation one. Swapping the first two coordinates negates \(r\), which is absorbed by \(V\mapsto -V\). Thus (2) fails in all six orderings. This is a statement about that triple only. [Lean general prime obstruction and example](Dec26SexticValuation.lean)
