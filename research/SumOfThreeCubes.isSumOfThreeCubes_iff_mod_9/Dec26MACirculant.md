# A circulant plane return with a free quadratic discriminant

The exact statements below are Lean checked where linked. The return is sufficient for an integral solution at a prescribed level. Neither a matching normal nor a Hesse incidence is known at every admissible level.

## Allowing nonsplit quadratic factors

Write
\[
 N(a,e,s)=a^3+e^3+s^3-3aes,\qquad
 D=a^2-es,\quad E=e^2-as,\quad J=s^2-ae.
\]
Suppose
\[
         N(a,e,s)=t^3,\qquad N(r,a,t)-e^3=n.                 \tag{1}
\]
Set
\[
         L=sJ+a(D-tr),\qquad M=aE+str,\qquad R=Dr-at^2.
\]
Then [Lean proves](Dec26MACirculantReturn.lean)
\[
 L^3+M^3+R^3=J^3 n,\qquad
 aL+eM+tR=0,\qquad sL+aM=J^2,\qquad eL+sM=J(tr-D).
\]
Over integers, \(J\ne0\) and \(J\mid L,R\) imply \(J\mid M\), so \((L,M,R)/J\) is an integral solution. When \(\gcd(a,J)=1\) it suffices to test \(J\mid L\). At \(a=4,e=2,s=t=3\), for example, \(J=1\) and
\[
 (43-12r)^3+(9r-32)^3+(10r-36)^3=r^3-36r+83.
\]
This includes both residue classes of exact valuation one at 3 as \(r\) varies over the integers and the normal is also allowed to change sign. In particular \(r=4\) gives level \(3\).

The [reciprocal factorization](Dec26MAFourth.md) fixes \(s=b+c,\ ae=bc\), with \((a^3+b^3)(a^3+c^3)=(at)^3\). This implies the first equation in (1) when \(a\ne0\). Its algebraic restriction is seen in the discriminant of the cubic in \(r\),
\[
  -27\big((a^3+t^3-e^3)^2-4(at)^3\big)
                 =-27(s^2-4ae)J^2 .
\]
Here the cubic means the left side of the second equation before subtracting \(n\). We allow \(s^2-4ae\) to be an arbitrary square class, including negative ones. It is \(-23\) in the example above.

## The Hesse incidence

Given \(X,Y,Z,p,q\) in a field with \(X^3+Y^3\ne0\), [Lean proves](Dec26MACirculant.lean)
\[
       p^3+q^3+3Zpq=X^3+Y^3+Z^3                               \tag{2}
\]
if and only if there exist \(a,e,s,t\) in the same field with
\[
 t\ne0,\quad N(a,e,s)=t^3,\quad
 aX+eY+tZ=0,\quad sX+aY=tp,\quad eX+sY=tq .
\]
For the inverse use
\[
 a=Y^2p-XYq-X^2Z,\quad e=-XYp+X^2q-Y^2Z,\quad
 s=X^2p+Y^2q+XYZ,\quad t=X^3+Y^3 .
\]
The incidence follows by taking the product in the circulant algebra and using \(N(p,q,-Z)=p^3+q^3+3Zpq-Z^3\). Equation (2) is an extra elliptic curve condition on a triple. In particular, simply knowing the value of the right side does not supply a plane.

A point from (1) with \(tJ\ne0\) uses \(p=J/t,\ q=(tr-D)/t\). In integers the [content calculation](Dec26MACirculantContent.lean) gives a useful sieve. Provided \(J\ne0\), if both tests \(J\mid L,R\) hold, then
\[
                    (J/\gcd(a,s))^2\mid nt^3.
\]
Indeed \(J\mid M\) as well, so \(J\) divides both \(a(tr-D)\) and \(s(tr-D)\). In (2) after multiplication by \(t^3\), every term on the left contains at least two factors from \(J,tr-D\).

For a full binary form on a fixed plane replace (1) by \(N(r,\ell a,\ell t)-(\ell e)^3=n\) and take
\[
 X=s\ell+a(D\ell-tr)/J,\quad
 Y=-e\ell-s(D\ell-tr)/J,\quad
 Z=(Dr-at^2\ell)/J .
\]
These formulas on paper follow by homogeneity. Conversely any point on the plane with \(tJ\ne0\) gives \(\ell=(sX+aY)/J\) and \(r=(eX+sY+D\ell)/t\). The two parameters need only be rational in the converse.

## Parametrizing all normals

Let \(i=a-s,\ j=s-e,\ Q=i^2+ij+j^2,\ H=a+e+s\). Then \(N=HQ\) and \(3J=Q-(i-j)H\). The [polynomial parametrization](Dec26MACirculantPlanes.lean)
\[
  (a,e,s,t)_\mathrm{new}=
  \big(t^3+(2i+j)Q,\ t^3-(i+2j)Q,\ t^3-(i-j)Q,\ 3tQ\big)
\]
satisfies the first equation in (1) and has \(J_\mathrm{new}=3Q(Q^2-(i-j)t^3)\). Given a rational normal with \(t\ne0\), using its \(i,j,t\) returns that normal multiplied by \(3Q\ne0\).

When \(i=j=u\) and \(t=3uh\), take \(s=3uh^3,\ a=s+u,\ e=s-u\). Then \(J=u^2\) and \(r=3uh^2+k\) gives
\[
                  n=k^3+u(3hk-u)(3hk-2u),
\]
the [mixed terminal expression](mixed_terminal_global_rational_bounds.md). Thus (1) permits one more independent parameter while keeping the two linear tests.

## The 3-adic denominator

Let \(X,Y,Z,m,P,Q,t\) be integers with \(3\nmid m\) and
\[
    X^3+Y^3+Z^3=3m,\qquad P^3+Q^3+3ZPQt=3mt^3,
    \qquad 3\nmid\gcd(P,Q,t).
\]
Then [the residue calculation](Dec26MACirculantPole.lean) gives
\(Z\equiv m\bmod3,\ 3\mid t,\ 3\mid P+Q,\ 3\nmid PQ\).
More precisely [the exact order calculation](Dec26MACirculantOrder.lean) gives integers \(A,B\) prime to 3 with
\[
                    3A(P+Q-Zt)=t^3 B.
\]
Thus \(v_3(P+Q-Zt)=3v_3(t)-1\) for \(t\ne0\). In fact for \(h=(P+Q)/3,\ C=3h^2-PQ,\ U=mt^2-ZPQ\) one has
\((P+Q)C=tU\); take \(A=PQ C^3,\ B=U^3-3m C^3\).

One consequence on paper concerns \(u=(a+e+s)/t=t^2/Q\) in the notation for normals. Adding the three plane equations gives
\(p+q-Z=u(X+Y)\). Since \(3\nmid X+Y\), the valuation of \(u\) is a **positive odd integer**. In particular the choices \(u=1\) or \(p=-q\) are impossible at these levels. The first candidate \(u=3\) gives a split quadric. Write \(d=X+Y,\ b=X-Y,\ S=d+Z\). In general (2) becomes
\[
     d^2+3b^2=u\big((ud+3Z)^2+3(p-q)^2\big)
\]
when \(d\ne0\). For \(u=3\) this says \(W^2+27 S^2=d^2+3b^2\) with \(W=3(p-q)\) automatically integral. Such a quadric point in addition to the level equation gives back a rational Hesse incidence by taking \(p+q=Z+3d\). The additional square condition remains restrictive.
