# A product of elliptic curves with a moving third coordinate

Fix a nonzero rational noncube \(n\), and \(u\in\mathbb Q\). Write \(M=n-u^3\). Consider
\[
 \begin{aligned}
 p^3+q^3&=M,\\
 Y^2&=u^2 B^4-4n B^3+6nu B^2-4nu^2 B+n^2.                \tag{1}
 \end{aligned}
\]
From any two rational inputs put
\[
 \begin{aligned}
 U&=n-B^3, & H&=Y+uB^2-n,\\
 G&=2(Y^3-U^2p^3), & D&=G-3p^3 U H,\\
 F&=G-3Y^2 H,& Z&=B D+(u-B)G.
 \end{aligned}
\]
If \(D\ne0\), a point at level \(n\) is given by
\[
                x=p F/D,\quad y=q G/D,\quad z=Z/D.                         \tag{2}
\]
Indeed, even when neither input is required to satisfy its equation, the following identity holds with \(\Delta\) the left side minus the right side of the second equation.
\[
 4\bigl((pF)^3+(qG)^3+Z^3-nD^3\bigr)
 =G^2\bigl[4G(p^3+q^3-M)-9p^3 H\Delta\bigr].                 \tag{3}
\]
In particular it suffices to balance the two errors. At a rational input of the first curve with \(pq\ne0\), (2) is an affine combination in the ratio \(G/D\) of \((p,q,u)\) and \((Y^2/(p^2U),0,B)\). The latter point need not be on the cubic.

## The second elliptic curve

For \(B\ne0\) set
\[
  X=\frac{n(Y+n-2u^2B+uB^2)}{2B^2},\qquad
  V=\frac{2X(X-nu)}n B+nM+2u^2X .
\]
Direct substitution gives the Mordell equation
\[
                       V^2=4X^3+n^2 M^2 .
\]
Conversely, solve the second formula for \(B\), then the first for \(Y\) where the coefficients are nonzero. The inverse gives (1). This proves birationality without a Jacobian calculation. The cubic has rational points \((0,nM)\) and \((nu,n(n+u^3))\). On the quartic use \(B=0,u\), respectively \(Y=\pm n,\pm M\). At \(B=0,Y=-n\), the new third coordinate is
\[
        z=u\,\frac{n+p^3}{n-2p^3}.
\]
This usually differs from \(u\). At \(B=u,Y=-M\), the third coordinate stays \(u\).

## Origin by norm composition

Let \(\theta^3=n,\ K=\mathbb Q(\theta)\). Put \(R=a+b\theta+c\theta^2\) with
\[
 c=\frac{B-u}{Y},\quad b=Bc,\quad 2a-1=\frac{uB^2-n}{Y}
\]
when \(Y\ne0\). Equation (1) gives
\[
 a^2-a=nbc,\quad (2a-1)(b-uc)+nc^2-ub^2=0 .
\]
Thus \(L=3a\) is both the trace and the second elementary symmetric function of \(R\), and \(R^3=A+LR(R-1)\), where \(A=N(R)\). Write
\[
       R^3=K_0+t(\theta^2+u\theta+u^2),
       \qquad t=L\bigl(b^2+(2a-1)c\bigr).
\]
For \(d=q^3-K_0 p^3\) one obtains
\[
 \begin{aligned}
  x&=p\frac{(1-L)q^3-Ap^3}{d}, &
  y&=q\frac{q^3+(L-A)p^3}{d}, &
  z&=u+\frac{t M p^3}d .
 \end{aligned}
\]
In fact \(1+A-L=M U^2/Y^3,\ d=M D/(2Y^3)\). These formulas arise by composing
\[
 \theta-z=\frac{(\theta-u)(q^3-p^3R^3)}{d},\qquad
 x+\omega y=(p+\omega q)\frac{N(q-\omega^2 pR)}{d},
\]
with the norm on \(K\) extended to \(\mathbb Q(\omega)\). The equality \(x+y=(p+q)N(q-pR)/d\) gives the final factor. This explains the simultaneous use of the two curves in (1).

No integral output for arbitrary admissible \(n\) follows yet. Rationality and divisibility of the three output numerators are separate issues.

## Making the second equation rational when the level varies

A useful alternative form of the second equation is
\[
             Y^2+3(n-u B^2)^2=4(n-B^3)(n-u^2 B).
\]
Let \(v=B-u\) and take \(M\) as given while \(n=M+u^3\) varies. Then the quartic turns into a conic,
\[
         Y^2=M^2-4Mv^3-6Muv^2+u^2(v^4-4Mv).
\]
Intersecting with \(Y=M-v^3+(2r+v^2)(u+v)\) gives, away from degeneracies,
\[
 \begin{split}
 T&=r^2+r v^2+M v,\\
 B&=\frac{(v^3-M)r}{T},\qquad u=B-v,\qquad
 Y=\frac{(v^3-M)(r^2-Mv)}{T},\\
 n&=\frac{(M-v^3)(r^3-M^2)(r^3-Mv^3)}{T^3}.
 \end{split}
\]
This yields a factorization of the level modulo rational cubes, with the remaining initial condition \(M=p^3+q^3\). Replacing \(r\) by \(Mv/r\) preserves \(B,u,n\) and negates \(Y\) where defined.

## A restriction for cancelling the input denominator

Let \(n,u\) be integers with \(p=P/k,\ q=Q/k,\ k>0,\ \gcd(P,Q,k)=1\). Put \(B=b/c,\ Y=y_0/c^2\) with integers \(b,c,y_0\) and \(\gcd(b,c)=1\), which is possible by the monic equation for \(Y\). Set \(U_0=nc^3-b^3,\ H_0=y_0+ub^2-nc^2\). The common denominator and second coordinate become
\[
 G_0=2(y_0^3 k^3-U_0^2P^3),\qquad D_0=G_0-3P^3 U_0 cH_0,\qquad y=\frac{QG_0}{kD_0}.
\]
The first equation gives \(\gcd(P,k)=\gcd(Q,k)=1\). Thus \(y\) integral forces \(k\mid 2 U_0^2\). If a prime \(\ell\mid k\) is coprime to \(6nM\), it follows that \(c\) is a unit modulo \(\ell\) and \(B^3=n\bmod\ell\). Then \(n-u B^2=B^2(B-u)\ne0\bmod\ell\). The alternative form of the second equation shows \(-3\) is a square there. Thus \(\ell\equiv1\bmod3\).

For such a prime let \(v=v_\ell(U_0)\), \(d=v_\ell(k)\). Now \(y_0,H_0\) are units, as is \(2 U_0+3cH_0\). If \(v\ge3d\) then \(v_\ell(G_0)=3d\le v_\ell(D_0)\), contradicting integrality of \(y\). Otherwise \(v_\ell(D_0)=v\). The requirement \(v_\ell(G_0)\ge d+v\) is then equivalent to \(d\le v\le2d\), by comparing \(3d\) and \(2v\) and including their equality case. This gives a precise condition for the cancellation at the original denominator prime. The new primes from \(D_0\) remain uncontrolled.

## An instance of denominator clearance

At \(B=0,\ Y=-n\), the formula specializes to
\[
       \left(p\frac{p^3-2n}{n-2p^3},\
             q\frac{n+p^3}{n-2p^3},\
             u\frac{n+p^3}{n-2p^3}\right).
\]
For \(n=13357,\ (p,q,u)=(19,37/2,11/2)\) it gives \((1045,-1036,-308)\). Here the second and third inputs have a common denominator two, and their ratio stays fixed. This case lies outside the preceding restriction on integral \(u\).

## A second conic and a symmetric factorization

For fixed \(n,B\), vary \(u\). With \(U=n-B^3\), the second curve in (1) now reads
\[
 Y^2=U^2-2B^2 U(u-B)+B(B^3-4n)(u-B)^2.
\]
Take the line \(Y=U+(2r-B^2)(u-B)\). The second intersection and its initial level are
\[
 T=r^2-B^2r+Bn,\qquad
 u=B-\frac{Ur}{T},\qquad Y=U\frac{Bn-r^2}{T},\qquad
 n-u^3=U\frac{(r^3+n^2)(r^3+B^3 n)}{T^3}.
\]
The two cubic factors differ by \(nU\). Thus their product times \(U\) would immediately give a sum of two rational cubes up to a *factor \(n\)* by the identity \(AB(A-B)=(\text{sum of two rational cubes})\). This factor matters at a noncube level.

Equivalently write \(n=abc\) with \(a=B,\ b=-n/r,\ c=-r/B\), taking nonzero parameters. Put
\[
 s=a+b+c,\quad \sigma=ab+bc+ca,\quad
 A=a^2-bc,\quad A'=b^2-ca,\quad A''=c^2-ab.
\]
Then
\[
 u=\sigma/s,\qquad Y=-aA(b-c)/s,\qquad
 (n-u^3)s^3=A A' A''.
\]
For any rational \(P,Q\) with \(P^3+Q^3=A A' A''\), the inputs \(p=P/s,\ q=Q/s\) give the following map after cancellation.
\[
 \begin{split}
 g&=aA(c-b)^3-P^3,\qquad d=s g+3cP^3,\qquad
 f=g-3acA(c-b)^2,\\
 x&=P f/d,\qquad y=Q g/d,\qquad z=a-A g/d .
 \end{split}
\]
The symmetric form admits all six orderings of \(a,b,c\). A sufficient condition on the factors for constructing \(P,Q\) is
\[
                 A v^3+A' w^3+A'' t^3=0,\qquad vwt\ne0.
\]
Indeed \(E=A v^3,\ F=-A' w^3\) give \(EF(E-F)=A A' A''(vwt)^3\). The identity
\[
 \begin{aligned}
 P_0&=E^3+F^3+3E^2 F-6EF^2,\qquad
 Q_0=-E^3-F^3+6E^2F-3EF^2,\\
 P_0^3+Q_0^3&=EF(E-F)\bigl(3(E^2-EF+F^2)\bigr)^3
 \end{aligned}
\]
then supplies \(P,Q\) after division. As an equation in \(a,b,c\) the sufficient condition is a conic through \((1,1,1)\). Its coefficients obey \(bA+cA'+aA''=cA+aA'+bA''=0\), so another way to impose it is to require \(v^3,w^3,t^3\) to be the three cyclic values of \(\lambda b+\mu c\). Both \(abc=n\) and the denominators of the resulting point still have to be controlled.

[The product identity and the integral example](Dec26GUMap.lean) are checked in Lean, as are [the Mordell transformation in both directions and the fixed-\(B\) conic](Dec26GUMapCurve.lean).

## A unimodular specialization

The symmetric denominator has an important second form. For the \(f,g\) above,
\[
        d=(a-c)g+(b-c)f,\qquad
        z d=c(b-a)g+a(b-c)f.
\]
In particular the reduced denominator after dividing \(f,g\) by their common divisor can be one. Take
\[
       (a,b,c)=(38,36,33),\quad (P,Q)=(-152,80).
\]
The source at \(n=45144\) is \((-152,80,3810)/107\). In lowest terms \(f:g=-557:334\), and \(5\cdot334+3(-557)=-1\). The output is the integral triple \((-84664,-26720,85542)\).

As a smaller example, at \(n=90\) take \((a,b,c)=(6,5,3),\ (P,Q)=(-14,-7)\). The source is \((-1,-1/2,9/2)\), and \(f:g=-50:31\). The reduced denominator \(-7\) cancels to give \((-100,31,99)\). All three factors \(a,b,c\) are distinct in both examples.

[The symmetric identity](Dec26GUSymmetricMap.lean) includes a second useful error formula. For arbitrary \(v,w\), put
\(d=(a-c)w+(b-c)v,\ Z=c(b-a)w+a(b-c)v\).
Then
\[
 (Pv)^3+(Qw)^3+Z^3-abc\,d^3
 =(P^3+Q^3-AA'A'')w^3+(v^2+vw+w^2)(fw-gv).
\]
Here \(f,g\) are the functions of \(P\) above. A diagonal form of the same expression is
\[
 abc\,d^3-Z^3=A\left(ac(b-c)^2(v+w)^3-ab(b-c)^2v^3+bc(a-b)(a-c)w^3\right).
\]
