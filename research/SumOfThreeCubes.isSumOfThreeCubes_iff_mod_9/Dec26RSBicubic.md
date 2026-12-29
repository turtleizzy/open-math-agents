# Exact denominator removal on a bicubic family

Write \(F(x,y,z)=x^3+y^3+z^3\). On a family of rational three-cube representations there is an explicit conversion
\[
    F(u,v,w)=n d^3 \longmapsto F(x,y,z)=n
\]
in integers. It uses the signed source triple and denominator alone. The procedure recognizes its inputs by a gcd, one integer square root, linear and polynomial equalities and divisibilities. The nominated first numerator is coprime to the total input denominator, which can grow on the scale of the level itself. Even the three residues \(x,y,z\) all equal to \(1\) or all equal to \(-1\bmod3\) occur. Both triples can be required primitive.

For **every** positive denominator prime to three this gives at least one example, with varying level. The [prime levels theorem](Dec26RSBicubicPrimes.md) gives a stronger simultaneous result for levels \(n=3\ell\) with \(\ell\) prime. One can prescribe the prime and denominator in independent reduced progressions with denominator congruent to \(\pm1\bmod9\), and avoid any pair of proper algebraic subsets of the two direction planes.

These are varying levels. No argument here produces a convertible input for each fixed admissible integer. The search came from the kernel column \(f=(1,A/B,A/B)\) of the [degree-three parametrization](Dec26RSParam.md). The following proof needs only polynomial identities.

## Two triples with the same level

For arbitrary integers \(A,B,p,q\), define
\[
\begin{aligned}
 H&=p^2-pq+q^2,\quad L=qA-pB,\quad C=qA+(q-p)B,\\
 T&=3 A^3 L+3 A^2 B C-B^3(p-q)(2A+B),\qquad d=AB^2,\\
 (U,V,W)&=(-T,T-3A^3L,T-B^3 C),\\
 N&=9 p q\big(A^3 q+AB(A+B)(q-p)\big)
          +B^3(p^3-6p^2 q+3p q^2+q^3).
\end{aligned}
\]
Then \(F(U,V,W)=d^3 N\). Further impose
\[
            A=r(p-q)+s q,\qquad B=r q-s p.                    \tag{1}
\]
When \(H\ne0\) this is the Eisenstein divisibility
\(\overline{p+q\omega}\mid A-B\omega\), with \(\omega^2+\omega+1=0\). The quotient is \(r+s\omega\), so
\[
              r=(pA+qB)/H,\qquad s=C/H .
\]
Set
\[
\begin{aligned}
 X&=r(q^2-p^2)+s q(2p-q),\\
 Y&=s p(2q-p)+r q(q-2p),\\
 Z&=A(p+q).
\end{aligned}
\]
Equivalently \(X+\omega Y=-(r+s\omega)(p+q\omega)^2\). Then \(X+Z=3s p q\) and \(F(X,Y,Z)=N\). These identities follow by expansion. [Lean certificates](Dec26RSBicubic.lean)

## Exact contents

Assume
\[
 AB\ne0,\quad (p,q)=(A,B)=(A,p-q)=(B,3q)=1,\qquad 3\mid p+q.          \tag{2}
\]
Both triples are divisible by three. Indeed \(C=sH\) and \(2A+B=(2r-s)(p+q)+3(s-r)q\) vanish modulo three. For the target use \(X+Z=3s p q\) and
\[
             Y=3(r q^2-s p^2)+2(s p-r q)(p+q).
\]
Define
\[
     (u,v,w)=(U,V,W)/3,\qquad (x,y,z)=(X,Y,Z)/3,\qquad n=N/27.
\]
Then \(n\) is integral and
\[
       F(u,v,w)=d^3 F(x,y,z)=d^3 n .
\]
In fact both divided triples are primitive and \((u,d)=1\).

* Modulo \(A\) one has \(U\equiv(p-q) B^4\), and modulo \(B\) one has \(U\equiv-3qA^4\). Thus every common divisor \(g\) of \(U,V,W\) is prime to \(AB\). From the two sums with \(U\), it divides \(3 L,C\), hence also \(3q,3p\). So \(g\mid3\).
* A common divisor \(g\) of \(X,Y,Z\) divides \(H^2\), by the determinant of the linear forms \(X,Y\) in \(r,s\) and \((r,s)=1\). Therefore \((g,p q)=1\). Also \((H,A)=1\) since \(qB=rH-pA\) and \((H,q)=(A,B)=1\). From \(Z\) and \(X+Z\) it follows that \(g\mid p+q\) and \(g\mid3s\). The displayed expression for \(Y\) now gives \(g\mid3r\), hence \(g\mid3\).

[Source content](Dec26RSBicubic.lean) · [Target content](Dec26RSBicubicContent.lean) · [Simultaneous normalization](Dec26RSBicubicNormal.lean)

## The hard residues and the inverse test

In addition to (2) take
\[
             p\equiv5q\pmod9,\qquad r\equiv s\pmod3.                  \tag{3}
\]
Then \(3\nmid sq\) and \(X,Y,Z\equiv3s q^2\pmod9\), by substitution. In particular \(n\equiv3s^3\pmod9\). We have
\[
 A-B=(r-s)(p-2q)+s(2p-q)\equiv0\pmod9,\quad
 d\equiv B^3\equiv-(sq)^3\pmod9 .
\]
The residue of \(d\) is linked to that of \(n\) if \(q\equiv1\pmod3\). Negating \(p,q,r,s\) simultaneously reverses the signs of both triples and of \(n\), leaving \(d\) unchanged.

Here is a recognition procedure on \((u,v,w;d)\), \(d\ne0\), for the chart (1)–(3). Failed divisions or tests reject the input.
1. Set \(A=\operatorname{sgn}(d)\gcd(|d|,u+v)\). Require \(d/A\) a square, and choose its signed square root \(B\equiv A\bmod9\) with \(3\nmid B\).
2. Set \(L=-(u+v)/A^3,\ C=-3(u+w)/B^3\), then \(q=(C-L)/B,\ p=(qA-L)/B\). Obtain \(r,s\) by the equations following (1). Require all the parameters integral, \(H\ne0\), and check (1)–(3).
3. Require
\[
 B^3(2A+B)(u+v)+3 A^2 B^2 v+
              3 A^2(A^2+AB+B^2)(u+w)=0.                              \tag{4}
\]
Return the target triple above.

For necessity use \(u+v=-A^3 L\) and \((B,L)=1\), so the first gcd really is \(|A|\). The sign of \(B\) is unique by its residue. Equation (4) follows by expansion. Conversely the two prescribed sums and (4) determine all three inputs uniquely since \(AB\ne0\). They also hold for the normalized source constructed from the recovered parameters, proving exact reconstruction. [Lean certificates](Dec26RSBicubicRecover.lean)

For example \((p,q,r,s)=(5,1,1,1)\) gives \(A=5,\ B=-4,\ d=80\). The primitive numerator \((-1537,-1588,1985)\) at scale \(80\) becomes \((-5,-8,10)\), both of level \(363\).

## Every denominator prime to three

Given any positive \(D\) prime to three choose \(d=\pm D\equiv1\bmod3\). Take \(p=d,\ q=d+1,\ r=s=1\). This makes \(A=d,\ B=1\) and (2) holds. The target is
\[
          (x,y,z)=\big(d(d+2),2d+1,d(2d+1)\big)/3 .
\]
If \(d\equiv1\bmod9\), then (3) also holds and the level is \(3\bmod9\). All these constructions allow simultaneous sign reversal of the two triples. [Lean certificates](Dec26RSBicubicHard.lean)
