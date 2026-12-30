# A secant with a prescribed quadratic factor

Start with integers \(g,h,z\) satisfying
\[
               z^3=n+2g^3+3gh .
\]
Over a splitting field, two roots \(x,y\) with sum \(g\) and product
\(B=g^2+h\) have \(x^3+y^3+z^3=n\) and
\((x-y)^2=-3g^2-4h\). This pair need not be rational. The next line
has two intersections whose parameter discriminant is
\(-3(x-y)^2\). The third intersection has rational coordinates.
Write
\[
 Q=gh+3n,\qquad P=6gn-2h(2g^2+3h),\qquad
 W=h^2(2g^2+3h)-3gn(g^2+2h)-3n^2 .
\]
The [factorization and return theorem](Dec26GURotateSecant.lean) use
\[
 4W=12B^3-3z^6-Q^2,\qquad
\begin{aligned}
 &3z^6(s^3-4n)+s(Qs+P)^2+12(n-Bs)^3\\
 &\hspace{12mm}=4(s^2+gs-2g^2-3h)\bigl(3gn(n+z^3)-Ws\bigr).
\end{aligned}
\]
For \(z\ne0\), the left side vanishes on the surface in pair-sum
coordinates \(s=X+Y,\ l=X-Y,\ T=Z\) along the line
\[
            3z^3l=Qs+P,\qquad z^2T=n-Bs .
\]
An integer representation follows if there is an integer \(s\) with
\[
 Ws=3gn(n+z^3),\qquad z^2\mid n-Bs,\qquad
           6z^3\mid (Q-3z^3)s+P .
\]
The last condition ensures \(l\) and \(s\) have the same parity.
For \(n=-10,\ g=z=1,\ h=3\), the initial discriminant is \(-15\)
and the second discriminant is \(45\). The remaining root \(s=30\)
gives \((X,Y,T)=(-141,171,-130)\).

## A primitive family of returns

Take \(q^2+7qt-9t^2=-1\). Then \(g=z=q^2,\ h=3tq^3\) satisfy the
conditions at \(n=-q^5(q+9t)\). In detail put
\[
\begin{aligned}
 X&=q^4+6q^3t-31q^2t^2-36qt^3-81t^4,\\
 Y&=2q^4+21q^3t+31q^2t^2+36qt^3+81t^4,\\
 Z&=-q(q+9t)(2q^2+2qt+9t^2).
\end{aligned}
\]
The [Pell family](Dec26GURotatePell.lean) verifies the secant
equations and proves the polynomial identities, with \(f=q^2+7qt-9t^2\),
\[
\begin{aligned}
 X^3+Y^3+Z^3&=q^5(q+9t)f^3,\\
 (qt-q^2)X+(2q^2+26qt-9t^2)Y+(q^2+24qt)Z&=f^3 .
\end{aligned}
\]
In particular the three integer coordinates have no common factor
when \(f=-1\). For every \(M>0\) the equations
\[
 u^2-85v^2=1,\qquad (u,v)\equiv(1,0)\pmod M,\qquad
 q=u+11v,\qquad t=u+9v
\]
give unbounded positive targets \(q^5(q+9t)\equiv10\pmod M\) with
primitive triples \((-X,-Y,-Z)\). In this family the target varies.
The general divisibility conditions above are still required for
a prescribed level.


## A single divisibility on a Hesse cubic

For integers \(a,b,c,t,n\) with \(c\ne0,\ (a,b)=(2,b)=1\), assume
\[
                 b^3-2a^3-nc^3=9tabc.
\]
Working at level \(nc^3\), take \(g=a,\ z=b,\ h=3bct\).
Define
\[
\begin{aligned}
 H&=2a^2+9bct, & A&=an(nc^3+b^3),\\
 J&=3b^2t^2H-anc(a^2+6bct)-n^2c^4, & W&=3c^2J .
\end{aligned}
\]
The [primitive Hesse return](Dec26GURotateHesse.lean) at level \(n\)
requires only \(J\mid A\). Given any \(s\in\mathbf Z\) with \(Js=A\),
put
\[
 Z=\frac{nc^2-(a^2+3bct)s}{b^2},\qquad
 l=\frac{(abct+nc^3)s+2anc^2-2btH}{b^3}.
\]
Both quotients are integral since \(c^2J\equiv-2a^6\bmod b\) and
each numerator times \(J\) is divisible by its denominator.
The same hypotheses imply \(l\equiv s\bmod2\). Thus
\(((s+l)/2,(s-l)/2,Z)\) is an integral point at level \(n\).

This sufficient condition is restrictive. For \(9\mid n\), reduction
of the Hesse equation modulo \(9\) forces both \(a\) and \(b\)
to be divisible by \(3\), contradicting the coprimality hypothesis.
Even for other levels there is no known existence argument here.


### A restriction on the determinant

For the same primitive data the [divisibility bound](Dec26GURotateBound.lean)
is
\[
       J\mid A\quad\Longrightarrow\quad
       J\mid1152t^3(n-t^3)(27t^3-n).
\]
Thus the determinant has finitely many possibilities when \(n,t\)
are fixed, \(n\) is a noncube and \(t\ne0\).

To see this, put \(V=nc^3+b^3,\ M=a^2+4bct\). Then
\((nc^3,a)=(nc^3,b)=(bc,V)=1\), and
\[
     J\equiv nc^4(27t^3-n)\pmod a,\qquad
     aJ\equiv3b^5t^2\pmod n .
\]
Thus the ideals \((J,a),(J,n)\) contain \(27t^3-n,3t^2\), respectively.
The relation
\[
       4ac^2J=6b^4ct M-
                 (3bct M+a(3abct+2nc^3))V
\]
puts \(6tM\) in \((J,V)\). Now
\[
\begin{aligned}
 64b^3c^3(n-t^3)
   &=M\left[9a(a^3-8b^3)-(a^4-4a^2bct+16b^2c^2t^2)\right]\\
   &\quad+V(4a^3+32b^3).
\end{aligned}
\]
Hence \(384t(n-t^3)\in(J,V)\). Multiplying the three ideal memberships
gives the bound since \(J\mid anV\). This argument filters determinants,
without asserting that any of the remaining divisors is attained.
