# Two exact tests from a quartic

For integers \(n,s\) put \(C=s^3(4n-s^3)\). Given a triple with
\(x^3+y^3+z^3=n,\ s=x+y,\ d=x-y\), set \(H=sz,\ G=s^2d\). Then
\[
                            C=4H^3+3G^2.                          \tag{1}
\]

* At a **fixed nonzero pair sum** one can test a monic quartic with at most one positive root. Primitivity and a congruence recover the integral coordinates. Over the rationals this quartic describes tangencies on a Mordell curve.
* Allowing the **pair sum to vary**, one can instead look on the split cubic \(n=c_0^3+ab(a+b)\) with \(a+b=s\). The parameters and \(a,b,c_0\) may be rational. A single congruence gives integrality on the original surface. This test covers every represented integer, including zero and the repeated-coordinate cases.

[Lean equivalence for the first test](Dec26FlexTest.lean) · [Lean equivalence for the second](Dec26FlexTransfer.lean)

Both give reformulations of the full conjecture. We do not know how to meet the conditions of either test for every admissible integer.

## 1. The quartic at a fixed pair sum

For \(s\ne0\), seek integers \(l,a\), with
\[
 I=l^2-s^2a,\quad J=C-4l^3+12lI,\qquad
 f(V)=V^4-6IV^2+JV-3I^2 .
\]
The complete test is a positive integer root \(v\) satisfying
\[
        \gcd(v,6sJ)=1,\qquad l-v\equiv s(a+s)\pmod{2s}.          \tag{2}
\]
For the given \(s\), some such \(l,a,v\) exist if and only if there is an integral triple of this level with \(x+y=s\).

The four identities below explain the test. They are checked in [FlexCore](Dec26FlexCore.lean).
\[
\begin{aligned}
 Wf(V)-Vf(W)&=(V-W)\big[VW(V-W)^2+3(I-VW)^2\big],\\
 f(V)&=V(C-4(l-V)^3)-3(I+V^2-2lV)^2,\\
 f(l-sz)&=s^3\big[(l-sz)(4(n-z^3)-s^3)-3s(z^2-a)^2\big],\\
 f(v)=0&\implies v^2(J^2-64I^3)=(v^2-I)^3(v^2-9I).
\end{aligned}
\]
In particular \(f(V)/V\) is strictly increasing on positive real arguments. Lean checks the indicated algebraic identities and the integer uniqueness statement.

For necessity take \(v=q^2,\ l=v+sz,\ a=z^2-qd\). The third identity gives a root for every integer \(q\), and \(q=1\) always gives (2). Conversely, for a root as in (2), write
\[
 v\big[J+(v^2-6I)v\big]=3I^2 .
\]
The bracket is divisible by three, and after dividing by three the two factors are coprime. Thus \(v=q^2\) is a square, \(q\mid I\), and writing \(b=I/q+q^3\) gives
\[
                 I=q(b-q^3),\qquad J=3b^2-4q^6 .                 \tag{3}
\]
[Extraction of the square](Dec26FlexSquare.lean)

Now \(z=(l-v)/s\) is integral and \(z\equiv a+s\bmod2\).
As \(s^2(z^2-a)=I+v^2-2lv\), we have \(q\mid z^2-a\).
Set \(d=(z^2-a)/q\). As \(q\) is odd, \(d\equiv s\bmod2\).
The third identity gives the required level with \(x,y=(s\pm d)/2\).

### Origin in the tangent family

In the [primitive tangent construction](Dec26UnitTangent.md) consider a factor \(L\) of norm \(s\) dividing both the input \(D\) and output \(A\). Write \(E=D/L,\ F=\bar L B\). In the notation of that construction let \(u-Z=sk\), so \(A/L=E+kF\). Write \(3r=\ell(F)\), \(d_0=F_1-F_2,\ b_0=E_1-E_2\). The sum equation gives \(\ell(E)=s-3kr\). The move and polar equations give
\[
 3(d_0^2+3r^2)=4s(sk-3u),\qquad (s-3kr)r+b_0d_0=2u^2 .
\]
With \(z=u-sk,\ d=b_0+kd_0\), the substitution above with \(q=d_0/2\) has
\[
 l=-(8ks^2+9r^2)/12,\qquad a=s(2k^2s+3r)/6 .
\]
Both coefficients are independent of \(d_0\). This explains the appearance of the quartic. These formulas are rational and need not satisfy (2). The fixed-sum test allows general \(l,a\) and avoids this restriction. [Lean pencil calculation](Dec26FlexOrigin.lean)

## 2. Two curves and the same quartic

For (3) there is a triple intersection on \(3Y^2=4X^3-12IX+J\). Indeed
\[
                   4X^3-12IX+J=4(X-q^2)^3+3(2qX-b)^2.
\]
The point at \(X=q^2\) is a flex when the curve is smooth. At \(X=l\) we recover (1).

Now put \(\Delta=J^2-64 I^3\). On the Mordell cubic \(Y^2=X^3+\Delta\) mark the point \(P=(4I,J)\). We have
\[
 X^3+\Delta-(J+2v(X-4I))^2
       =(X-4I)\big((X-2(v^2-I))^2-4 f(v)\big).                  \tag{4}
\]
Thus a line of slope \(-2v\) through \(-P\) cuts out a double point in the residual quadratic exactly when \(f(v)=0\). For integral \(I,J\), even a rational such \(v\) must be integral. When the curve is smooth, the chord and tangent rule says the point of tangency doubles to \(P\). For (3) the tangency point is explicitly
\[
                     (-2qB,-3B^2),\qquad B=b-2q^3.
\]
[Lean proof of the residual double root criterion, integrality and coordinates](Dec26FlexMordell.lean). The group law interpretation is on paper. Condition (2) is still needed in the first test.

## 3. Varying the cube class

Now allow \(q\in\mathbb Q\) and put
\[
 B=2Hq+G,\quad I=q^4+qB,\quad J=8q^6+12q^3B+3B^2,\quad
 D=8q^3+9B .
\]
These are the data of (3) with \(b=B+2q^3\). The key identity is
\[
                            \Delta=B^3D.                           \tag{5}
\]
Thus a curve of the same form as in (4) can be chosen in different cube classes.

**The class of \(-n\).** Suppose \(n\) is a rational noncube, \(s\ne0,\ 9n-2s^3\ne0\). Then an output \((s,z,d)\) satisfying (1) belongs to the [free sextic image](Dec26SexticImage.md), using its sign convention \(-s\), exactly when some rational \(q\) gives \(\Delta=-nt^3,\ t\ne0\). In fact the auxiliary equation there is
\[
                    U^3+\frac zs UV^2-\frac{d}{3s}V^3=-n .
\]
It forces \(V\ne0\). With \(R=-3s/V,\ q=RU/2\), multiplication by \(R^3\) gives \(D=-nR^3\). Here \(B=0\) would make \(n\) a cube. Conversely, given \(\Delta=-nt^3\), use \(R=t/B\) and reverse the substitution.
[Lean equivalence](Dec26FlexClass.lean)

**The class of 1.** For \(HG(3H^3+2G^2)\ne0\), we can always make \(\Delta\) a nonzero rational cube with \(q\ne0\). Use the tangent at \((u,u)\), \(u=-G/H\), to the plane cubic
\[
                       Y^3=X^3+9HX+9G.
\]
For \(\mu=3H/u^2,\ L=\mu^2+3\mu+3\), the third intersection has
\[
         2q=u(\mu^2-3)/L,\qquad t=u(-2\mu^2-6\mu-3)/L.
\]
Thus \(D=t^3,\ B\ne0\). Indeed \(2q=u\) would imply \(\mu=-2\), while a zero of either numerator would make three a rational square. [Lean construction](Dec26FlexTangent.lean)

## 4. One congruence on a split cubic

Choose \(s\in\mathbb Z\setminus\{0\}\) and \(c,k,w\in\mathbb Q\) with
\(w(k+w)(2k-w)\ne0\). Define
\[
 \begin{aligned}
      F&=w^2+2kw+4k^2,\\
      D_-&=w^3-8k^3+6ck,\qquad D_+=(w+2k)F-2c(w+k).
 \end{aligned}
\]
The exact test is
\[
      \boxed{\quad 4c^3-D_-^2=s^3(4n-s^3),\qquad
                        D_++s^3\in2s^2\mathbb Z .\quad}           \tag{6}
\]
The first condition says \(n=c_0^3+ab(a+b)\) for \(c_0=c/s,\ a,b=(s\pm D_-/s^2)/2\). The second is an equality \(D_++s^3=2s^2x\) for an integer \(x\), even though the input is rational.

**Sufficiency.** Direct expansion gives
\[
             4c^3-D_-^2=4(c-F)^3+3D_+^2 .
\]
Put \(y=s-x,\ z=(c-F)/s\). Equation (6) gives \(D_+=s^2(x-y)\) and \(n=x^3+y^3+z^3\). Thus \(z^3\in\mathbb Z\), forcing \(z\in\mathbb Z\).

**Necessity.** For an ordered triple with \(sHG(3H^3+2G^2)\ne0\), take \(q,t\) from the class of 1 above. Set \(k=(q+t)/3,\ w=(2q-t)/3,\ c=H+F\). Now \(q=k+w,\ t=2k-w,\ B=-wF\). Then \(D_+=G\), giving (6). The same quartic has the roots \((k+w)^2\) and \(-3k^2\), with \(\Delta=(w(w^3-8k^3))^3\ne0\). [Lean identities and transfer](Dec26FlexSplit.lean)

The ordering condition loses no levels. For noncubes all pair sums are nonzero. Write \(T(x,y,z)=3z^3+2(x+y)(x-y)^2\), so \(3H^3+2G^2=s^3 T(x,y,z)\). Use
\[
 2(T(y,z,x)-T(x,y,z))=(x-z)((x+2y+z)^2+x^2+z^2).
\]
For distinct coordinates, try two different nonzero last entries. At most one fails. For a repeated entry \(x\ne0\) in \((x,y,x)\), \(T(x,y,x)=0\) would imply \(x\) even, then \(y\) even after dividing the equation by two. Descent rules this out. Replace \((x,x,x)\) by \((4x,-5x,4x)\) if necessary. For a cube \(u^3\) use \((u,1,-1)\) unless \(u=\pm1\), when \((u,2u,-2u)\) works. [Lean proof of the ordering](Dec26FlexOrder.lean)

For example take \(n=3450,\ s=2,\ c=328/9,\ k=1/3,\ w=6\). Here
\[
                F=364/9,\quad D_-=7792/27,\quad D_+=-192 .
\]
The rational input satisfies (6) and gives \((x,y,z)=(-23,25,-2)\). Its \(q=19/3\) illustrates why one should allow rational slopes in (6).

The two exact criteria impose different arithmetic on the auxiliary variables. In particular, the rational \(q\) constructed for (6) need not give integral \(l,a,v\) in (2).
