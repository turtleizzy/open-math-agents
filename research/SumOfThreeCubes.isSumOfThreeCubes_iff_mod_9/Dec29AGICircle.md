# Degree-six maps from a twice-punctured diagonal cubic

Let \(F_n\) be the affine surface \(X^3+Y^3+Z^3=n\).
Let \(E_D\) be the smooth projective completion of \(a_0^3+b_0^3=D\)
for \(D\in\mathbf Q^\times\). Remove its two nonrational points at infinity,
keeping the rational flex \(O=(1:-1:0)\). Call the resulting curve \(U_D\).
The degree of a nonconstant map \(U_D\to F_n\) means the total degree
of the pole divisor, using the largest pole order among its three
coordinates at each point. Work over \(\mathbf Q\).

**Theorem.** Fix \(n\in\mathbf Q^\times\) outside \(2\mathbf Q^{\times 3}\).

1. Every degree-six map \(U_D\to F_n\) belongs, up to coordinate
   permutation and rational rescaling of the source, to the explicit
   family below. It requires a rational two-cube expression
   \(n=l^3+m^3\) with \(lm\ne0\). Conversely every such pair gives a map.
   Its source has \(D=l^6+l^3m^3+m^6\).
2. For integral \(n\), the union of the integral images of rational
   points over **all** these maps and all \(D\) is finite and effectively
   enumerable. There are \(O(|n|^2)\) candidates in the algorithm below,
   with absolute coordinate sizes \(O(|n|^3)\). If \(3\parallel n\)
   there are no such integral images.

The exponents in the size bounds are upper bounds. No height theorem
or result on Mordell–Weil groups is used for the enumeration.
The prescribed punctures and degree are essential hypotheses. This
does not settle integral solubility of \(F_n\).

The [SymPy script](Dec29AGICircle.py) reproduces the eliminations and
polynomial checks using exact arithmetic. The Lean files
[Circle](Dec29AGICircle.lean) and [CircleBound](Dec29AGICircleBound.lean)
verify the arithmetic identities, denominator result and obstruction
detailed in §§4–5. The geometric classification and the size estimates
are paper arguments.

## 1. Coordinates and formula

Write \(K=\mathbf Q(\omega)\), \(\omega^2+\omega+1=0\),
\(j=1+2\omega\), with the bar denoting conjugation. Put
\[
 s=a_0+b_0,\quad r=s(a_0-b_0),\quad 3r^2=s(4D-s^3),\quad
 u=(s^2+jr)/2,\quad \xi=u/\bar u=(s^3-2D+jsr)/(2D).
\]
Thus \(u\bar u=Ds\), \(u^2=D s\xi\),
\(u^3=D^2\xi(\xi+1)\), \(\bar\xi=1/\xi\). At \(O\) these formulas
extend with \(s=r=u=0,\ \xi=-1\).
Call the puncture where \(u\) has a pole \(R\), the other \(S\).
Indeed \(s\) has simple poles at both, the leading terms of \(s^2\)
and \(jr\) agree at one and are opposite at the other, and the norm
identity gives the zero of \(u\) at \(S\). Thus the pole divisors of
\(u,\bar u,\xi\) are \(2R,2S,3R\), respectively.

On the target use
\[
 P=-\omega(X+\omega Y)=\tfrac12(X+Y+j(Y-X)),\qquad Q=\bar P.
\]
Then \(P+Q=X+Y,\ PQ=X^2-XY+Y^2,\ PQ(P+Q)=X^3+Y^3\).

For \(l,m\in\mathbf Q\), \(lm(l+m)\ne0\), put
\[
 d=l^3-\omega m^3,\quad D=d\bar d,\quad \tau=j l m(l+m),
 \qquad \eta=(d/\bar d)\xi,\quad v=u/\bar d.
\]
Here \(v^3=\eta(d+\bar d\eta)\), \(\bar v=v/\eta\).
Define
\[
 \alpha=(\bar\omega l+m)d,\quad
 \gamma=-(\omega l+m)(l-\bar\omega m)^3,\quad
 \kappa=(\omega l+m)(l-\bar\omega m)^2.
\]
The family is
\[
 P=(\alpha+\gamma\eta)/\tau,\qquad
 Q=-(\bar\alpha+\bar\gamma/\eta)/\tau,\qquad
 Z=(\kappa-\bar\kappa/\eta)v/\tau.                 \tag{1}
\]
It has degree six since \(\gamma\ne0\), and \(Z\) is rational over
\(\mathbf Q\) by conjugation. For \(B=\alpha+\gamma\eta\),
\(C=\bar\alpha\eta+\bar\gamma\), direct multiplication gives
\[
 -BC(B\eta-C)+(\kappa\eta-\bar\kappa)^3(d+\bar d\eta)
       =\tau^3(l^3+m^3)\eta^2.
\]
This proves the surface equation. It exhibits the triple contact of
the circle \(|P-\alpha/\tau|=|\gamma/\tau|\) with the two-cube level
at \(\eta=\bar\kappa/\kappa\), where \(P=-\omega(l+\omega m)\).
The contact can degenerate to higher order.

## 2. Restricting the source functions

First the boundary cubic \(X^3+Y^3+Z^3=0\) has only the nine flexes
over \(K\). Over \(\mathbf Q\) it has only the three rational flexes by
[Fermat's theorem for exponent three](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/FLT/Three.html),
applied after clearing denominators and taking signs. Suppose there
is a \(K\)-point \((x:y:1)\) with both coordinates nonzero. By twisting
\(y\) by a cube root of unity we can make it nonrational. For each
nonrational \(\omega^i x\), join \((\omega^i x:y:1)\) to its conjugate.
The residual intersection is rational, hence a flex. It cannot be
either of the two flexes with last coordinate nonzero, since that
would force one coordinate rational. Thus \(\omega^i x+y\) is rational.
At least two of the three \(\omega^i x\) are nonrational. Their
difference is rational, making the third a nonzero purely imaginary
number since the ratio of the difference to the third is \(\pm j\).
All three sums are therefore rational, contrary to \(y\notin\mathbf Q\).

For a degree-six map each puncture has order three. If both limiting
points are the same rational flex, permute so their \(Z\)-coordinate
vanishes. Then \(Z\) has order at most two there, while \(X,Y\)
have order three with opposite leading coefficients. Since
\((X+Y)(X^2-XY+Y^2)=n-Z^3\), \(X+Y=c\) is constant, necessarily
nonzero. We obtain
\[
               3c(X-Y)^2=4n-c^3-4Z^3.
\]
The cubic on the right has distinct roots by the hypothesis on \(n\).
The map to this elliptic curve has degree two since the ordinate has
a triple pole at infinity and its pullback has total pole order six.
It identifies \(R,S\). A [morphism between elliptic curves is a
translation of a homomorphism](https://www.hyperelliptic.org/tanja/conf/summerschool08/slides/Maps.pdf#page=10).
The difference \(R-S\) has exact order three, by the ratio of their
flex tangent lines, so cannot be in the kernel of a degree-two map.

The two images must therefore be distinct conjugate nonrational flexes.
Permuting \(X,Y,Z\), take \(P\) of order three at \(R\), \(Q\) of order
three at \(S\), and \(Z\) of order at most two at both. At \(S\),
\(Q(P+Q)\) has order six, so \(P=(n-Z^3)/(Q(P+Q))\) is regular.
The conjugate holds at \(R\). Riemann–Roch gives bases \(1,u,\xi\)
for poles bounded by \(3R\), and \(1,s,u,\bar u\) for \(2R+2S\),
using their indicated orders for independence. Consequently
\[
 P=a+b u+c\xi,\qquad Q=A+B u/\xi+C/\xi,\qquad
 Z=g+h s+k u+K' u/\xi,                              \tag{2}
\]
where \(A,B,C,K'\) are the conjugates of \(a,b,c,k\in K\),
\(c\ne0\), and \(g,h\in\mathbf Q\).

Reduce \(PQ(P+Q)+Z^3-n\) with \(s=u^2/(D\xi)\) and
\(u^3=D^2\xi(\xi+1)\), and denote the coefficient of \(u^i\xi^j\)
by \(R_{ij}\). All vanish since the cubic defining \(u\) is
irreducible over \(K(\xi)\) by its valuation at \(\xi=0\).
The three highest equations are
\[
 \begin{aligned}
 0&=A c^2+D^2 k^3,\\
 0&=2A b c+B c^2+3D h k^2,\\
 0&=A b^2+2B b c+3g k^2+3 h^2 k.
 \end{aligned}                                      \tag{3}
\]
If \(k=0\), then \(a=b=0\), and the remaining equations give
\(C c^2=-Dh^3,\ g^2h=0,\ n=2Dh^3\). Hence \(c=C,\ n=-2c^3\),
excluded.

## 3. Elimination and completeness

Take \(k\ne0\). Temporarily normalize \(D=1\) by replacing
\(u,s\) by \(u/D^{2/3},s/D^{1/3}\) using real cube roots and
multiplying the corresponding coefficients by \(D^{2/3},D^{1/3}\).
Conjugation still applies. In these normalized coordinates set
\[
 p=k/c,\quad q=\bar p,\quad x=p^2q,\quad y=pq^2,\quad L=1-4xy.
\]
In particular \(x,y\in K\) even when \(p,q\notin K\).
Equations (3) and their conjugates give
\[
 A=-cp^3,\quad B=2p^3 b-3hp^2,\quad
 3g c p^2=p^3 b^2-2B b-3h^2p.
\]

If \(h=0\) and \(b\ne0\), the linear equations give \(4xy=1\).
The coefficient \(R_{2,-1}\) reduces to \(6K'gk=0\), since
\(2ABb+B^2c=2Bab+C b^2=0\). This contradicts \(g c=-p b^2\).
Thus \(h=0\) forces \(b=g=0\).

We next exclude \(h\ne0\).

* For \(L=0\), consistency gives \(x=y=-1/2\). In the original
  coordinates \(xy=D^4|k/c|^6\), so \(D\) is twice a rational cube.
  Use rational rescaling to take \(D=2\). In these coordinates
  \(k=-c/2,\ A=c/2,\ B=-b-3h/2,\ cg=2(b+h)^2\).
  If \(g=0\) then \(b=-h\), contradicting its conjugate equation.
  Otherwise scale the target to \(g=1\). With \(z=b+h\),
  \(\bar z=-b-h/2\), the coefficient \(R_{0,1}\) gives
  \(z^4+8z+6\bar z=0\), \(z\ne0\).
  At the inert prime 2 of \(K\), the valuations of these three
  terms are \(4v,3+v,1+v\) for \(v=\operatorname{ord}_2 z\in\mathbf Z\).
  The minimum is unique, impossible.
* For \(L\ne0\), still normalized to \(D=1\), one has
  \[
     b/h=-3q^2(1+2x)/L=:b_0,\qquad
     gc/h^2=-(2xy+3y+1)^2/(pL^2)=:M.
  \]
  If \(g=0\), then \(x=y=-1\), since the root \(-1/2\) has \(L=0\).
  Thus \(p=q=-1\), and after scaling to \(h=1\) the residual is
  identically \(-n\), impossible.
  For \(g\ne0\), scale all target coordinates by \(g/h^2\) and
  write \(\lambda=g/h\) using the former values. Now \(c=M\),
  \(b=b_0\lambda,\ h=\lambda,\ g=\lambda^2\).
  The three equations \(R_{i,1-i}=0\) have the form
  \(\lambda^i(V_i+W_i\lambda^3)=0\) for \(0\le i\le2\),
  with \(W_2=3\). The first block of the script checks this and
  performs the following polynomial elimination.
  Form the reduced numerators \(J_i\) of \(3V_i-W_i V_2\) for
  \(i=0,1\). Divide \(J_0\) by \((2xy+3y+1)^2\), which is nonzero,
  and multiply \(J_1\) by \(pq\). Rewrite monomials
  \(p^r q^s=x^{(2r-s)/3}y^{(2s-r)/3}\), with integral exponents
  in both polynomials, and clear monomial denominators. Call the
  results \(T_0,T_1\). The gcd of
  \(\operatorname{Res}_y(T_0(x,y),T_0(y,x))\) and
  \(\operatorname{Res}_y(T_0(x,y),T_1(x,y))\)
  is, up to a nonzero constant,
  \(x^{13}(x+1)^{19}(2x+1)^{25}\).
  The three possibilities force \(p=0,\ M=0\) or \(L=0\), all excluded.

It remains to identify \(h=b=g=0\). With \(r_1=p^3=x^2/y\), the
coefficient \(R_{0,1}\) gives
\[
            c r_1(r_1+1)+C(2xy+1+3x)=0.             \tag{4}
\]
If both coefficients vanish, \(r_1=-1,\ x=y=-1\), whence \(P+Q=Z=0\)
at \(O\), impossible. Thus the ratio \(c/C\) is determined.

Taking norms and writing \(w=x+y,\ v=xy\in\mathbf Q\) gives
\[
              3v^2+(12+9w)v+1+3w-w^3=0.
\]
The discriminant is \(3(w+2)^2(4w+11)\). The value \(w=-2\)
gives the excluded \(x=y=-1\). Thus for some rational \(z\)
\[
 w=(3z^2-11)/4,\quad v=(3z^3-9z^2-3z+17)/8,\quad
 4v-w^2=-3(z-1)^2(z+1)(3z-5)/16.
\]
Neither \(z=1\) nor \(z=-1\) occurs. Since \(x-y\in j\mathbf Q\),
write \(x-y=jr_0(z^2-1)/4\). Then \(z=(5-r_0^2)/(3+r_0^2)\).
Take \(r_0=(l-m)/(l+m)\) with rational \(l,m\), so \(lm(l+m)\ne0\).
Put \(H=l^2+lm+m^2,\ d=l^3-\omega m^3,\ D_0=d\bar d\),
\(U=-(l-\omega m)\bar d,\ V=\bar U\). Substitution gives
\[
           x=U/H^2,\qquad UV=HD_0,\qquad v=D_0/H^3.
\]
In the original coordinates \(v=D^4|k/c|^6\), so \(D/D_0\) is a
rational cube. Use rational source rescaling to take \(D=D_0\).
Now \(k/c=1/V\), since \(x=D_0^2(k/c)|k/c|^2\) determines that
ratio uniquely. Formula (1) gives exactly this ratio by
\(V\kappa=\gamma d\). By (4) the remaining freedom is multiplication
of \(c\) by a nonzero rational constant, and (3) then determines \(a\).
This scales the entire target. Multiplying \(l,m\) by this same
constant and rescaling the source by its square absorbs the scaling.
The resulting pair satisfies \(l^3+m^3=n\). This proves part 1.

## 4. Integral images and the denominator square

Let \(n\) be an integer, \(l=A/e,\ m=B/e,\ e>0,\ \gcd(A,B,e)=1\).
Then \(A^3+B^3=ne^3\), in particular \(\gcd(e,A)=\gcd(e,B)=1\).
Write \(N(X,Y)=X^2-XY+Y^2\), \(H(A,B)=A^2+AB+B^2\).
In (1),
\[
 \frac{\alpha}{\tau}
  =\frac{-3(l^4+m^4)+j(l-m)^3(l+m)}{6lm(l+m)},\qquad
 |\gamma|^2=N(l,m)H(l,m)^3 .
\]
At a rational input \(\eta\bar\eta=1\), so the circle equation becomes
\[
\begin{aligned}
 &\big[3eAB(A+B)(X+Y)+3(A^4+B^4)\big]^2\\
 &\quad+3\big[3eAB(A+B)(Y-X)-(A-B)^3(A+B)\big]^2
       =12N(A,B)H(A,B)^3.
\end{aligned}
\]
Expand and use the seed equation to obtain
\[
 eAB(A+B)N(X,Y)+B^3(BX-AY)
    =ne^2\big(A^2+B^2-e(A-B)X-eB Y\big).             \tag{5}
\]
These reductions are the lemmas **identity** and **circle_eq** in
[Circle](Dec29AGICircle.lean).

For integral \(X,Y\), (5) gives \(e\mid BX-AY\). Since
\[
 B^2(A+B)N(X,Y)=(A^3+B^3)Y^2+
          (BX-AY)(A+B)(BX+(A-B)Y),
\]
we have \(e\mid(A+B)N(X,Y)\). Reapply (5), then use the seed
equation modulo \(e^2\), to conclude
\[
                   e^2\mid BX-AY,\qquad e^2\mid X^3+Y^3.       \tag{6}
\]
If \(3\parallel n\), then \(3\mid e\), since no sum of two integer
cubes is \(3\) or \(-3\bmod9\). Thus \(9\mid X^3+Y^3\), making
\(Z^3\equiv n\bmod9\) impossible. These are **denominator**,
**seed_three** and **obstruction** in the same file.

## 5. Effective enumeration

Take \(n>0\) by changing signs. Write
\[
 A=\delta a,\quad B=\delta b,\quad \gcd(a,b)=1,\quad
 n=\delta^3 n_0,\quad M=\delta^2n_0,\qquad \delta=\gcd(A,B)>0.
\]
Here \(n_0\) is integral since \(\delta\) is coprime to \(e\).
Use the abbreviations
\[
 m=a+b>0,\quad T=N(a,b),\quad H=H(a,b),\quad
 C=(a-b)(3H-m^2),\quad mT=n_0e^3 .
\]
Let \(U=eX-A,\ V=eY-B\). Translating (5) to the seed gives
\[
              abm N(U,V)+H(a^2\delta U+b^2\delta V)=0.
\]
It follows that there are integers \(L,t\) with
\[
 \delta U=b(L+bt),\qquad \delta V=a(L-at),\qquad N(U,V)=-HL.
                                                               \tag{7}
\]
Indeed, reducing modulo \(b\) gives \(b\mid\delta U\), and similarly
\(a\mid\delta V\). Write \(\delta U=bu,\ \delta V=av\).
After division by \(ab\), reduction modulo \(m\) gives
\(a^3(u-v)\equiv0\bmod m\). Take \(t=(u-v)/m,\ L=u-bt\).
The lemmas **centered** and **decompose** in
[CircleBound](Dec29AGICircleBound.lean) check these steps.

By (6), \(e^2\mid bX-aY\). Thus \(e^3\mid b^2u-a^2v\).
But
\[
 b^2 m L=a(b^2u-a^2v)+(a^3+b^3)v,
\]
so \(e^3\mid mL\), or \(T\mid n_0 L\). If \(L=0\), then \(U=V=0\),
hence \(e=1\) and \(Z=0\). These are among the finite set of integral
two-cube seeds. Otherwise put
\[
                     q=-n_0 L/T\in\mathbf Z_{>0},\qquad R=n_0 t .
\]
Since \(N(\delta U,\delta V)=T L^2-C L t+TH t^2\), (7) yields
\[
       G=T^2q^2+C R q+H R^2-MHq=0 .
\]
Completing the square gives
\[
                (2HR+Cq)^2+3q^2a^2b^2m^2=4MqH^2.               \tag{8}
\]
See **parameter**, **reduce** and **square** in CircleBound.

Choose \(r\) from \(m,a,b\) minimizing absolute value. Since
\(H/(abm)=1/a+1/b-1/m\), equation (8) gives \(q r^2\le12M\).
Use the corresponding row
\[
\begin{array}{c|c|c}
 r & d & \ell\\ \hline
 m & a-b & 3(a-b)\\
 a & a+2b & 3a-2b\\
 b & -2a-b & 2a-3b
\end{array}
\]
so \(4H=d^2+3r^2,\ C=\ell H-d r^2\).
Then \(w=2R+q\ell\) is integral and satisfies
\[
 |w|\le2\sqrt{Mq}+q|d|r^2/H
      \le2\sqrt{Mq}+(2/\sqrt3)q|r|\le6\sqrt{Mq}.
\]
In each row \(16G\) equals
\[
 (w^2-4Mq+3q^2 r^2)d^2-8wqr^2d+(3w^2-12Mq+q^2r^2)r^2.          \tag{9}
\]
This is **roots** in CircleBound. The polynomial cannot vanish
identically in \(d\), since its linear coefficient would force \(w=0\),
after which simultaneous vanishing of both other coefficients forces
\(q r=0\). Its coefficients are all \(O(M^2)\), so all integer roots
have \(|d|\ll M^2\) by the elementary polynomial root bound.
Consequently \(B_0=\max(|a|,|b|)\ll M^2\).
By (7), \(|U|+|V|\ll B_0^2\sqrt{q/n_0}\ll\delta B_0^2\),
and \(e\gg B_0^{2/3}/n_0^{1/3}\). Hence
\[
 |X|+|Y|\ll\delta n_0^{1/3} B_0^{4/3}\ll n^3,
 \qquad |Z|\ll n^3.
\]
The case \(L=0\) satisfies the same bound since then
\(mT=n_0\) and \(T\gg B_0^2\).

For each \(\delta^3\mid n\), enumerate \(1\le q\le12M\), then nonzero
\(r\) and \(w\) in the displayed bounds, and solve the three quadratics
(9). There are \(O(M^2)\) candidate tuples since for fixed \(q\) the
number of \((r,w)\) pairs is \(O(M)\). Summing over \(\delta\) costs
\(O(n^2)\) candidates since \(M=n/\delta\). For every root the row
determines \(a,b\). Recover \(e,L,t,U,V,X,Y,Z\) directly from the seed,
\(q,w\), (7) and the surface equation, testing integrality and every
original condition. Include the case \(L=0\) separately.

Finally membership in the rational image is testable for each candidate.
Recover \(\eta=(\tau P-\alpha)/\gamma\) and solve
\(v^3=\eta(d+\bar d\eta)\) in \(K\), a fixed-degree number-field
factorization. Check \(\bar v=v/\eta\) and (1), then recover
\(u=\bar d v,\ \xi=\eta\bar d/d,\ s=u^2/(D\xi),\
r=(u-\bar u)/j\) in the notation of §1. If \(u=0\) the only possible
input is \(O\), and otherwise \(a_0,b_0=(s\pm r/s)/2\).
Testing these inputs and their output coordinate permutations completes
the enumeration.
