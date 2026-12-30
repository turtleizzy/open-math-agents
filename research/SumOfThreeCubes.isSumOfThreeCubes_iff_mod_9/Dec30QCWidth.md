# A quintic attaining the width-27 bound

There is a single primitive section of
\[
                   X(t)^3+Y(t)^3+Z(t)^3=tQ(t)^3
\]
over \(\mathbb Q\), of degrees \(5,5,4,3\), whose integral marks at
three among **integer** \(t\) of valuation one are exactly
\[
                         t\equiv21\pmod{27}.
\]
Changing the signs of \(t,X,Y,Z\) gives the class \(6\bmod27\).
Thus \(p=1\) in [the width bound, Section 8](Dec29AGIQuinticEdge.md)
is attainable. On the original line of quintics in Section 9 there, a
fixed parameter gave at most one class modulo 81. This gain concerns a
fixed section at the prime three. The [rotated secant](Dec30QCSix.md)
from the singular locus of the norm equations gives width-27 sections
covering all six classes. The integer three-cube problem remains open.

## A larger family

Use the same \(W_0,W_1,W_2,P,J\) as in
[the norm construction](Dec29AGIQuintic.md), with \(J\) named \(T\)
in Lean. Write \(x=y^3\), and put
\[
\begin{aligned}
  U_1 &= 3m+x+2,\qquad U_2=x-2m^2-3m-1,\\
  U_4 &= 8m^4+(4x+23)m^3+(3x+24)m^2
                +(11-4x-7x^2)m+x^3-3x+2.
\end{aligned}
\]
Take **any** point on
\[
                         w^2=-3U_1U_4.                            \tag{1}
\]
For fixed \(y\) the right side is generically squarefree of degree five
in \(m\), giving a genus-two curve. Indeed its leading coefficient is
\(-72\), and at \(x=-1\) its reduction modulo five has no repeated
root over an algebraic closure. The formulas below are polynomial,
including at singular fibers.

Set \(R=U_1^2U_2^3\), and
\[
\begin{aligned}
 A&=U_1U_2(2U_1U_2^2-3mU_4),&
 D&=m(x-m-1)U_1U_2,& V&=U_1U_2^2,\\
 H&=-wym(x-1)\big(m^3+3m^2-3mx+3m+x^2-2x+1\big).
\end{aligned}
\]
Use \(B,C,E,F\) from the explicit functions **seedB**, **seedC**,
**seedE**, **fixF** of \(m,x\) in [Component](Dec30QCComponent.lean).
Then the six inputs are
\[
   a=2B+At,\quad b=B+Rt,\quad c=C+2Rt,\quad
   d=wDt,\quad e=w(E+Vt),\quad f=wF.
\]
They satisfy \(W_1=W_0,\ J=4H^3t(1-t)\), so as before
\[
 \begin{aligned}
 X&=9J+P,& Y&=9J-P,\\
 Z&=-6Ht(W_2-W_0),& Q&=6H(W_0-tW_2).
 \end{aligned}
\]
[Family](Dec30QCFamily.lean) proves the polynomial identity under
(1), over every commutative ring. The case
\[
        m=-(x+2)/2,\qquad w=9x(x+2)/4
\]
recovers the [original line](Dec30QCEmbed.lean). The four coordinates
acquire the common scalar \((-x^2(x+2)^2/64)^3\).

Here is the route to (1). Normalize \(R=1\), use \(D',E',F',V'\)
for the actual three imaginary coefficients and the slope of \(e\),
and write \(A'\) for the slope of \(a\). Solving for the vanished
coefficients of the two norm identities leads to a component
\[
\begin{aligned}
0={}&2A'^2D'-4A'^2V'+6A'D'V'^2-2A'D'-3A'V'^3+7A'V'\\
   &+6D'^3+3D'V'^4-3D'V'^2-4D'+6V'^3+2V'.
\end{aligned}
\]
With \(m=(A'-2)/V'^2,\ z=D'/V'\), this gives
\[
 V'^2=\frac{-3(2mz-3m+2z^3+3z)}{2m^2z-4m^2+6mz-3m+3z}.
\]
The remaining cube class from the coefficient of \(t\) in \(J/4\) is
\[
      \frac{(m+1)(2mz-m+z)}{z-m}.
\]
Putting this equal to \(x\) solves linearly for
\(z=m(x-m-1)/U_2\), with \(V'=w/(U_1U_2)\), giving (1).
This derivation is a guide for finding the family on paper.
The universal polynomial identity in Lean uses no divisions,
classification of components or assumption of genericity.

## A point off the original line

The point used here is
\[
 (y,m,w)=(-2/5,-91/125,22134/78125).
\]
It was found by sieving for squares in (1). Dividing all six inputs
and \(H\) by \(2636984/59604644775390625\) gives the smaller formulas
\[
\begin{aligned}
 a&=557400594-78689959t,&
 d&=-23321025t,\\
 b&=278700297+300763t,&
 e&=280769025-5723475t,\\
 c&=-267467541+601526t,&
 f&=220331475,\qquad H=24690120 .
\end{aligned}
\]
The section is primitive over \(\mathbb Q[t]\), since \(X+Y\) has
only the roots 0 and 1, while \(P\) vanishes at neither. Directly
\(P(0)=557400594^3\) and \(P(1)\ne0\) by substitution. The leading
terms of the resulting coordinate polynomials give the stated degrees.

The [integer polynomials](Dec30QCWidth.lean) named \(x,y,z,q\)
there are \(X(3k),Y(3k),Z(3k),Q(3k)\) with a common factor of 216
removed. [Mark](Dec30QCMark.lean) checks their precise relation to the
larger family, as well as (1) and the inequality \(2m+x+2\ne0\).

The reduction modulo three gives \(q\equiv0,\ x\equiv k^3-1\).
Thus integrality at three forces \(k=1+3u\). At these arguments divide
the four polynomials by 27, getting \(x',y',z',q'\in\mathbb Z[u]\).
One has
\[
                 x'+y'\equiv-1,\qquad q'\equiv u(1-u)\pmod 3.
\]
The three coordinates are integral at three exactly when \(u\equiv2\).
In particular the denominator is nonzero there. This proves the claim
for integer marks. For example, the least denominator at \(t=21\)
is \(1485170848794973067\).

The [width theorem](Dec30QCWidth.lean) in Lean verifies both directions
with an explicit common denominator prime to three, the section
identity and the shifted identity. Primitivity, the genus calculation
and the comparison with the general width theorem are on paper.

## Checking the polynomial identities

The six coefficient checks for the larger family use a certificate
for Kronecker substitution. For a list of monomials \(c m^p x^q\),
assume \(p<D\) and \(\sum|c|<B\). A zero after substituting
\(m=B,x=B^D\) forces every collected coefficient to vanish. The proof
successively reduces modulo \(B\), divides by \(B\), and uses the
strict bound to rule out nonzero multiples of \(B\). The packing
\(p+Dq\) is injective in the stated range. See
[the proof](Dec30QCPack.lean),
[the product rules](Dec30QCPackProduct.lean) and
[the certificate](Dec30QCPackCode.lean).
With \(D=32,B=2^{100}\), the Lean kernel checks the degree, absolute
sum bound and packed zero for each expression. The theorem then
applies over any commutative ring. The axiom reports for this note
contain only propext, Classical.choice and Quot.sound.
