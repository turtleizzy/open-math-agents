# Cubic pencils meeting a rational boundary flex

Let \(n\in\mathbb Q\) be a noncube. A projective parametrization of
\[
                  X^3+Y^3+Z^3=nD^3
\]
by rational polynomials of degree at most three, with \(D\) nonzero and leading vector a nonzero multiple of \((1,-1,0,0)\) in degree three, exists if and only if
\[
                      2x^3+y^3=n\qquad(x,y\in\mathbb Q).                 \tag{1}
\]
In fact the value at the inflection parameter of the cubic \(X-Y\) has its first two coordinates equal and \(D\ne0\).

The [Lean equivalence](Dec26RankLine.lean) uses the sum \(S=X+Y\), difference \(W=X-Y\) and one parameter with \(D(t_0)\ne0\). The inverse coordinate transformation is \(X=(S+W)/2,\ Y=(S-W)/2\). The degree conditions are exactly that \(S,Z,D\) have degree at most two and \(W\) has degree three. The equation becomes
\[
                        S^3+3SW^2+4Z^3=4nD^3.                            \tag{2}
\]
This transformation requires no primitivity assumption.

For example there is **no** such pencil at \(n=21\), even though \(16^3+(-14)^3+(-11)^3=21\). More generally suppose \(p\mid n\), \(p^3\nmid n\) and \(2u^3+v^3=0\bmod p\) forces \(u=v=0\bmod p\). Then (1) is impossible. Clear denominators in lowest common terms. Both numerators are multiples of \(p\), so the denominator is as well. This applies to \(p=7\) in the example. [Lean proof](Dec26RankExclude.lean)

## Direct coefficient proof

In (2), degrees eight and seven give \(S=s\) constant. If \(s=0\), evaluation at any rational parameter with \(D\ne0\) makes \(n\) a cube. Translate the parameter to put \(W=w(t^3+ut+v)\), \(w\ne0\). Put \(D=at^2+bt+c,\ Z=pt^2+qt+r\). We prove an elementary statement about
\[
            \alpha D^3-\beta Z^3=g(t^3+ut+v)^2+k,\qquad
           gk>0,\quad\beta\ne0,\quad\alpha/\beta\notin\mathbb Q^3 .       \tag{3}
\]
For (2) take \((\alpha,\beta,g,k)=(4n,4,3sw^2,s^3)\). The [coefficient equations](Dec26RankEq.lean) follow from evaluation at seven distinct integers.

Suppose first \(ap\ne0\) and \(b\ne0\). Write \(m=\alpha a^3/(\beta p^3)\). The degree-five coefficient gives \(q/p=mb/a\). Rescale \(t\) by \(b/a\) and divide through by \(\beta p^3(b/a)^6\). Renaming constants, the equation reads
\[
    m(t^2+t+R)^3-(t^2+mt+C)^3=(m-1)(t^3+Ut+V)^2+K,\quad (m-1)K>0 .
\]
The degree-four and degree-three equations determine \(U,V\) linearly. Substituting those expressions into degrees two and one gives two quadratics in \(C\). Eliminating \(C\) yields
\[
  4(m-1)^6(R-m)
  (R^3-3mR^2-15m^2R-9mR-8m^4+5m^3-24m^2-m)=0 .
\]
If the cubic factor vanishes, set \(A=(R-m)(2m+1)+9m,\ B=3(R-m)+(2m+1)^2\). Then \(A^3=mB^3\). Even \(B=0\) would give a rational cube root of \(m\), since \(A=B=0\) implies \(((2m+1)/3)^3=m\). Thus \(R=m\). [Lean elimination](Dec26RankElim.lean)

Exchange the two sides of the cubic difference and substitute \(t\mapsto mt\). This replaces \(m,R\) by \(1/m,C/m^2\), giving \(C=m\). The degree-three and constant equations now imply
\[
                        (m-1)K=-m^2(m-1)^4/4 ,
\]
a contradiction. This excludes \(b\ne0\), and then \(q=0\). [Lean normalization](Dec26RankBoth.lean)

If \(a=0\), then \(p\ne0,\ q=0,\ g=-\beta p^3\). Suppose \(b\ne0\). The remaining coefficients give
\[
       b^2u=3c^2,\qquad 3r=2pu,\qquad 9\alpha b^2 c=\beta p^3u^2.
\]
Here \(c=0\) forces \(u=r=0,\ gk=-(gv)^2\), which is impossible. Otherwise \(\alpha/\beta=(pc/b^2)^3\). The case \(p=0\) is symmetric. We have proved \(b=q=0\) in all cases. Degree three gives \(v=0\). [Lean proof including vanishing leading coefficients](Dec26RankCenter.lean)

Consequently both quadratics are even about the translated origin, the difference \(W\) is odd and \(s^3+4r^3=4nc^3\). The constant \(c\) cannot be zero since \((-2r/s)^3=2\) would follow. This proves (1) with \(x=s/(2c), y=r/c\).

Conversely, given (1), use
\[
\begin{aligned}
 S&=-4x(x^3+y^3)n,\\
 W&=6x^7t^3+6x^3(2x^3y+y^4)t,\\
 Z&=3x^4nt^2+yn(y^3+4x^3),\\
 D&=3x^4y^2t^2+n(y^3-2x^3).
\end{aligned}
\]
The noncube assumption gives \(n,x,x^3+y^3\ne0\). Substitution verifies (2), including \(y=0\). [Lean reconstruction](Dec26RankFlex.lean)

## Consequence for the matrix approach

This application uses the [first matrix convention](Dec26RSTwists.md) on paper. Fix a twist and a rational line in the two homogeneous grid equations. Suppose its output point on the projective surface is nonconstant, with \(d\not\equiv0\). Write the matrix as \(H_0+tH_1\), and let its cubic output be \((X,Y,Z,D)=(a,b,c,d)\). Then
\[
               \det H_1=3\delta^2 [t^3](X+Y).
\]
If \(H_1\) is singular, the degree-nine equation says \([t^3]Z\) cubed is \(n\) times \([t^3]D\) cubed. Hence both coefficients vanish.

For completeness, the four cubic coefficients cannot all vanish. Otherwise homogenizing at the actual degree and removing common factors gives a primitive nonconstant parametrization of degree one or two. The nonzero form \(X+Y\) has a projective root with residue field of degree at most two, over which \(n\) stays a noncube. At this root \(Z,D\) both vanish and \(X=-Y\ne0\). Then
\[
                (X+Y)(X^2-XY+Y^2)=nD^3-Z^3
\]
forces \(X+Y\) to vanish at least to order three there, an impossibility.

Thus every singular direction, in particular every rank-one update of this kind, forces (1). At levels failing (1), a nonconstant line needs nonsingular directions at every rational parameter. The [linear lifts with irreducible denominator](Dec26RSLinear.md) have this property. Finding an integral point with \(D=1\) remains open.
