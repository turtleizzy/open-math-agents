# Three pure cubic norms

Let \(n\in\mathbb Z\) and \(K=\mathbb Z[\theta]\) with \(\theta^3=n\), using the formal
cubic algebra. Write \(N\) for its norm. The equations are
\[
 ABC=s-\theta,\qquad 3N A+3N B+N C=6s.                                   \tag{1}
\]
An integral point gives \(x=s-NA,\ y=s-NB,\ z=s-NC/3\), the last entry integral
by (1). Then \(x+y+z=s\) and
\(3(x+y)(y+z)(z+x)=NA\,NB\,NC=s^3-n\), hence \(x^3+y^3+z^3=n\).
This is a sufficient test. A given triple need not lift to (1).

## Local existence

For \(n\bmod9\notin\{4,5\}\), (1) has solutions in every \(\mathbb Z_p\) and over
\(\mathbb R\). When \(A=a,\ B=b\) are scalar units and \(C=(s-\theta)/(ab)\),
the remaining equation is
\[
                    n=s^3-6a^3b^3s+3a^3b^3(a^3+b^3).                     \tag{2}
\]
This works over \(\mathbb R\) by continuity. At 3, \(a=b=1\) gives \(6,1,2\bmod9\)
at \(s=0,1,-1\), \(a=b=-1\) gives their negatives at opposite \(s\), and
\((a,b)=(1,-1)\) gives zero at \(s=0\). In each case substituting \(s+3t\) and
dividing the residual by 9 gives an integral polynomial with derivative a unit
modulo 3, and whose reduction is affine in \(t\). Hensel lifting applies.
For \(p\ne3,\ p\mid n\), take \(s=0,b=1\) and solve
\(3a^3(a^3+1)=n\) at \(a\equiv-1\bmod p\), using derivative \(-9\).

For \(p\nmid3n\), the cubic algebra over \(\mathbb Z_p\) is a product of
unramified orders. The norm on units is surjective by finite field norm
surjectivity and Hensel lifting, since the norm derivative in the scalar
direction at a unit is three times its norm. If \(n\) is a cube modulo \(p\)
take \(x=y=0\) and a unit cube root \(z\) over \(\mathbb Z_p\).
Otherwise \(p\equiv1\bmod3\), and the set of cubes modulo \(p\), including
zero, has size \((p+2)/3\). Three copies cover the group by [Cauchy–Davenport](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/Additive/CauchyDavenport.lean#L198).
Every such solution has all pair sums nonzero modulo \(p\) and lifts by Hensel.
In both cases take \(s=x+y+z\), choose \(A,B\) with norms \(y+z,x+z\), and
use \(C=(s-\theta)/(AB)\). The norm of \(C\) is \(3(x+y)\).

## A single Hermitian determinant

Use \(\sigma(\theta)=\omega\theta,\ \sigma(\omega)=\omega\), where
\(\omega^2+\omega+1=0\). Write \(P=ABC=P_0+P_1\theta+P_2\theta^2\). Then
\[
 \det\begin{pmatrix}
 3A&(1-\omega^2)\sigma B&\sigma^2 C\\
 (1-\omega)\sigma^2 B&C&\sigma A\\
 \sigma C&\sigma^2 A&B
 \end{pmatrix}
 =6P_0+3P_2\theta^2-3NA-3NB-NC.
\]
Thus the homogeneous conditions of (1) are precisely the vanishing of this
determinant. The remaining condition is \(P_1=-1\). Reversing the two explicit
factors \(1-\omega,1-\omega^2\) gives the corresponding determinant with
\(3P_1\theta\) in place of \(3P_2\theta^2\).


## An untwisted rational family

Let \(n\) be a noncube. For \(b=\beta^3\ne0\) rational, put
\[
 r=\frac{b^3-n/27}{2b},\quad H=\frac{n^2+3r^3}{6nr},\quad S=\frac rH,
 \quad J=\frac n{3H^2}.
\]
Exclude any parameter with \(H=0\). The pair sums \(H,2S-H-J,J\) give the
usual Ryley triple \(P=(S-H,H+J-S,S-J)\). In fact they lift to (1) over
the rationals, by
\[
 A=\frac{\beta(r+b\theta+2\theta^2/3)}{\theta(b-\theta/3)},\qquad
 C=\theta/A^2,\qquad B=A(S-\theta)/\theta.
\]
Indeed \(N(r+b\theta+2\theta^2/3)=r^3+n^2/3\) and \(N(b-\theta/3)=2br\),
so \(NA=H\), \(NC=3J\). Also \(NB=H(S^3-n)/n=2S-H-J\) since
\(r^3=2nrH-n^2/3\).

## Removing the 3-pole with a common twist

Suppose \(n=3m,\ 3\nmid m\). In this section all rational congruences are in
\(\mathbb Z_3\). There is a nonzero rational \(\kappa\equiv1\bmod9\) and
\(A',B',C'\in\mathbb Q(\theta)\) integral at 3, together with a rational
number \(S'\) integral at 3, such that
\[
 A'B'C'=(S'-\theta)/\kappa,\qquad
 3NA'+3NB'+NC'=6S'/\kappa.                                                \tag{3}
\]
Consequently for every \(k>0\) there are integral \(A,B,C,s,d\) with
\[
 ABC=s-d\theta,\quad 3NA+3NB+NC=6s,\quad d\equiv1\bmod3^k.                 \tag{4}
\]
Here integral field elements are taken in the power basis. The scale \(d=1\)
still asks for more than this result.

Write \(F\) for the three-cubes form, \(d_i\) for the sum of the coordinates
other than the \(i\)-th, and \(U^2 V=\sum U_i^2 V_i\) for the polar form.
The following chord identity includes repeated intersections. For an affine
line \(P_0+tV\) with \(F(V)\ne0\), let \(L_1,L_2,L_3\) be the three
intersections with \(F=n\). Then
\[
 \prod_j d_i(L_j)=
 \frac{N\big(d_i(P_0)V_i-d_i(V)(P_0)_i+d_i(V)\theta\big)}{F(V)}.         \tag{5}
\]
For \(d_i(V)\ne0\), evaluate \(F(P_0+tV)-n\) at the zero of the linear
form \(d_i(P_0+tV)\). For \(d_i(V)=0\) use \(F(V)=V_i^3\).

First take the rational point \(P\) above with \(b=1\). Its parameters have
3-adic valuations \(v(r)=-2,\ v(H)=-5,\ v(S)=3,\ v(J)=10\), so \(P\)
itself has a 3-pole. Set \(h=3^5H\), which is a unit.
Choose another rational point \(Q\) integral at 3 with \(Q_1\equiv Q_2\bmod9\).
For existence use the [four bounded return charts](bounded_three_return.md)
and permute the coordinates. In the arrays in
[BoundedThreeReturnCharts.lean](BoundedThreeReturnCharts.lean), all
positive-degree coefficients vanish modulo 9. The residues of \((d,a,b,c)\)
on the four charts in order are
\((1,4,1,1),(4,4,7,7),(8,5,5,5),(8,5,5,5)\). Thus the two coordinates
coming from \(b,c\) agree modulo 9, including after the common rescaling
and sign change.

All three coordinates of \(Q\) are congruent to the same
\(\epsilon\in\{1,-1\}\bmod3\), by the cube residues modulo 9.
There is a rational tangent move \(Q\mapsto Q^*\) with
\[
                         Q_i^*\equiv Q_i+3\epsilon\bmod9                 \tag{6}
\]
for every \(i\). Take \(v=(Q_3^2,Q_3^2,-Q_1^2-Q_2^2)\), so that \(Q^2 v=0\)
and all \(v_i\equiv1\bmod3\). Put \(Q^*=Q+3t v,\ t=-Q v^2/F(v)\).
Here \(F(v)\equiv3\bmod9\). Writing \(Q_i=\epsilon+3a_i,\ v_i=1+3b_i\),
the tangent condition gives \(1+\sum b_i+2\epsilon\sum a_i\equiv0\bmod3\).
Therefore \(Qv^2\equiv-3\epsilon\bmod9\), giving \(t\equiv\epsilon\bmod3\).
In particular (6) can be applied zero, one or two times to choose any
desired \(Q_1\bmod9\) in its residue class modulo three while retaining
\(Q_1\equiv Q_2\bmod9\).

Use \(V=3^5(P-Q)\), \(a=Q^2 V,\ b_0=Q V^2\).
As \(V\equiv(-h,h,0)\bmod9\), we have \(9\mid a\) and \(b_0\) is a unit.
Expanding the cubic at \(Q\), one intersection parameter is \(3^{-5}\).
Hence
\[
 F(V)=-3^6(b_0+3^5a),\qquad R=Q-\frac{a V}{b_0+3^5a}
\]
gives the other intersection besides \(P,Q\). We have \(R\equiv Q\bmod9\).
Now perform the tangent move at \(Q\) and let \(W=(Q^*-R)/3\).
All coordinates of \(W\) are \(\epsilon\bmod3\), and
\(F(W)\equiv3\epsilon\bmod9\). The third intersection on the line through
\(R,Q^*\) is \(P'=R+(-3-3R W^2/F(W))W\), which is integral at 3.

Combining (5) on these three lines gives
\[
     d_i(P')=\kappa\,d_i(P)N(U_i),\qquad
     \kappa=\frac{F(V)}{3^6}\frac{F(v)}{F(W)}
\]
for some nonzero \(U_i\in\mathbb Q(\theta)\). The factor \(3^6\) is a
rational cube, so is absorbed into the norms. Furthermore \(W=t v+3cV\)
for \(c\in\mathbb Z_3\), and \(\sum v_i^2 V_i\equiv0\bmod3\). Expanding shows
\(F(W)\equiv t^3 F(v)\bmod27\), so
\[
             \kappa\equiv-2\epsilon h^2 Q_1\bmod9.
\]
This is 1 modulo 3, and we can arrange that it is 1 modulo 9 by the
preliminary moves (6). Taking \(S'\) to be the total of \(P'\), choose
\(A',B'\) with norms \(d_1(P')/\kappa,d_2(P')/\kappa\) using the rational
family and (5). Define \(C'=(S'-\theta)/(\kappa A'B')\). Taking norms shows
\(NC'=3d_3(P')/\kappa\), proving (3). All three elements are integral at 3
since their norms are integral there. The Eisenstein polynomial \(T^3-n\)
at 3 gives integrality of their power-basis coefficients, equivalently by
the distinct valuations modulo three of the three terms.

Finally any 3-adic unit congruent to 1 modulo 9 has a cube root in
\(\mathbb Z_3\), as one sees by lifting
\(((1+3t)^3-1)/9=t+3t^2+3t^3\). Choose a positive integer \(L\) clearing
the denominators of \(A',B',C',S'/\kappa,1/\kappa\), with
\(L^3\equiv\kappa\bmod3^k\). The Chinese remainder theorem allows both.
Multiply \(A',B',C'\) by \(L\) and take \(d=L^3/\kappa,\ s=dS'\).
This proves (4).

## Quadratic forms at 3

Suppose \(3\mid n,\ 9\nmid n\). In any solution of (1), \(x,y,z\) are units
of the same residue modulo 3, so \(s\equiv0\bmod3\), and all pair sums are units.
In \(K_3=\mathbb Q_3(\theta)\) normalize \(v(\theta)=1\), giving \(v(3)=3\).
Then \(v(A)=v(B)=0,\ v(C)=1\). Put \(D=A+B,\ U=(A-B)/2\).
For fixed \(D,C\), the equations in \(U\) are quadratic since
\[
  P=C(D^2/4-U^2),\qquad NA+NB=ND/4+\operatorname{Tr}(D U^\#).
\]
Here \(\#\) denotes the cubic adjugate. The three leading forms in the
coefficients of \(U\) have no common projective point even over \(\mathbb Q_3\).
Indeed a nonzero such point \(T\in K_3\) would give
\[
 CT^2=\lambda\in\mathbb Q_3^\times,\qquad
 \operatorname{Tr}(D T^\#)=-2\lambda .
\]
Scale by a power of 3 so that \(v(T)=1\), using \(1+2v(T)\equiv0\bmod3\).
Then \(v(\lambda)=3,\ v(T^\#)=2\). Every element of valuation at least 2
has trace divisible by 9: its scalar coefficient is divisible by 3, as the
three terms in the power basis have distinct valuations modulo 3. This
contradicts the second equation.
