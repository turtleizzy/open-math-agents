# A degree-three rational parametrization along the radial planes

Fix an integer noncube \(n\), and choose **any** rational triple \(v/d\) of that level, with \(v\in\mathbb Z^3,\ d\in\mathbb Z_{>0}\). Such inputs exist whether or not \(n\) is admissible, by [unirationality from the rational boundary point](https://arxiv.org/abs/math/0005146). For admissible \(n\) they can be taken with arbitrarily large squarefree \(d\) supported at arbitrarily large primes by the [linear construction](Dec26RSLinear.md). This note constructs a dominant rational map
\[
         \mathbb P^2_{\mathbb Q}\dashrightarrow
         S_n:\quad X^3+Y^3+Z^3=nD_0^3
\]
of **function-field degree three**. The polynomials in the parametrization have higher degree. A second benefit of the formulas is that they give a local test for removing all prime powers in the starting denominator, within this one degree-three family.

The map respects two pencils of genus-one curves. On the output side one takes the radial planes through the given triple. On the input side one takes a pencil of ternary cubics determined by three trace tests, as in [Primitive](Dec26RSPrimitive.md). The input plane is birational to a second cubic surface. The passage between the two cubic surfaces on each generic fiber is a binary cubic Hessian map. This yields an integral formula for the output, as well as an explicit reconstruction from the [two matrix lines](Dec26RSBridge.md).

The map need not reach every rational point. Integrality at simultaneously prescribed primes is weaker than a global integral triple. The result does not show that some parameter kills the entire output denominator.

The [Lean certificate](Dec26RSParam.lean) checks the spectral determinant and discriminant, the map to the elliptic curve, the inverse polynomial identity and the final sufficient divisibilities. The birationality, function-field degree and local statements are paper arguments.

## The two pencils

Write \(V=M(v)\) in the [matrix model](Dec26GCMatrix.md). Vary \(w\) in a rational linear complement to \(v\) in \(\mathbb Q^3\), and let \(W=M(w)\). The homogeneous binary coordinates of \(w\) are denoted by \(\lambda\). Put \(C=VW-WV\) and
\[
\begin{split}
   A&=nd^3,\qquad p=\operatorname{tr}(V^2W),\qquad
   q=\operatorname{tr}(V W^2),\qquad r=\det W,\\
   T&=-\operatorname{tr}(V^2W^2),\qquad L=\det C,\\
   F(s,t)&=\det(sV+tW)=A s^3+p s^2 t+q s t^2+r t^3,\\
   D&=\operatorname{disc}F=p^2 q^2-4Aq^3-4p^3r-27A^2r^2+18Apqr .
\end{split}
\]
As in [Bridge](Dec26RSBridge.md), \(D=L^2-4T^3\). The identity uses only the plane, and does not require \(v,w\) to have equal levels. The polynomial \(D\) is not identically zero. Only finitely many lines through \(v\) are tangent to the smooth plane curve \(\sum x_i^3=0\), as the contacts lie on the proper polar conic \(\sum v_i x_i^2=0\).

The output pencil is \(F(s,t)=n\) with base point \((s,t)=(1/d,0)\). For the input consider the projective cubic surface in \((\xi,\eta,\lambda)\)
\[
  \boxed{\quad
  \det(\xi I+(\eta/d)V-C)=
        \xi^3-3 T \xi-L+n\eta^3=0.\quad}                                 \tag{1}
\]
For the determinant use \(\operatorname{tr}(CV)=\operatorname{tr}(CV^2)=0\) by cyclicity, and \(\operatorname{tr}(C^2V)=0\) by expansion or the fact that the three traces of \(C^2\) with \(M(e_i)\) are proportional to \(v\times w\). The trace of \(C^2\) is \(6T\). Over a generic \(\lambda\), homogenizing in the two affine variables \(\xi,\eta\) gives a smooth plane cubic since the discriminant of \(\xi^3-3T\xi-L\) is \(-27D\ne0\). In particular the surface is geometrically irreducible. A vertical polynomial factor would have to divide the coefficient of \(\xi^3\).

### Rationality of the input surface

Map a general point of (1) to the right kernel line \(f\) of its matrix. This line is defined since at rank at most one all determinant derivatives vanish, impossible at a smooth point of the generic fiber. Conversely, from the column \(f\), take \(\lambda\) by
\[
           \det(f,V f,C f)=0 .                                          \tag{2}
\]
This is one linear equation in the two coordinates of \(w\). It is not identically zero as an equation for generic \(f\), by the finite base locus in [Primitive](Dec26RSPrimitive.md#a-cubic-map-of-directions). Indeed for \(N=f(f\times V f)^{\mathsf t}\), its left side is \(\operatorname{tr}(NC)=-\operatorname{tr}([V,N]W)\). Now write \(C f=\xi f+(\eta/d)V f\) to recover the remaining coordinates.

Here is also a check that these rational constructions are inverse on dense opens. For a point of (1) with kernel line \(f\) not an eigenline of \(V\), at most a projective line of choices of \((\xi,\eta,\lambda)\) can map to that \(f\), even at a base point of (2), since \(f,V f\) are independent. There are only finitely many such base points. For an eigenline of \(V\), \(C f\) must be zero since it is in the image of \(V-\beta I\) and parallel to \(f\) for the eigenvalue \(\beta\). This requires \(W f\) parallel to \(f\), and imposes at least one condition on \(\lambda\). Indeed the full three-dimensional \(M\)-space cannot have an invariant line, even geometrically, since otherwise its determinant would factor and the Fermat cubic would be reducible. Hence the eigenlines account for at most finitely many curves too. Removing these curves proves birationality.

## The two maps to the same elliptic curve

Use
\[
                \mathcal J_n:\qquad Y^2=4X^3+n^2 D
\]
with \(Y\) twice the short Weierstrass ordinate. From (1) set
\[
\begin{split}
  H_\xi &= T\xi^2+L\xi+T^2,\qquad
  G_\xi=L\xi^3+6T^2\xi^2+3TL\xi+L^2-2T^3,\\
  X&=H_\xi/\eta^2,\qquad Y=-G_\xi/\eta^3 .                              \tag{3}
\end{split}
\]
Indeed \(G_\xi^2-4H_\xi^3=D(\xi^3-3T\xi-L)^2\). On the generic fiber this map has degree three. At each of the three simple roots of \(\xi^3-3T\xi-L\), the numerator \(H_\xi=(\xi^2-T)^2\) is nonzero. The coordinate \(X\) has a pole of order two at each such point and no other poles, hence degree six, while \(X\) on \(\mathcal J_n\) has degree two. This is the [binary cubic Hessian construction](radial_plane_composition.md) with the sign convention indicated in (3).

The output curve \(F(s,t)=n\) has a **degree-one** map to the same \(\mathcal J_n\). Put
\[
\begin{split}
 P&=3n(ds-1)+p t/d^2,\qquad
 Q=3n(d^2 s^2-1)+(2p st+qt^2)/d,\\
 X&=n d^2(9n+P+Q)/t^2,\qquad
 Y=n d^3(54n^2+9n(P+Q)+PQ)/t^3 .                                       \tag{4}
\end{split}
\]
Indeed these are the [second point in Bridge](Dec26RSBridge.md#the-two-classes) with the change of binary basis of determinant \(t/d\) accounted for. One can also verify the equation directly. The numerator in \(X\) is nonzero at \(t=0,\ s=1/d\), so the map is nonconstant. There are two other points at \(t=0\), with \(ds=\omega,\omega^2\). At either, the numerator in \(X\) vanishes to order at least two. In fact
\[
             X t^2 = n\left(3 n d^2(1+ds+d^2s^2)
                        +p t(1+2ds)+d q t^2\right)
\]
and \(ds/dt\) in the sense of the derivative of the variable \(s\) is \(-p/(3nd^3)\) there by the equation of the curve. At infinity the homogeneous quadratic formula for \(X\) gives no further pole. Thus \(X\) has degree two and (4) has degree one. The maps between nonsingular projective curves extend at missing points. This proves the asserted global degree of the composition of (2), (3) and inverse (4).

### A formula without solving any equations

Let
\[
 H=p^2-3A q,\qquad J=27A^2 r-9Apq+2p^3,\qquad
 Z_0=243A^3 r^2-135A^2pqr+18A^2 q^3+27Ap^3r-p^4q .
\]
With \(X,Y\) as in (3), put
\[
\begin{split}
  K_0 &=n\big((H-6d^2 X)J-9d^3 H Y\big),\\
  K_1 &=-6dH X^2+6nd^2(p^2 q-6A q^2+9A p r)X+
                      (p^3-27A^2 r)Y+n Z_0,\\
  K_2 &=2H^2 X-6d^2 H X^2-d J Y+9 n^2d^4 D .
\end{split}
\]
Then inverse (4) is
\[
            s=K_1/K_2,\qquad t=K_0/K_2,\qquad
            \text{output}=(K_1 v+K_0 w)/K_2 .                            \tag{5}
\]
One check is to substitute (4) in \(K_1-sK_2,\ K_0-tK_2\), clear powers of \(t\), and reduce by \(F(s,t)-n\) in \(s\). Both remainders are zero. Also \(H,J\) cannot both vanish for \(D\ne0\), since \(4H^3-J^2=27A^2D\). Hence \(K_0\) is not identically zero. For an integral point \((\xi,\eta,\lambda)\) of (1) with \(w\) integral, multiplying each \(K_i\) by \(\eta^4\) gives integer formulas with weights \(9,10,10\), respectively, in the four input variables. Thus integrality is an explicit divisibility condition, permitting all common divisors of the homogeneous output to be removed first.

More explicitly, for any \(X,Y\), the polynomial identity behind (5) is
\[
 F(K_1,K_0)-n K_2^3 =
 2n (H^3-27 A^2 D-9d^2 H^2 X)^2 (Y^2-4X^3-n^2 D).
\]
The Lean lemma `inverse` checks its homogenization using \(\eta\), so even a specialization with \(\eta=0\) is allowed when the homogenized denominator is nonzero.

## Removing the starting denominator at a finite set

There is an absolute constant \(c\) with the following property. Suppose \(v/d\) is primitive in projective coordinates, and all prime divisors of \(d\) are greater than \(c\) and do not divide \(n\). Then the map just constructed has a nonempty open set of integral outputs at each prime of \(d\), in the sense of parameters giving such outputs. More explicitly there are points of (1) over \(\mathbb Q_\ell\) with \(\ell\)-integral coordinates and unit \(\eta,K_0,K_2\) for each \(\ell\mid d\). These are simultaneous local conditions on one rational parameter plane. The choice of complement to \(v\) used in writing the surface can be made by CRT. Changing a representative \(w\) by a multiple of \(v\) leaves (1) unchanged.

To prove it take \(\ell\mid d\) and reduce modulo \(\ell\). The point \(v\) is now on the Fermat boundary, and is nonzero. Choose \(w\) so \(p\ne0,\ D\ne0\). Indeed \(p=3\sum v_i^2 w_i\) cuts out the tangent line, and we need avoid at most six tangent lines by the same proper conic argument, valid in this characteristic. Now (1) in \(\xi,\eta\) has a smooth projective completion of genus one. Exclude its at most three points at infinity, three with \(\eta=0\) and at most six with \(H_\xi=0\), since \(H_\xi\) is not identically zero for \(D\ne0\). By the Hasse bound \(\ell+1-2\sqrt{\ell}\), a point remains for \(\ell>23\). Lift this smooth point by Hensel. In (5) at this point
\[
            K_2\equiv 2p^4 X,\qquad
            K_0\equiv 2n p^5\pmod\ell .
\]
Thus the output really is integral at \(\ell\), regardless of the initial power of \(\ell\) in \(d\).

At every prime not dividing \(d\), one can instead approximate the starting point \(v/d\) arbitrarily closely. Indeed take the plane containing \(v\) and \((1,-1,-1)\). Its normal has the form \((j+k,j,k)\), with \(jk\ne0\), since a vanishing factor would make two coordinates of \(v\) opposite. In this basis \(D=-27j^2k^2(9j^2+14jk+9k^2)\ne0\). The cubic in (1) at \(\eta=0\) has rational root \(3(j+k)\) with the normal oriented as \(v\times w\). At this point (3) extends to the point at infinity of \(\mathcal J_n\), which (4) identifies with \(v/d\). Approach it along the smooth fiber, then perturb into the full birational open while maintaining the desired proximity at that prime.

The local points can be chosen in the birational open of the input plane, since every nonempty open neighborhood in the smooth \(\ell\)-adic surface is Zariski dense, by local coordinates. Weak approximation on the plane gives one rational parameter meeting all the conditions, and an integral primitive column \(f\) by rescaling. Consequently a **single fixed degree-three map** for each admissible \(n\) gives Zariski-dense rational outputs integral at every prime in any prescribed finite set. Other primes in the new denominator remain possible.
