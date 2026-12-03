# A cubic-field reflection with rational and integral returns

Let \(\theta=\sqrt[3]{2}\). For every hard level \(n=3k\), with \(3\nmid k\), put \(\alpha=\sqrt[3]{k}\). The compositum \(\mathbf Q(\theta,\alpha)\) has two explicit integral points on \(x^3+y^3+z^3=n\):
\[
 \alpha(2,-1,-\theta^2), \qquad \alpha(-\theta,\theta^2,1).
\]
They lie on an ordinary line through the boundary point \([-\theta:1:1:0]\). At the distinguished place over three, both reduce to the singular ruling of the integral cone model, and their finite labels are opposite. The normal closures of both cubic fields locally embed in \(\mathbf Q_3(\theta,\zeta_3)\) because the three unit cube classes in \(\mathbf Q_3\) are represented by \(1,2,4\). The residue of \(\alpha\) is \(\epsilon=k\bmod3\). The construction below explains the reflection and gives rational and integer return points at quantitative families of squarefree original levels. [Cone model and definition of the labels](pure_cubic_cone_chords.md)

## A fixed field and a rational return

Take ordinary integers \(v,c\) with \(v\equiv c\ne0\bmod3\), and set \(n=v^3-4c^3\). Then \(n/3\equiv-c\bmod3\). Start at \(B=(-2c,v,\theta^2c)\) and put \(V=(-\theta,1,1)\). Along the line in this direction one has the exact identity
\[
 F(B+tV)-n=3(v-\theta^2c)t(t+v+\theta^2c),\qquad F(x,y,z)=x^3+y^3+z^3 .
\]
The ordinary third point with \(B\) and the point at infinity in direction \(V\) is
\[
 C=(\theta v,-\theta^2 c,-v).
\]
The two finite roots are distinct and the quadratic coefficient is nonzero since \(\theta^2\notin\mathbf Q\) and \(c\ne0\). All coordinates of \(B,C\) are algebraic integers in the single field \(\mathbf Q(\theta)\). In the cone coordinates \(U=(x+y+z)/(\theta+1)\) is integral for both points because their coordinate sums vanish modulo \(\theta+1\). They reduce to triples of equal units \(c\) and \(-c\) respectively. With the cone coordinate \(w=1\), their singular labels \(w/x\) are \(c,-c\). The introductory construction is the homothety by \(\alpha\) of the instance \(v=c=-1\).

The coordinate \(z=-v\) of \(C\) is already an ordinary integer. On this fiber put
\[
 x=\theta v,\quad y=-\theta^2c,\quad
 a=x^3=2v^3,\quad b=y^3=-4c^3,\quad e=xy=-2vc.
\]
Use the flex \([1:-1:0]\) as the origin of \(x^3+y^3=(a+b)w^3\). The tripling \([3](x,y)\) on this curve has rational affine coordinates \(N_1/D,N_2/D\) given by
\[
\begin{aligned}
 N_1&=a^3+6a^2b+3ab^2-b^3,\\
 N_2&=-a^3+3a^2b+6ab^2+b^3,\\
 D&=3e(a^2+ab+b^2).
\end{aligned}
\]
Indeed the tangent residual is \((x(a+2b)/(a-b),-y(2a+b)/(a-b))\). Interchanging its coordinates gives \([2](x,y)\). Join this point to \((x,y)\) and interchange the coordinates of the third point to obtain the displayed formulas. Here \(a\ne b,\ a+b\ne0,\ e\ne0,\ D\ne0\) by the irrationality of \(\theta\) and \(\theta^2\), and by the positive definiteness of \(a^2+ab+b^2\). For a direct verification, \(e^3=ab\) gives \(N_1^3+N_2^3=(a+b)D^3\). Thus \((N_1/D,N_2/D,-v)\) returns to an ordinary rational triple on the original \(n\) by plane chord operations. It also equals the elliptic group trace of the three conjugate points. Over the splitting field \( (x,y)\mapsto(\zeta_3 x,\zeta_3^2 y)\) has no geometric fixed point on the smooth projective cubic. It is translation by a point of order three, since any automorphism whose origin-fixing part differs from the identity has a fixed point by surjectivity of the corresponding nonzero isogeny. The sum of the three translates is therefore the tripling.

The rational triple is integral at three. Write \(b=a+3f\). Cancel a factor nine from all three entries \(N_1,N_2,D\) to get
\[
 a^3+3a^2f-3f^3,\qquad
 a^3+6a^2f+9af^2+3f^3,\qquad
 e(a^2+3af+3f^2).
\]
The reduced denominator is a unit at three since \(3\nmid ae\).

For squarefree \(n\), this particular tripling is globally integral only for \(n=\pm3\). Indeed \(v,c\) are coprime. Every odd prime dividing \(vc\) divides precisely one of \(a,b\), hence divides \(D\) but not \(N_1\). Also \(v\) must be odd, since otherwise \(4\mid n\). If \(c\) is even and \(v\) is odd, then \(v_2(a)=1,\ v_2(b)\ge5\), so \(v_2(N_1)=3\) and \(v_2(D)=3+v_2(c)>3\). This forces \(|v|=|c|=1\) and \(v=c\) under the hard congruence. For these two inputs the trace gives the integral triple \((-v,-v,-v)\).

## An integral return after changing the third coordinate

For the same \(v,c\), set \(Q=20v^2-100vc+161c^2=5(2v-5c)^2+36c^2\). If \(Q=j^2\) for an integer \(j\), then \(j\equiv c\bmod2\) and the original level has the ordinary integer triple
\[
 \left((c+j)/2,\ (c-j)/2,\ v-5c\right).
\]
For \(c\ne0\) the square condition is necessary and sufficient with the two prescribed data \(x+y=c,\ z=v-5c\), by expanding the cubes. The condition can succeed even where the global denominator of the trace is greater than one.

One can obtain such inputs by intersecting the cubic threefold \(x^3+y^3+z^3=v^3-4c^3\) with the plane spanned by the rational line \(x=-y,\ z=v,\ c=0\) and the point \((4,-5,4,-1,-1)\). Write the five coordinates as \((a+4w,-a-5w,b+4w,b-w,-w)\). Removing the line \(w=0\) leaves
\[
 -a^2+5b^2-9aw+15bw=0 .
\]
Parametrizing from \(a=b=0\) gives \(w=-s^2+5t^2\) and \((a,b)=(s,t)(9s-15t)\). In particular
\[
\begin{aligned}
 v&=s^2+9st-20t^2,& c&=s^2-5t^2,& j&=9s^2-30st+45t^2,\\
 x&=5s^2-15st+20t^2,& y&=-4s^2+15st-25t^2,& z&=-4s^2+9st+5t^2 .
\end{aligned}
\]
These are ordinary integral polynomial identities in two arbitrary integers. Both \(j^2=Q\) and \(x^3+y^3+z^3=v^3-4c^3\) hold exactly. This integral mark comes from the rational conic. Its derivation differs from the elliptic trace on \(z=-v\).

## How many hard squarefree levels have these returns

For the rational trace, take \(v=c+3s\) and use the binary cubic \(F_3=(c+3s)^3-4c^3\). It has nonzero discriminant, and \(F_3(1,0)=-3\) with the variables ordered \((c,s)\). For the integral return take the binary sextic \(G(s,t)=v(s,t)^3-4c(s,t)^3\). It satisfies \(G(1,0)=-3\) and \(3\mid G(s,t)\) for all \(s,t\). The quadratics \(v,c\) have no common projective zero. The degree-two morphism \(v/c\) has at most two branch values with field degree at most two over \(\mathbf Q\) because their set is Galois-stable. Each of the three roots of \(T^3-4\) has degree three and so is unramified. Therefore \(G\) has six distinct geometric projective roots. Equivalently, the discriminant of \(G(s,1)\) is \(26439109866986029056000000\). The value \(-3\) for each form excludes any fixed prime-square divisor. Every squarefree value is divisible by three exactly once and has \(v\equiv c\ne0\bmod3\).

Stewart and Xiao's Theorem 1.1 counts distinct squarefree values of a separable integral binary form of degree three or six with no fixed prime-square divisor. Applied here it gives \(\gg X^{2/3}\) distinct squarefree hard levels \(|n|\le X\) with both cubic-field marks and a rational triple having integer third coordinate and 3-integral other coordinates. At least \(\gg X^{1/3}\) distinct squarefree hard levels additionally have the ordinary integral return on the conic. Either sign of each level is available by negating all cubic coordinates. These estimates leave the square test and the existence of input parameters for a prescribed \(n\) open. [Stewart and Xiao, Theorem 1.1](https://doi.org/10.4171/rmi/1213)

The reflection, finite residue table, trace cube identity, cancellation at three, square parity, integral-return theorem and conic identities were checked in Lean. The chord group law argument, separability and application of the squarefree-values theorem are mathematical deductions outside that module. [Lean certificate](PureCubicOppositeLabel.lean)
