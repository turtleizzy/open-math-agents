# An integral constraint on conics for the pair norm

Write \(Q(x,y)=x^2-xy+y^2\). For an integer level \(n\) choose \(x,y,z,r,u\in\mathbb Z\) with \(r^2+3u^2=4Q(x,y)\). The project is to impose \(x^3+y^3+z^3=n\) using a conic for which the cubic norm has an explicit square decomposition. Three natural choices of \((r,u)\) are
\[
      (x+y,x-y),\quad (x-2y,-x),\quad (y-2x,y).
\]
One can also allow either sign on each coordinate.

Use rational parameters \(d,T,p\) with \(p\ne0\). Write \(P=n-d^3\) and impose
\[
\begin{split}
 3T^2+4Pz+d^4+8nd&=0,\qquad p^2=(x+y)P,\\
 pr&=3d^2z-d^3-2n,\qquad pu=T(d-z).                       \tag{1}
\end{split}
\]
The two last right sides are quadratic and cubic in \(T\) after eliminating \(z\). Here is the reason for this choice. Direct expansion gives
\[
 (3d^2z-d^3-2n)^2+3T^2(d-z)^2-4P(n-z^3)
       =(d-z)^2(3T^2+4Pz+d^4+8nd).
\]
In (1) the first two terms sum to \(4p^2 Q(x,y)=4P(x^3+y^3)\), and \(P\ne0\). This proves the target equality. [Lean definition and soundness](Dec26LineNorm.lean)

**All three parameters are integral.** Indeed
\[
 (3d^2z-d^3-2n)^2=(x+y)r^2(n-d^3)
\]
is monic of degree six after moving the right side to the left. Now \(p^2\) and \(3T^2\) are integers. The squares of the respective reduced denominators divide 1 and 3. [Lean monic equation](Dec26LineSextic.lean) and [integrality](Dec26LineNorm.lean)

**If \(r=\pm(x+y)\) then \(n\) is even.** Suppose \(n\) is odd. If \(d\) is odd, then \(P\) is even, so \((3T)^2\equiv-3d^4\equiv5\bmod8\) by the conic equation. Thus \(d\) is even. The left side of the sextic is now four modulo eight, whereas the right side is \((x+y)^3P\) with \(P\) odd, impossible. The conic is needed here. For instance \(x=y=z=d=1,\ n=3,\ r=2\) satisfies the sextic. [Lean parity proof](Dec26LineSextic.lean)

**If \(3\mid n,\ 9\nmid n\) then \(3\mid u\).** The three cubes must be units with identical residue modulo nine. Thus \(x+y\) is a unit at three. If \(3\mid p\), then \(9\mid P\), whence \(3\mid d\) and \(9\mid n\), impossible. Therefore \(d\) is also a unit at three. Reducing the conic modulo three gives \(d^3(d-z)=0\) there, so \(3\mid d-z\). The last equation forces \(3\mid u\).

Consequently all three displayed choices fail at odd \(n\) divisible by three exactly once. This includes \(3\), which has the obvious integer triple, so there is no implication against the original conjecture. The second choice does reach some odd levels. For example
\[
 (n,x,y,z,r,u,d,T,p)=(575,8,-1,4,10,-8,-10,60,105)
\]
satisfies (1). [Lean proof and example](Dec26LineRotate.lean)

This leaves open what can be done with other integral representations of \(4Q(x,y)\), or with other conics. No assertion of necessity of (1) for arbitrary integer solutions is made.
