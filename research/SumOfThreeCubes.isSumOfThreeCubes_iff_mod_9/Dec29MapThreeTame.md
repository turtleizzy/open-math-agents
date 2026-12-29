# A test at three for regular maps of three-cube surfaces

Let \(a,b\ne0\) be rational numbers. Suppose \(f:U_a\to U_b\)
is dominant and regular over the rationals. Let \(D\) be the reduced
coordinate degree and \(m\ne0\) the integer multiplier of the induced
map on the elliptic curve at infinity. Use the representatives
\[
        e=v_3(a)\bmod3,\qquad g=v_3(b)\bmod3,\qquad 0\le e,g\le2.
\]
Then
\[
        g=2\quad\text{or}\quad 3\nmid Dm
         \qquad\Longrightarrow\qquad e=g,\quad 3\nmid Dm.           \tag{1}
\]

In particular there is no dominant regular map over \(\mathbb Q(T)\)
from \(U_{T^2}\) to \(U_T\). Such a map would specialize outside
finitely many rational parameters, preserving dominance by a
nonzero Jacobian minor. Take \(T=9h\) with \(h\) prime to three.
Then \(e=1,\ g=2\), violating (1).

At a fixed level \(b\) outside the cube classes of \(1,3,9\), the
[conic restriction](Dec29MapThreePencil.md) gives \(3\nmid D\)
and restricts \(a\) to the classes of \(b,b^2\). If \(g=2\),
only the class of \(b\) remains. If \(g=1\) and the class of \(a\)
is that of \(b^2\), then \(3\mid m\). This last case is left open.
The result does not preclude an isolated integer point at any
admissible level.

## Integral coordinates

Scale the two levels separately by rational cubes so the valuations
are exactly \(e,g\). Work over a finite extension of \(\mathbb Q_3\),
with \(s_a^3=a,\ s_b^3=b,\ c^3=1/4,\ \lambda^4=3\).
Use \(v_3(3)=1\). On the source put
\[
   u=\lambda^2(x+y)/s_a,\quad v=\lambda(x-y)/s_a,\quad
   t=(z+c(x+y))/s_a.
\]
Use the same change with \(s_b\) on the target. The common equation is
\[
 H=t^3+c^2u^2t-c\lambda^2ut^2+uv^2/4=1 .
\]
By [integral reduction](Dec29AGITransfer.md), all three transformed
outputs have integral coefficients after reduction to \(t\)-degree
at most two. The homogeneous forms of highest degree give a
nonconstant map on the special boundary. In particular the first
output has nonzero reduction since \(u=0\) on the boundary is finite.

We will show that the map on
\[
                   t^3+u^2t+uv^2=1
\]
over the residue field \(k\) has the form
\[
                   (U,V,T)=(uA,V,At+B),\qquad A,B,V\in k[u,v].    \tag{2}
\]
In particular \(A\ne0\). Here \(T\) denotes the last output, separate
from the indeterminate in the application above.

Write the ordinary input variables as
\(P=x+y,\ Q=x-y,\ S=x+y+z\). For each ordinary output combination
\(P',Q',S'\) use a polynomial in \(P,Q,S\) of \(S\)-degree at most two.
Write
\[
 U_*=\lambda^2 P'/s_b,\quad V_*=\lambda Q'/s_b,\quad
 L_*=S'/s_b,\quad T_*=L_*-\delta U_*,\quad
 \delta=(1-c)\lambda^{-2}.
\]
Here \(v_3(\delta)=-1/6\) since \(v_3(1-c)=1/3\).
For the three expressions \(U_*,V_*,L_*\) use shifts \(o=2,1,0\),
respectively. Each monomial \(P^{i-j}Q^r S^j\), \(0\le j\le2\),
with rational coefficient of valuation \(n\) becomes a scalar times
\[
                          u^{i-j}v^r(u+t/\delta)^j .
\]
Twelve times the valuation of its scalar equals
\[
           12n+4(e(i+r)-g)-6i-3r+4j+3o.                            \tag{3}
\]
For fixed \(i,r,o\), these weights are distinct for distinct \(j\).
Looking at the term \(u^i v^r\) without \(t\) thus bounds every
weight from below by zero for \(U_*,V_*\) and by \(-2\) for \(L_*\).
All powers of \(t\) in the reductions of \(U_*,V_*\) therefore
disappear. In \(T_*\) only degree at most one in \(t\) survives.

At each \(i,r\), terms of weight zero in \(U_*\) and of weight
\(-2\) in \(L_*\) must match after dividing \(L_*\) by \(\delta\),
since \(T_*/\delta\) reduces to zero. Suppose their indices are
\(j,j'\). Then \(j'-j\equiv1\bmod3\) by (3). In particular \(i>0\).
The coefficient of \(u^{i-1}v^rt\) in the reduction of \(T_*\) is
\(j'-j\) times the corresponding scalar of \(U_*\) after reduction.
All other contributions to the linear term vanish. This gives (2).
See [Weights](Dec29MapThreeWeights.lean).

Two numerical consequences of (3) will be used.

* If \(B(0,0)\ne0\), then one term with \(i=r=j=0\) must have
  weight zero for \(L_*\) or weight two for \(U_*\). Indeed these
  two weights after subtracting two from the latter are distinct
  modulo twelve. Neither is possible if \(g=2\). For \(g=1\) a
  constant of valuation zero in \(P'\) can contribute.
* If \(V(0,v)\) has a nonzero coefficient at \(v\), the term with
  \(i=j=0,\ r=1,\ o=1\) has weight zero, so \(e=g\).

## The two equations

Substitution into the special surface gives the polynomial identity
\[
           A^3+B^3+uA(V^2-A^2v^2+uAB)=1.                           \tag{4}
\]
The logarithmic two-form in the common coordinates is
\(du\wedge dv/H_t\). Its residues at infinity agree on source and
target, and the pullback is \(Dm\) times this form. Indeed the
normal pole order is \(D\) and the map on the elliptic boundary
pulls back the invariant differential by \(m\). This is the
[logarithmic form argument](regular_map_denominators.md) on the
common surface. The rescalings do not change the boundary map in
projective coordinates. Reduce the equality at the generic point
of the special fiber, where \(H_t=u^2\) and the target partial
is \(U^2\ne0\). Equivalently one may first multiply away these
denominators and substitute \(H_t\,dt=-H_u\,du-H_v\,dv\).
The result is
\[
           \operatorname{Jac}_{u,v}(uA,V)=\overline{Dm}\,A^2.       \tag{5}
\]
Both identities are in \(k[u,v]\), since the special equation is
monic in \(t\).

## The axis and the Jacobian

The full implication from (4), (5) and the two small-coefficient
tests to (1) is [checked in Lean](Dec29MapThreeCondition.lean),
including the Jacobian calculation below. The geometric and
valuation steps producing the hypotheses are paper arguments.

Write a subscript zero for evaluation at \(u=0\). By (4)
\(1-A-B=uJ\) and
\[
                     A(V^2-A^2v^2+uAB)=u^2 J^3.                   \tag{6}
\]
If \(A_0\ne0\), then \(V_0=\pm A_0v\). Change the sign of \(V\)
if necessary and write \(V=Av+uS\). Cancel \(u\) in (6) and set
\(u=0\) to get \(A_0^2(2v S_0+B_0)=0\). Hence \(B(0,0)=0\),
\(A(0,0)=1\) and \(V_0\) has linear coefficient \(1\) or \(-1\).
At the origin (5) gives \(\overline{Dm}=\pm1\).
[Axis](Dec29MapThreeAxis.lean) · [Tame](Dec29MapThreeTame.lean)

Suppose \(A_0=0\). Then \(B_0=1\) and \(u^2\mid A\).
For the divisibility, suppose \(A=uR\) with \(R_0\ne0\).
Equation (6) successively gives \(V=uS,\ J=uL\) and
\(S_0^2-R_0^2v^2+R_0=0\). Consequently
\[
             (1+R_0v^2+S_0 v)(1+R_0v^2-S_0 v)=1
\]
in characteristic three. Both factors must be constant, forcing
\(R_0=0\). [Branch](Dec29MapThreeBranch.lean) · [Split](Dec29MapThreeSplit.lean)

It remains to prove \(\overline{Dm}=0\) on this branch.
Suppose otherwise and use \([P,Q]=u\operatorname{Jac}_{u,v}(P,Q)\).
Its order at \(u=0\) is at least the sum of the orders of \(P,Q\).
Put
\[
 W=A+B-1,\quad G=u^2+uv^2,\quad
 \Delta=[U,V],\quad r=\operatorname{ord}_u U,\quad l=\operatorname{ord}_u V.
\]
Both orders are finite by (5), \(r\ge3\), and
\(\operatorname{ord}_u\Delta=2r-1\). Equation (4) gives
\[
                  W^3+U^2(1+W)+UV^2=A^3 G.
\]
Thus \(u\mid W\). Taking brackets with \(U\) and \(V\) gives
\[
\begin{aligned}
 2UV\Delta &= U^2[W,U]-A^3[G,U],\\
 2U(1+W)\Delta &= A^3[G,V]-U^2[W,V]-V^2\Delta .
\end{aligned}
\]
[Jacobian](Dec29MapThreeJacobian.lean) · [Differentiate](Dec29MapThreeDifferentiate.lean)

* If \(2l\le r\), the cube equation gives \(u^l\mid W\).
  The left side of the first bracket equation has order \(3r+l-1\).
  Both right terms have larger order, at least \(3r+l\) and
  \(4r-2\) respectively.
* If \(2l>r\), the cube equation gives \(u^{\max(0,r-l)}\mid W\).
  The left side of the second bracket equation has order \(3r-1\).
  On the right the three terms have orders at least
  \(3r-2+l,\ 2r+\max(0,r-l)+l,\ 2l+2r-1\),
  respectively, all larger than \(3r-1\).

This contradiction finishes the proof of (1).
[Order](Dec29MapThreeOrder.lean) · [Bounds](Dec29MapThreeCosts.lean)
