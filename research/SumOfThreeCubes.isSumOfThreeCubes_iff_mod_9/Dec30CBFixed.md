# Finiteness on every fixed conic of the toric pencil

Fix \(n\in\mathbb Z\setminus\{0\}\) and \(s\in\mathbb Q^\times\).
Consider all integral rows
\[
                    a+b+c=n,\qquad abc=d^3,\qquad d=sc\ne0 .
\]
Only **finitely many rows** can yield even one triple by the
[quadratic pencil](Dec30CBPencil.md). More strongly, there are only
finitely many integer tuples \((a,b,c,d,S,x,y,z)\) with this row and
\[
 \begin{gathered}
 S\ne0,\qquad Sz=nd,\qquad x^3+y^3+z^3=n,\\
                   (na-Sx)(Sy-nb)=S^2(x-y)^2.                    \tag{1}
 \end{gathered}
\]
Primitivity is unnecessary on either side. This includes all hits on
the conic even when the direction is allowed to vary with the row.
It implies that an infinite supply at one level by this pencil would
require infinitely many slopes. It leaves existence of a single hit
open at general admissible levels.

This is a paper proof. It uses Schmidt's Subspace Theorem and Roth's
theorem. The linked Lean modules check the algebraic and divisibility
claims indicated below. In particular there is no Lean claim of a
formalized Subspace Theorem or of the complete finiteness argument.

## Two quadratic equations

Put
\[
 \begin{gathered}
 A=na,\ B=nb,\ C=nc,\ R=nd=sC,\quad P=Sx,\ Q=Sy,\\
 T=A+B=n^2-C,\quad D=A-B,\quad U=P+Q,\quad V=P-Q,\quad b_*=s^3 .
 \end{gathered}
\]
The two quadratics, followed by the original cubic, are
\[
\begin{aligned}
 D^2&=T^2-4b_*C^2, & AB&=b_*C^2,\\
 3(T-U)^2+(3V+D)^2&=4D^2,\\
 U^3+3UV^2&=4(nS^3-b_*C^3).                                     \tag{2}
\end{aligned}
\]
See the [conic identities](Dec30CBConic.lean) and
[Rank.ellipse](Dec30CBRank.lean). In particular bounded \(C\)
gives finitely many possibilities for the row, and then for \(S\)
as \(S\mid R\ne0\), and then for \(U,V\) and the output.

Suppose there are infinitely many tuples. Pass to a sequence with
\(X=|C|\to\infty\). Then \(D/C\to\delta\) on a subsequence, with
\(\delta^2=1-4b_*\). This rational discriminant is
[not a square](Dec30NXTorSquare.lean), by Fermat's theorem at exponent
three. In particular it must be positive and \(\delta\) is irrational.
The second quadratic gives \(P,Q=O(X)\). Thus
\(|x|,|y|\ll X/|S|\ll |z|\).

We can assume \(xy\ne0\). For example if \(x=0\), the pair
\(y^3+z^3=n\ne0\) has only finitely many possibilities by factoring.
Also \(y\ne0\), since \(P=Q=0\) would give \(AB=0\).
The rank identity gives \(A/S=(y^2+s z^2)/y\) and
\(B/S=s z^2/(A/S)\). Now \(C/S=z/s\), so \(n^2=A+B+C\) fixes
\(S\). The other zero case follows by interchanging \(A,B\)
and \(P,Q\).

Write \(s=p/q\) with nonzero integers \(p,q\). A useful
[scale restriction](Dec30CBRank.lean) is
\[
                           S\mid p^2q\,n^4xy .                    \tag{3}
\]
Indeed \(qAB=p S^2 z^2\) and \(p(A+B)+qSz=p n^2\).
From (1),
\[
                  S(Ay+Bx)=S^2(x^2-xy+y^2)+AB .
\]
Consequently \(S\mid q(Ay+Bx)\). Use
\((Ax+By)(Ay+Bx)=(A+B)^2xy+AB(x-y)^2\) to obtain (3).
It follows that \(|S|^3\ll X^2\). In particular \(|z|\gg X^{1/3}\).

## The two limits for the pair sum

Use the [quartic](Dec30CBQuartic.lean)
\[
 \mathcal Q(t,d,m,h)=3(2th^2+(d-t^2)h-4m)^2-4dh(4m-h^3) .
\]
Set
\[
       h=U/C,\quad w=V/C,\quad t=T/C,\quad d_0=D/C,\quad
       m=nS^3/C^3-b_* .
\]
The last two equations of (2) give
\[
 \mathcal Q(t,d_0^2,m,h)=0,\qquad
 2d_0 h w=2t h^2+(d_0^2-t^2)h-4m.                              \tag{4}
\]
Here \(h,w\) are bounded, \(t=-1+O(X^{-1})\),
\(d_0=\delta+O(X^{-1})\), and \(m=-b_*+O(X^{-1})\).
The limiting polynomial factors as
\[
 \mathcal Q(-1,1-4b_*,-b_*,h)=
    16(b_*h-3b_*-h)(3b_*h-b_*-h^3).                              \tag{5}
\]
Its real roots are simple and nonzero. Indeed the cubic factor has
discriminant \(27b_*^2(4b_*-1)<0\).
Substituting \(3b_* /(b_*-1)\) into \(h^3-3b_*h+b_*\) gives
\[
 -b_*(4b_*-1)(2b_*^2-10b_*-1)/(b_*-1)^3 ,
\]
which is nonzero since \(b_*\) is rational and the last quadratic has
nonsquare discriminant \(108\).

Pass to a subsequence with \(h\to h_0\). By the simple root property,
\(h=h_0+O(X^{-1})\), since (5) evaluated at \(h\) is \(O(X^{-1})\).
Equation (4) then gives \(w=w_0+O(X^{-1})\) for some algebraic \(w_0\).
We improve the bound to
\[
                             |S|\ll X^{1/2}.                      \tag{6}
\]

If \(h_0\) is rational, then \(x+y-(h_0/s)z=O(1/|S|)\).
For sufficiently large \(|S|\) the left side vanishes by its fixed
denominator. But then \(z\) divides a fixed nonzero integer after
clearing denominators in \(n=z^3+(x+y)(x^2-xy+y^2)\).
This contradicts \(|z|\to\infty\), so \(S\) is even bounded.

Otherwise \(h_0^3-3b_*h_0+b_*=0\). Using the limiting cubic of (2)
gives \(h_0^2-w_0^2=4b_*\), hence
\[
                         xy-s z^2=O(X/S^2).
\]
The left side lies in \((1/q)\mathbb Z\), proving (6) unless it vanishes.
In the equality case, with \(r=(x+y)/z\), we have
\[
                       r^3-3sr+1=n/z^3.
\]
As \(r\to h_0/s\), a simple irrational algebraic root of the left
side, this forces \(|r-h_0/s|\ll |z|^{-3}\). It is impossible along
an unbounded sequence by [Roth's theorem, Bilu, Theorem 2.1](https://arxiv.org/pdf/0907.2098#page=2).
One may first reduce the fraction. Its reduced denominators are unbounded
since its limit is irrational.

## Rigidity of the integer coordinates

Now \(m=-b_*+O(X^{-3/2})\).
Expanding the square root in the first equation of (2) gives
\[
             D=\delta C+\delta_0+O(X^{-1}),\qquad
             \delta_0=-n^2/\delta .
\]
Since (5) has a simple root at \(h_0\), equation (4) implies
\[
             U=h_0 C+h_1+O(X^{-1/2}),\qquad
             V=w_0 C+w_1+O(X^{-1/2})                              \tag{7}
\]
with algebraic constants. Indeed, retain the terms of degree one
in \(t+1,d_0^2-\delta^2,h-h_0\) in the first equation of (4).
The coefficient of \(h-h_0\) is nonzero and the error is
\(O(X^{-3/2})\). Solve and use the second equation for \(w\).

Apply [Schmidt's Subspace Theorem, Bilu, Theorem 2.2](https://arxiv.org/pdf/0907.2098#page=4)
to the integer vectors \((C,D,1,U)\) and the independent linear forms
with values
\[
          C,\quad D-\delta C-\delta_0,\quad 1,\quad U-h_0 C-h_1 .
\]
Their product is \(O(X^{-1/2})\), with vector height comparable to
\(X\). Thus some nonzero rational linear relation holds infinitely
often. It must involve \(U\), since \(D/C\to\delta\notin\mathbb Q\).
Repeat for \(V\) along that subsequence. Since \(T+C=n^2\ne0\),
on an infinite subsequence both \(U,V\) are rational linear forms
in \(T,C,D\).

The limit \(h_0\) belongs to \(\mathbb Q(\delta)\).
By (5) it must be rational. The linear factor gives this directly.
A real quadratic irrational root of the cubic would supply a second
real root by conjugation, which is impossible.
Hence the \(D\) coefficient of \(U\) is zero. See
[the discriminant and coefficient calculation](Dec30CBLimit.lean).

## The last coefficient

Write
\[
                 T-U=rT+t_1 C,\qquad
                 3V+D=uT+vC+w_1' D
\]
with rational coefficients. The second equation of (2) is now a
homogeneous quadratic identity on the whole conic
\(D^2=T^2-4b_* C^2\). Indeed the infinitely many distinct points
remain distinct projectively, by \(T+C=n^2\). One can substitute
\((T,C,D)=(i^2+b_*j^2,ij,i^2-b_*j^2)\) and use the resulting
binary polynomial. This parametrization covers \(A\ne0\) by taking
\(j/i=C/A\).

If \(w_1'\ne0\), comparing the mixed terms with \(D\) gives
\(u=v=0\). Then \(3(rT+t_1 C)^2=(4-(w_1')^2)(T^2-4b_* C^2)\),
forcing \(r=t_1=0\) since \(b_*\ne0\). This gives \(h_0=-1\),
contradicting \(-3w_0^2-\delta^2=0\) from (2).
Hence \(w_1'=0\). Now \(3w_0+\delta\) is rational.
Equation (4) gives \(\delta w_0\in\mathbb Q\) since \(h_0\ne0\).
As \(\delta^2\in\mathbb Q\), these assertions imply
\(3w_0+\delta=0\). See [the coefficient obstruction](Dec30CBRigid.lean).

The limiting equations (2) now imply
\[
        3(1+h_0)^2=4\delta^2,\qquad
        (h_0-1)(h_0+1)(5h_0-1)=0 .
\]
The choice \(-1\) is impossible. The remaining two force
\(s^3=-1/2\) or \(s^3=-1/50\). Neither is a rational cube.
This [last contradiction](Dec30CBEnd.lean) proves finiteness.
