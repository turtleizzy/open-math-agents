# An improved threshold at a fixed rational center

Use the definitions of \(F,J,\|\cdot\|\), row and center in
[the root barrier](Dec29RootBarrier.md). We require the bound on the row
at **all** positive integer moduli.

**Theorem.** Suppose \(n\) is a noncube integer. A row at level \(n\)
with center \(A/D\) and \(\|T(q)\|\ll q^{1+\eta_0}\) for
\[
               \eta_0< \frac{\sqrt{73}-7}{4}=0.386000936\ldots
\]
has \(A/D\in\mathbb Z^3\). In particular its center is an integer solution.

The argument uses several short directions at a single power of a bad
prime. After choosing a subcollection, their scalar lifts have a common
rational linear description. A bound on its denominator gives a final
short direction. This improves the deterministic threshold
\(0.3660254\ldots\) toward the [typical exponent](Dec29SevenLower.md)
\(0.4\). It leaves a gap and gives no construction of a row below the
new threshold for arbitrary admissible \(n\).

## Forbidden configurations

Choose
\[
  \max(\eta_0,0.385)<\eta<(\sqrt{73}-7)/4 .
\]
By [the short-vector price](Dec29RootBarrier.md), along an unbounded
sequence of \(q\) we cannot have
\[
 v\equiv cJ(T(q))\pmod q,\qquad v\cdot(A-DT(q))\ne0,\qquad
                     \|v\|\ll q^{1-\eta}.                    \tag{1}
\]
Indeed the dot product has polynomial size, so the lemma gives
\(q^2\ll\|v\|\|T(qr)\|\) for some positive \(r\ll\log q\).
This contradicts the assumed bound since \(\eta_0<\eta\).

Write the center in lowest terms, enlarging the progression step \(E\)
to include all primes dividing the old denominator. Then
\(DT(g)\equiv A\bmod g\) for every \(g\) prime to \(E\). To see this
use a positive multiple of \(g\) congruent to 1 modulo \(E\), apply
compatibility and cancel the common factors of the old center. We have
\(F(A)=nD^3\) by the congruences on the progression.

Assume a prime \(p\mid D\) exists and after permutation take \(p\nmid A_0\).
Let \(\xi\in\mathbb Z_p^3\) denote the common limit of the local data
\(T(p^h)\), with \(F(\xi)=n\). Put \(W=A-D\xi\) and \(B=p^h\).
By (1) at \(q=B(1+EB)\), \(v=BJ(A)\), we get \(W\cdot J(A)=0\).
In fact this vector is zero modulo \(B\) and a multiple of \(J(T(q))\)
modulo \(1+EB\). Its norm is \(O(\sqrt q)\). Thus the dot product must
vanish for all large \(h\), and dividing by \(B\) and taking the limit
gives the assertion.

Also \(W\cdot J(\xi)\ne0\). Otherwise
[the elimination identity](Dec29BlockEliminate.lean) modulo every \(B\)
forces
\[
              F(A)(F(A)-A_1^3)(F(A)-A_2^3)=0 ,
\]
since \(A_0,W_0\) are units. Each possibility makes \(n\) an integer cube.
Thus
\(R_i=A_0^2\xi_i^2-\xi_0^2 A_i^2\), \(i=1,2\), cannot both vanish, by
taking the dot product with \(W\). Order the two indices so that
\(R_1=p^e u\) with \(u\) a unit and \(r=R_2/R_1\in\mathbb Z_p\).
Write \(s=\xi_0^2/u\).

Consider the lattice
\[
              \Lambda_B=\{(x,y)\in\mathbb Z^2:y\equiv r x\bmod B\}.
\]
The following configuration is forbidden along an unbounded sequence of
\(B\), for any fixed \(\epsilon>0\).
\[
 \begin{gathered}
    g,G>0,\quad (g,E)=1,\quad g\mid G,\quad
    (x,y)\in\Lambda_B,\quad x\ne0,\quad k\equiv G s x\bmod B,\\
    |k|+G\|(x,y)\|\ll (Bg)^{1-\eta},\qquad
    G|x|\ll B^{1-\epsilon}.                               \tag{2}
 \end{gathered}
\]
Here \(g,G,k\) are integers. Use \(q=Bg\) and
\(v=kJ(A)+p^eG(0,x,y)\). This is a gradient multiple modulo \(g\).
Modulo \(B\) it equals \(Gx A_0^2 J(\xi)/u\). By compatibility and the
Chinese remainder theorem it is a gradient multiple modulo \(q\).
Its dot product with \(A-DT(q)\) is congruent modulo \(B\) to \(Gx\) times
the fixed nonzero \(p\)-adic integer \(A_0^2 W\cdot J(\xi)/u\).
This is nonzero modulo \(B\) for large \(B\) by the last bound in (2).
So (1) rules out (2).

## Balanced powers

The slope \(r\) is irrational. Otherwise fix a pair \((x,y)\) with
\(x\ne0\) and \(y=rx\). By one-dimensional pigeonholing choose
\(1\le G\ll\sqrt B\) and \(k\equiv Gsx\bmod B\) with
\(|k|\ll\sqrt B\). This violates (2) with \(g=1\).

There are arbitrarily large powers \(B=p^h\) at which \(\Lambda_B\)
has a basis \(v_0,v_1\) of size \(O_p(\sqrt B)\). Indeed let
\(\lambda_h\) be the length of a shortest nonzero vector in the max norm.
Then \(\lambda_h\ll\sqrt B\) by pigeonholing and
\(\lambda_{h+1}\le p\lambda_h\). If eventually
\(\lambda_h<\sqrt B/(4p)\), consecutive shortest vectors have determinant
of absolute value \(<B\), divisible by \(B\), so all lie on one line.
For a primitive generator \((x,y)\) of this line, a multiple belonging to
\(\Lambda_B\) requires a multiplier divisible by
\(p^{h-v_p(y-rx)}\) for large \(h\). Irrationality makes this valuation
finite, a contradiction. Hence infinitely often
\(\lambda_h\asymp_p\sqrt B\). A shortest vector is primitive in the
lattice and extends to a basis. Adjust the other basis vector by the first
until its coordinate on the first vector's largest axis has absolute value
at most half that largest coordinate. The determinant has absolute value
\(B\), so its other coordinate is \(O_p(\sqrt B)\) too.

Use these powers \(B\) for the remainder of the proof. Set
\[
  L=\frac{1/2-\eta}{\eta},\qquad \alpha=\frac12-L,\qquad
  U=\frac{\eta-L}{1-\eta},\qquad H=1-L .
\]
The [exponent inequalities](Dec29ICNCenterExponent.lean) are
\[
 \begin{gathered}
   0<U<\alpha<L<1/2,\qquad 2U<L,\qquad
   (11/10)\alpha<1-2\eta,\\
   H=\alpha+1/2=(1+U)(1-\eta),\qquad
   1-\alpha=1/2+L=(1+L)(1-\eta).
 \end{gathered}
\]
In particular \(2U<L\) is equivalent to \(2\eta^2+7\eta-3<0\).

## Many directions and their scalar lifts

Take \(1\le j\le J\), for a large fixed integer \(J\) specified below,
and write \((x_j,y_j)=v_0+jv_1\). These vectors have size
\(O_{p,J}(\sqrt B)\) and \(x_j\ne0\) for large \(B\), since \(x_j=0\)
would imply \(B\mid y_j\). For each \(j\) choose an integer
\(Z\equiv s x_j\bmod B\) and \(K=\lfloor B^L\rfloor\). By
[Dirichlet approximation](Dec29RootBarrierDirichlet.lean) take coprime
\(a,d\) with \(1\le d\le K\) and \(k=dEZ-aB\), \(|k|\le B/K\).

If \(d\ge B^\alpha\), choose \(K\le h<K+d\) with
\(ha+\lfloor dZ/B\rfloor\equiv0\bmod d\). Set \(g=G=1+Eh\).
The integer
\[
      k'=\frac{(dZ\bmod B)+h k}{d}
\]
is congruent to \(GZ\bmod B\), and \(|k'|\ll B/d\).
Both \(|k'|\) and \(G\|(x_j,y_j)\|\) are then
\(O(B^{1-\alpha})=O((Bg)^{1-\eta})\), contradicting (2).
Thus \(d<B^\alpha\). Take \(G=Ed\) and let \(g\) be its largest
divisor prime to \(E\). If \(g\ge B^U\), the original \(k\) gives
\[
 |k|+G\|(x_j,y_j)\|\ll B^H\le(Bg)^{1-\eta},
\]
again contradicting (2). In both cases \(G|x_j|\ll B^{1/2+L}\).
Hence for all large \(B\) and every \(j\) we have integers
\[
  1\le G_j\le EB^\alpha,\qquad
  \prod_{\ell\nmid E}\ell^{v_\ell(G_j)}<B^U,\qquad
  |k_j|\ll B^H,\quad k_j\equiv G_j s x_j\bmod B.             \tag{3}
\]
The product runs over primes. The constants in the argument can depend on
the fixed \(J\).

Let \(m\) be the number of prime divisors of \(E\). Choose \(\delta>0\)
so that
\[
       2(U+m\delta)<L,\qquad (11/10)\alpha+\delta<1-2\eta .
\]
Color the indices \(j\) by bins of width \(\delta\) in \(\log_B G_j\)
and in \(\log_B(\ell^{v_\ell(G_j)})\) for each prime \(\ell\mid E\).
All these coordinates lie in \([0,1]\) for large \(B\), so the number of
colors is bounded independently of \(B,J\). Fix \(J\) large enough that
some class contains at least eleven indices. Retain eleven of them and
write \(G_{\min},G_{\max}\) for the extrema in this selection. Then
\(G_{\max}\le B^\delta G_{\min}\). Let \(D_0\) be the product over
\(\ell\mid E\) of the smallest \(\ell\)-part in the selection. Then
\[
                 G_j/D_0\le B^{U+m\delta}.
\]

The integral vectors
\[
              ((G_j/D_0)x_j,(G_j/D_0)y_j,k_j)
\]
satisfy two congruences \(Y\equiv r X,\ Z\equiv D_0 s X\bmod B\).
No cancellation of \(D_0\) modulo \(B\) is used. Every three-row
determinant is divisible by \(B^2\) by column subtraction, and is
\(O(B^{1+2(U+m\delta)+H})=o(B^2)\). Hence all vanish.
As the projections of two distinct indices are independent, the scalar is
a rational linear function of the first two coordinates. Dividing through
gives the [affine law](Dec29ICNCenterDet.lean)
\[
        k_j/G_j=L_0+jL_1,\qquad
        |L_i|\ll_J B^H/G_{\min}.                             \tag{4}
\]
The bounds follow by solving at two distinct selected indices.

## Common denominator and conclusion

Write \(X_i\) for the first coordinate of \(v_i\), and take an integer
\(S\equiv s\bmod B\). Express
\[
      (L_0-SX_0)/B=a'/D',\qquad (L_1-SX_1)/B=b'/D'
\]
with \(D'>0\) and \(\gcd(D',a',b')=1\). Equations (3) and (4) imply
\(D'\mid G_j(a'+b'j)\) at all eleven indices. We claim
\[
                (D')^{10}\mid (J!)^{10}\prod_j G_j .
\]
More generally for \(N+1\) such indices the claim holds with exponent
\(N\). Induct on \(N\), starting with zero. Omit each of the two
endpoints \(i,l\) in turn and apply the induction hypothesis, then
multiply by the omitted \(G_j(a'+b'j)\). Thus \((D')^N\) divides
\(W'(a'+b'i)\) and \(W'(a'+b'l)\) with
\(W'=(J!)^{N-1}\prod_j G_j\). By subtraction and linear combination
it divides \(W'(l-i)\) times both \(a'\) and \(b'\), hence
\(W'(l-i)\) by coprimality. Use \(l-i\mid J!\) to conclude.
This [denominator bound](Dec29ICNCenterDen.lean) gives
\[
  D'\ll_J G_{\max}^{11/10},\qquad
  C_i=D'L_i\in\mathbb Z,\qquad
  M=\max_i |C_i|\ll_J B^{H+\alpha/10+\delta}.
\]

Let \(R=\lfloor B^{1/2-\eta}\rfloor,\ V=\lfloor B^{1-\eta}\rfloor\).
For \((h_0,h_1)\in[0,R]^2\cap\mathbb Z^2\), record
\[
       a'h_0+b'h_1\bmod D',\qquad
       \left\lfloor\frac{C_0h_0+C_1h_1+2RM}{D'V}\right\rfloor .
\]
The number of outcomes is \(O(D'+RM/V)\ll B^{(11/10)\alpha+\delta}
=o(R^2)\). By [pigeonholing](Dec29ICNCenterBox.lean), taking a difference
produces a nonzero \(h\) of norm at most \(R\) with
\(D'\mid a'h_0+b'h_1\) and \(|C_0h_0+C_1h_1|<D'V\).
Put \((x,y)=h_0v_0+h_1v_1\). This nonzero vector lies in \(\Lambda_B\)
and has size \(O(B^{1-\eta})\), so \(x\ne0\). The integer
\(k=(C_0h_0+C_1h_1)/D'\) satisfies \(k\equiv sx\bmod B,\ |k|<V\).
This is (2) with \(g=G=1\), the final contradiction.

The four linked ICN Lean modules verify the exact exponent relations,
the determinant and affine law, the general denominator lemma and the
final finite pigeonhole and congruence. The asymptotic theorem and the
selection of the powers and indices are proved here on paper.
