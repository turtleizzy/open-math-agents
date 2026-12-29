# Translating the first pole excludes every genus-one base

Suppose again that a triple over \(\mathbf Q(N)\) on a parameter line has cubic sum \(N\) and exactly two geometric poles, conjugate over the quadratic field \(L=\mathbf Q(B)\) over \(\mathbf Q(N)\).

**Theorem.** The endpoint morphism \(\varphi:B\to E\) from [the elliptic quotient argument](Dec29ICNTorus.md) has ramification index at least **four** over any of \(N=0,\infty\) that does not split in \(L\). Here nonsplitting includes ramification in \(B\to\mathbf P^1_N\). In particular \(B\) cannot have genus one. This rules out the [three explicit elliptic models](Dec29ICNTorusGenusOne.md) as moving two-pole formulas, even at their exact norm-compatible scalings.

The extra local step is to translate the Laurent variable to a pole of a first coefficient ratio and keep the Jacobian factor introduced by the translation. The [order of a pole of that ratio](Dec29ICNTorusPole.lean), [translated order relation and strict integer bound](Dec29ICNTorusPackets.lean) are checked in Lean. The series, differential and geometric arguments are on paper. The result concerns identities over the varying level, with no consequence excluding an integer triple at an isolated level.

## The central weight

Keep \(t=(s-a)/(s-b)\) for the conjugate poles \(a,b\), and \(m\) for their common maximum order. At the nonsplit place, work over algebraic constants in the local series field and choose \(T\) so \(N=\kappa T^e\) with \(e=\pm1\) or \(\pm2\), \(\kappa\ne0\). Before cube-root scaling the coefficients are Laurent series with **integer** exponents in \(T\). The local involution preserves valuations and interchanges \(t\) and \(1/t\). Put \(U=(x,y,z)\) for the original triple. Let \(a_i\) be the minimum valuation among the three coefficients of \(t^i\). Then \(a_i=a_{-i}\), and
\[
       a=\min_i a_i < e/3,\qquad
       g(\lambda)=\min_i(a_i+i\lambda)\le a .
\]
Indeed \(3a\le e\) by the level identity, and \(3\nmid e\).

At every break, the initial vector is a scalar Laurent polynomial times a constant Fermat point, since it has cubic sum zero and there is no nonconstant rational map from a line to a smooth elliptic curve. All these directions agree, including the two ends, by shared leading coefficients of adjacent faces. The endpoint value is \(O=(1:-1:0)\) by the earlier theorem. In particular the leading vector at weight zero is
\[
                           T^a(A(t),-A(t),0).
\]
The least and greatest exponents of \(A\) are opposites. Write \(T^{a+d}B(t)\) for the leading term of \(z\), with \(d>0\) an integer. If \(z\) vanished identically the remaining pair would map the line nontrivially to a genus-one curve, impossible.

Let \(D=t\partial_t,\ \partial=T\partial_T\), and let \(V=U/N^{1/3}\). As in the [cross determinant argument](Dec28PoleSlope.md),
\[
       DV\times\partial V=H(T)(V_1^2,V_2^2,V_3^2).                   \tag{1}
\]
The factor is Laurent in \(t\) by taking the dot product with \(V\), then constant in \(t\) by comparing both extreme powers in the three components. At \(t=\infty\) let \(v\) be the coefficient vector of \(t^m\) in \(V\). The second component gives
\[
          H=-m(v_1/v_2)^2\,\partial(v_3/v_1).
\]
The endpoint \(v\) specializes to \(O\), and \(z/x\) is a uniformizer of \(E\) at \(O\). Hence \(H\ne0\), with order \(h\) equal to the ramification index of \(\varphi\) here. Write
\[
                   q=e/3-a,\qquad b=3q=e-3a.
\]
Comparison of the second component in (1) gives \(d\le h\) and
\[
             b A\,D B-(b-3d) B\,D A=c A^2                         \tag{2}
\]
for some constant \(c\), possibly zero.

In fact \(A\) cannot be constant. Otherwise \(V_1=C T^{-q}(1+O(T))\) with \(C\ne0\) constant. Set \(S=T(1+O(T))^{-1/q}\) using exactly the unit in this expression, so \(V_1=C S^{-q}\). These changes have coefficients Laurent in \(t\), and their inverse series exist recursively, since the linear term of \(S\) is \(T\). Use \(t\partial_t\) at fixed \(S\) and \(S\partial_S\) in (1). The factor on the right is multiplied by \(S\partial_S T/T=1+O(S)\). Its leading coefficient is still a nonzero constant in \(t\) at order \(h\). Thus the second component forces
\[
             -q V_1(t\partial_t V_3)=H(T)\frac{S\partial_S T}{T}V_2^2
\]
with \(S\) fixed in the \(t\)-derivative. After dividing by \(-q V_1\), the right side has a nonzero constant in \(t\) as its leading coefficient at order \(h-q\). No coefficient of \(t\partial_t V_3\) can have nonzero constant term. This proves the assertion.

As \(A\) has both positive and negative powers, it has a nonzero root over the algebraic constants. Necessarily \(d<q\). Equality is excluded by \(3\nmid e\). If \(d>q\), the leading term of
\[
             (x+y)(x^2-xy+y^2)=\kappa T^e-z^3
\]
would exhibit \(3A^2\) as a divisor of a nonzero constant in the Laurent polynomial ring, impossible.

## A pole away from both ends

Let \(f=B/A\). Then
\[
                 b\,Df+3d f\,DA/A=c.                               \tag{3}
\]
Since \(A\) has a pole at both ends, \(f\) has no pole there. For example if \(A\) has degree \(M>0\) and \(f\) a pole of order \(p>0\) at infinity, the leading coefficient would be multiplied by \(bp+3dM\ne0\). Use inversion at zero. If \(f\) had no other pole it would be constant, and (3) would force \(A\) to be a monomial, already excluded.

Take a pole at \(\gamma\ne0,\infty\) of order \(p>0\). Let \(\ell>0\) be the multiplicity of \(\gamma\) in \(A\), so \(B\) has multiplicity \(\ell-p\). Comparing the leading polar terms in (3) gives
\[
                  b p=3d\ell,\qquad
                  \frac{d}{p}=\frac{q}{\ell}.                      \tag{4}
\]

## Translation towards that pole

Expand the original series about \(t=\gamma\). Their Taylor coefficients in \(t-\gamma\) have integer \(T\)-orders, bounded below uniformly, since the original \(t\)-exponents form a finite set and \(\gamma\ne0\). Substitute
\[
                t=\gamma+T^\mu v,\qquad \mu>0 .
\]
For small \(\mu\), the three initial terms have orders
\[
             a+\ell\mu,\quad a+\ell\mu,\quad
             a+d+(\ell-p)\mu
\]
and respective \(v\)-degrees \(\ell,\ell,\ell-p\), each a single term. Follow them up to \(\mu_*=d/p=q/\ell\). Any first earlier tie comes from a strictly smaller Taylor exponent, so there are only finitely many possible first ties. If no earlier tie occurs, at \(\mu_*\) all three orders equal \(e/3\). Their initial polynomials have cube sum \(\kappa\), yet each has zero constant term, since the Taylor coefficient at exponent zero had integer \(T\)-order. This is impossible.

At the first earlier tie \(\mu=r/s\) in lowest terms, \(r,s>0\), write \(A_1,-A_1,B_1\) for the three initial polynomials. The sign follows from the leading cubic sum and the unchanged highest terms. Their degrees are still \(\ell,\ell,\ell-p\), but at least one has acquired a lower term. Put
\[
           q_1=q-\ell\mu,\qquad d_1=d-p\mu .
\]
Both are positive, with \(d_1/q_1=d/q\). Use \(v\partial_v\) and \(T\partial_T\) at fixed \(v\) in (1). The first operator is \(T^\mu v/t\) times the previous \(D\), and the second adds a multiple of the first to the previous \(\partial\). Thus the new factor has order \(h+\mu>d_1\). The right side contributes zero at the leading order of the left side in the second component. After division by \(q_1/q\) the leading equation is exactly
\[
       b A_1\,v B_1'=(b-3d)B_1\,v A_1'.                             \tag{5}
\]

Let \(m_1,j\) be the least exponents in \(A_1,B_1\) respectively. Comparing lowest coefficients gives \(bj=(b-3d)m_1\). Thus \(m_1<\ell\), since otherwise (4) gives \(j=\ell-p\) and there was no tie. Integer orders give
\[
                   s\mid\ell-m_1,\qquad s\mid\ell-p-j .
\]
Consequently
\[
      v_0=(\ell-m_1)/s,\qquad k=(p-m_1+j)/s
\]
are integers with \(b k=3d v_0\). Here \(v_0>0\), so \(k>0\), and \(3\mid k\) since \(3\nmid b\). But \(m_1\ge j\) and \(1/s\le\mu<d/p\), whence
\[
                            3\le k\le p/s<d\le h.
\]
This proves the asserted ramification bound with no limit on the pole degree.

## Genus one

In genus one the nonconstant endpoint morphism is unramified. As shown in the [rational origin argument](Dec29ICNTorusGenusOne.md), after choosing the origin all points over \(0,\infty\) lie in \(B[3]\). Both fibers cannot split, since four distinct rational three-torsion points would force all of \(B[3]\) to be rational, impossible by the Weil pairing. Thus the new bound excludes genus one. In higher genus a ramified fiber of \(B\to\mathbf P^1_N\) above \(0\) or \(\infty\) has a point with odd endpoint ramification index (the local involution negates the uniformizer), hence at least five. An unramified nonsplit fiber contributes at least six to the total ramification of \(\varphi\).
