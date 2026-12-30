# A missing top coefficient must persist through the next run

**Paper theorem.** Work in a string of pure cubic changes in the limiting setup of [Switch](Dec30IXSwitch.md), with a fixed degree bound \(D_*\). A pure cubic change means that the cross is a scalar times a power of its cubic axial factor. Discard a bounded number of runs at each end as in [Width](Dec30IXWidth.md), including enough for all neighboring runs used below. The prices then alternate. Use consecutive laws
\[
                          Z,\quad A,\quad P,\quad R
\]
of degrees \(z,d,a,b\), respectively, with \(Z,P\) of zero price. A step is the passage from \(A\) to \(R\) through \(P\).

Every string of more than \(4D_*+2\) steps in this interior has a step satisfying **all** of the following in scaled leading reduction.

* The positive degrees drop strictly, \(b<d\). The terminal denominator \(D_A\) is active and has strictly positive \(Y\)-order. The terminal residual \(F_A\) has an active \(X^d\) term.
* The terminal denominator \(D_Z\) is a pure \(X\)-power. The order of the coefficient of \(X^z\) in the terminal \(F_Z\) is at least the length \(E_A\) of the entire run of \(A\). In particular the initial and terminal supports of \(A\) obey the two linear identities (5) below.
* The multiplicities \(g,f\) of the cubic at entry to and exit from \(A\) satisfy the coverage and slope constraints (6)–(7) below.

In addition **every** zero-price run in this interior has pure powers for both its initial and terminal denominators. These conclusions sharpen the outside-order restriction of Width, including when some terminal orders of \(\Phi=(Y D,F)\) are one. Here \(D=\bar D\) and \(F\) is the normalized residual as in [Tent](Dec30IXTent.md).

## Projections through a zero-price run

Write \(m=a-1,\ \lambda=a/2-3/4,\ L=a/2-1/4\). Let the three change multiplicities from \(Z\) through \(R\) be \(g,f,e\). Thus
\[
                    3g=z+d-1,\qquad 3f=a+d-1,\qquad 3e=a+b-1 .
\]
Write \(k,u\) for the initial \(Y\)-order and terminal \(X\)-order of \(F_P\). The bounds of Switch give
\[
       a\ge6,\quad 2k>a,\quad 3k\le f+a+1,\quad
       2u\ge a,\quad 3u+1\le e+a,\quad f\le m,\quad e\le a.        \tag{1}
\]
Here the strict conditions \(k>a/2+1/4,\ u>a/2-1/4\) and the two integer inequalities first give \(a\ge5\). The leading terminal \(D_P\) is nonzero by Presence, and \(F_R\) has an active term with \(X\)-index zero by Width and (8) of Switch. Therefore \(3u-a+1\le m\) even if \(e=a\). Indeed in this boundary case the two products of the outgoing cross must have the same \(X\)-order at most \(m\), because its order \(e\) exceeds that of \(D_P F_R\). The \(X\)-order of \(F_P D_R\) is at least \(3u-a+1\) by (8) of Switch. This excludes \(a=5\).

By [Presence](Dec30IXPresence.md), both endpoint denominators of \(P\) are active. By Width its initial one is a pure \(Y^m\). Let \(E\) be the length of \(P\), and \(H(t)\) the order of \(\Phi_A(X,p^tY)\) as in Tent. Let \(x\) denote the forward coverage into \(P\) and \(y\) the backward coverage there. The following law \(R\) has initial \(X\)-index zero by Width and positive \(X\)-order of its denominator by (8) of Switch. Thus the backward projection through \(P\) gives \(ey=LE\) as in [Hinge](Dec30IXHinge.md). Since \(k<m\) from (1), the incoming determinant has \(Y\)-order \(f\ge k\), with equality if the terminal \(D_A\) has order zero there.

We have \(H(E)\le E\) by Width. Suppose \(H(E)=E\). Then the terminal \(D_A\) has a pure \(X\) coefficient by Width, and the projected first component of \(A\), after removing this order, is proportional to \(Y X^{d-1}\). The projected residual at the same order is \(X^{d-1}\) times a linear form, possibly zero. In the determinant against the terminal pair of \(P\), remove \(YX^{d-1}\). The term of \(X\)-order \(u\) of \(F_P\) survives since \(D_P\) has \(X\)-order at least \(u+1\) by the zero-price inequality in Switch. This gives a nonzero normalized determinant. Hence \(fx=(\lambda+1)E\) by the content formula of Tent. Since \(f\ge k>\lambda+1\), we have \(x<E\). Thus the transported cross at the terminal endpoint is a pure \(X\)-power, contradicting the survival of that term with \(u<a\).

We conclude that \(H(E)<E\). After normalizing the projected pair of \(A\) we have a pure \(X\)-power in its residual and zero first component. Thus
\[
                fx=\lambda E+H(E),\qquad D_P\sim X^m
                              \quad\text{terminally}.              \tag{2}
\]
Again \(x<E\), and activity of the terminal denominator gives the equality by taking the determinant. See the [coefficient checks](Dec30IXDelayProjection.lean).

## The inactive positive denominator

Suppose the terminal denominator of \(A\) is inactive. Then \(d=2m,\ f=m\) and \(F_A\sim X^m(cX+c'Y)^m,\ cc'\ne0\) by Presence. In particular \(H(E)=0\). With \(x_A,y_A\) the incoming and outgoing coverages into \(A\), we have
\[
     g x_A\ge (m-3/4)E_A,\qquad m y_A\ge (m-1/4)E_A,\qquad
                      x_A+y_A\le7E_A/4
\]
by [Nine](Dec30IXNine.md). Hence \(g>m\), since \(m\ge5\). In particular if \(e=m\) at any step, then \(b=2m\) and the next positive terminal denominator must be active. Otherwise its two multiplicities are both \(m\), contradicting the same comparison.

The projected denominator argument in Hinge admits the following strengthening. At the end of \(A\) let \(v>0\) be the order of its denominator, \(W\) the order of the residual of \(Z\) projected forward through \(A\) without content removal. The first component of \(Z\) there has order \(E_A\), with monomial \(Y X^{z-1}\) by (2) for \(Z\). The products of the projected determinant against \(A\) have orders \(v+W,E_A\). The determinant has order
\[
                             g x_A-(m-3/4)E_A .
\]
If \(v+W<E_A\), the first product gives this order and \(x_A<E_A\) since \(g>m\). Thus the normalized denominator of \(A\) is a pure \(X\)-power, using \(W<E_A\). If \(v+W>E_A\), then \(x_A<E_A\) again. But the second product has a nonzero first coefficient in \(Y\) at \(X=1\), contradicting strict saturation. In the remaining case \(v+W=E_A\), the determinant at that order is a pure power of \(X\) or zero, and \(W<E_A\). Thus the normalized denominator has a first coefficient in \(Y\) to cancel that of the second product.

Consequently at every strictly later projection the normalized first component of \(A\) has all \(Y\)-indices at most two. If \(g x_A<(m+1/4)E_A\), all these indices are at most one.

Suppose \(e<m\). Apply the calculation at the cap in Hinge with exactly (2) and \(H(E)=0\). It requires no top term in \(F_P\). The exterior determinant times the residual of \(P\) there gives
\[
          X^{2m}(c_1+c_2(X+r)^e),\qquad c_1 c_2 r\ne0
\]
in the chart \(Y=1\). If the projected first component of \(A\) has \(Y\)-indices at most \(t\), with \(t=1\) or \(2\) as above, then the exterior determinant has \(X\)-order at least \(2m-t\). The residual has \(X\)-order at least \(a-k\). The right side has order at most \(2m+1\), giving \(a-k\le t+1\) by the [cap calculation](Dec30IXDelayProjection.lean).

Call the inactive positive run exceptional if \(d=2m\) and
\[
       5\le m\le8,\qquad
       m\le5\quad\text{or}\quad (2d+1)m+(2d-1)g\le7mg.            \tag{3}
\]
Every inactive positive run with \(e<m\) is exceptional. Indeed \(a-k\le3\) implies \(a\le9\). For \(a>6\) we must have \(t=2\), hence \(g x_A\ge (m+1/4)E_A\). Using the other two coverage bounds above gives (3).

## Following the degrees

Assign labels to the positive runs as follows. An exceptional inactive run gets \(-1\) and any other inactive run gets \(0\). An active terminal denominator with strictly positive \(Y\)-order gets \(1\), and one with a pure \(X\) coefficient gets \(2\). At label \(2\) we have \(f=k\), so \(2k=a+1\) by (1) and \(e>f\).

At \(e=m\) or \(e=a\) the next positive run has label \(2\). Its denominator is active by the overlap comparison for \(e=m\), and by oddness of \(b=2e+1\) for \(e=a\), since the inactive degrees are even. Moreover the terminal order of \(\Phi_P\) in \(Y\) is zero by (1) of Width since \(a-e\le1\) and the next initial \(X\)-index is zero. Project \(P\) forward through \(R\). The normalized determinant is nonzero, proportional to \(Y X^a D_R\) at the terminal end of \(R\). The incoming cubic cannot still have coverage up to that endpoint, since the projected cross would have a nonzero term of \(Y\)-index \(e\) and \(\deg_Y D_R\le b-1-\lceil b/2\rceil<e\) for \(b=2e,2e+1\). Thus \(D_R\) is a pure \(X\)-power.

At label \(1\) the top term of \(F_A\) is active by Width. If \(f=e<m\), the slope equality (2) of Tent reads
\[
             (4k-2a-1)(4e-2a+1)=(4u-2a+1)(4e-2a+3).
\]
This is impossible. The difference of the first factors on the two sides is a nonzero even integer, and \(u<e\).

If the current degree is smaller than the next, the next run cannot be exceptional. This follows from (1), \(e<m\) in this case if the next is inactive, and (3) applied with the data of that next run. The [bounded integer check](Dec30IXDelay.lean) uses just \(b\in\{10,12,14,16\}\) and \(6\le e\le13\) under these hypotheses.

Now take the integer score
\[
            -d\quad\text{for label }-1,\qquad
            3d+\text{label}\quad\text{otherwise}.
\]
Unless there is a strict drop \(b<d\) starting at label \(1\), the score strictly increases. Indeed a drop from an inactive run starts at label \(-1\). An equality must give \(e=f=m\) and takes label \(0\), \(-1\) or \(1\) to \(2\). In an increase the target cannot be exceptional. This proves the claimed length bound since the score lies between \(-D_*\) and \(3D_*+2\). See the [finite step and path proof](Dec30IXDelay.lean).

## What happens at a drop from label 1

The terminal \(D_Z\) is a pure \(X\)-power by (2). Let \(W\) again denote the order of its residual projected through \(A\). If \(W<E_A\), its projected normalized direction has only the residual active. Thus \(D_A\) gives the entire leading cross up to a pure \(X\) factor. Coverage reaching \(E_A\) would give a term with \(Y\)-index \(g\), while \(\deg_Y D_A\le d-1-\lceil d/2\rceil<g\) by the terminal support bound and \(d\le2g+1\). Strict saturation gives a pure \(X\)-power, impossible at label 1. Hence
\[
       \nu\big([X^z]F_Z\big)\ge W\ge E_A,\qquad
                 H_Z(t)=t\quad(0\le t\le E_A),                    \tag{4}
\]
where \(H_Z\) is the order of the projected \(\Phi_Z\), using its terminal frame. This is the persistence of a missing top term.

The projections at the two endpoints of \(A\) now give scalars \(\rho,\sigma,\kappa\) with
\[
  F_A-\kappa Y D_A\sim Y^d \quad\text{initially},\qquad
  F_A-(\rho X+\sigma Y)D_A\sim X^d \quad\text{terminally}.         \tag{5}
\]
For the first, the backward projection of \(P\) has direction \((1,\kappa)\) in \(\Phi\) since \(D_P\) is initially a pure \(Y\)-power. The initial \(D_A\) has positive \(X\)-order by (8) of Switch for \(Z\), and \(\Phi_A\) has index zero by Width. Hence the projected determinant is nonzero. For the second use (4) to see the projection of \(Z\) at order \(E_A\), with first component \(YX^{z-1}\) up to a scalar. The residual at this order is \(X^{z-1}\) times a linear form since higher \(Y\)-indices cost more. The projected determinant is nonzero by the terminal top term of \(F_A\) and positive \(Y\)-order of \(D_A\). Thus in both cases coverage is strict since its full duration would give an integral multiplicity equal to an integer divided by four with odd numerator. The precise equalities imply
\[
    g x_A=(d/2+1/4)E_A,\qquad f y_A=(d/2-1/4)E_A,\qquad
             (2d+1)f+(2d-1)g\le7fg .                            \tag{6}
\]

Finally \(g\le d-3\) by (1) for \(Z\), and \(f\le d-5\) by \(e<f\) and (1) for \(P\). Thus (6) of Tent applies with \(H_Z(t)=t,\ J=0\). The two arguments in its minimum are affine, so both the margin and the outer determinant order are affine on each side of the split by concavity. Write \(k_A,u_A\) for the initial \(Y\)-order and terminal \(X\)-order of \(\Phi_A\). The split and the zero margin at both ends give
\[
       (4k_A-2d-1)(4f-2d+1)=(4u_A-2d+1)(4g-2d-1).                \tag{7}
\]
Note the \( -1\) on the last factor, from (4). The [projection checks](Dec30IXDelayProjection.lean) include the strict degree bounds and the coverage comparison.

## Boundary case in Hinge

For the earlier theorem of Hinge the line asserting \(e\le m\) is stronger than (5) of Switch, which gives \(e\le a=m+1\). The boundary \(e=a\) can simply be retained. The degree floor in (1) above works unchanged, and the receiving positive run has active terminal denominator as proved for \(e=a\) above, so its Hinge type is \(S\). Its degree is \(b=2a+1>2m\ge d\). Thus the earlier score increases also in this extra case. The preceding overlap observation \(g>m\) at an inactive run ensures the projected denominator argument there indeed has strict saturation whenever the determinant order is at most \(E_A\). These observations give the same earlier bound, with the [extra finite case and split calculation](Dec30IXDelayEdge.lean) supplementing the original comparisons.

## Scope

This paper argument constrains every sufficiently long pure cubic string. It does not rule out the drops in (4)–(7), handle arbitrary cofactors or supply a row. The linked Lean modules check the indicated finite statements and do not formalize the limiting constructions or the full theorem.
