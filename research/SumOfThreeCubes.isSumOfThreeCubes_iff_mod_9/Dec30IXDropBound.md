# An actual degree of at least 34 in a long pure cubic string

**Paper theorem.** Work in the setup of [Switch](Dec30IXSwitch.md) with a fixed bound \(D_*\) on degrees. In any sufficiently long string of isolated changes whose neighboring limiting crosses are pure powers of the cubic axial factors, some **actual intervening law** has degree at least \(34\). In particular, if \(D_*\le33\), such a string has bounded length. The bound on the length depends only on \(D_*\). There is no restriction on the number of actual powers intervening at each change.

More precisely, far enough from the ends there is a strict drop from label \(1\) as in [Delay](Dec30IXDelay.md), with incoming multiplicity \(g\ge11\), where one of the first and last actual intervening degrees at this incoming change is at least \(3g+1\). The proof combines a rigidity case in the unscaled coefficient estimate of [Content](Dec30IXContent.md) with the scaled slopes and the three real contacts of [Contact](Dec30IXContact.md).

## A strict inequality at the preceding change

Use first the notation of Content at a change from a zero-price law \(P\) of degree \(a=e+l\) to a positive-price law \(R\) of degree \(b=e+m+1\), with cross a scalar times \(Q^e\) and full inheritance of this power. Thus \(l+m=e\). Assume \(1\le l,m<e\). The outer pairs are written \(\Phi=(YD,F)\) as in [Tent](Dec30IXTent.md). Impose the following extra hypotheses in the **scaled** leading reduction of Switch at this change.
\[
 \begin{gathered}
    D_P\sim X^{a-1},\qquad \operatorname{ord}_Y\Phi_P\ge1,\\
    \operatorname{ord}_X D_R\ge2,\qquad
             F_R-\kappa YD_R\sim Y^b .
 \end{gathered}                                                       \tag{1}
\]
As usual \(\sim\) means proportional by a nonzero scalar. We claim that the first and last actual intervening laws \(S,T\) satisfy
\[
                        \max(\deg S,\deg T)>3e.                    \tag{2}
\]
The argument is valid also if \(S=T\).

Use now **unscaled** orders up to bounded errors. All displacements below are \(o(N)\). Let \(w,v\) be the outer half-gaps, and \(2D\ge0\) the displacement from the first to last intervening frame. Use \(\phi(s),\psi(s)\) for the content orders of the outer pairs projected forward and backward respectively, with variables \(Y\) and \(X\) penalized. Write \(i,j\) for the largest active slopes at \(2w,2v\), and \(i_0,i+\omega\) and \(j_0,j+\omega'\) for the extreme active slopes at \(w,v\). These are the conventions in Content, including when the two middle coefficients of the primitive cubic have unequal valuations in an intervening frame.

If both degrees are at most \(3e\), (2) and (5) of Content imply
\[
  i=j,\qquad 2i+\omega=l,\qquad 2j+\omega'=m,\qquad
                            \deg S=\deg T=3e .
\]
We need the following additional rigidity.
\[
 \begin{aligned}
 \phi &\text{ has constant slope } i \text{ from } w
                  \text{ to }2w+2D+v,\\
 \psi &\text{ has constant slope } i \text{ from } v
                  \text{ to }2v+2D+w.
 \end{aligned}                                                      \tag{3}
\]
Indeed use (7)–(9) and the subsequent sparse test of Content at frame 1, with \(K=-1,\ L=l,\ o=i+\omega-i_0\) in that notation. The alternative \(Kw>(L-1/2-i_0)w\) is impossible since \(l=i_0+o+j\). In the other alternative, the weighted degree \(\gamma\) of the leading polynomial of the quotient \(U\) satisfies \(\gamma\ge l-o-1=i_0+j-1\). Hence
\[
  -w\ge \xi-z-x-d_1\ge\gamma w-x-d_1
         \ge (\gamma-i_0-j)w\ge-w .
\]
Here \(x=\phi(2w)-\phi(w)\) and \(d_1=\psi(2v+2D+w)-\psi(2v+2D)\). Thus \(x=i_0w,\ d_1=jw\). The first equality and concavity imply \(i_0=i\), with this slope on \([w,2w]\). The second gives constant slope \(j\) from \(2v\) up to \(2v+2D+w\). Apply the identical argument at frame 2 with \(\phi,\psi\) interchanged to get (3). The proof of [tight](Dec30IXDropTight.lean) includes the weighted sparse test under these equalities of the integer parameters.

Move the local variables to the displacement \(t\) from frame 1 where the two middle coefficients of \(Q\) have equal order. By (20) of [Block](Dec30IXBlock.md), \(t=t_1-y_1=2D+t_2-y_2\). Thus \(-w<t<2D+v\) by the height bounds of Content. At this displacement the leading reduction of the outer determinant after content removal is
\[
                   X^eY^{e+1}(cX+c'Y)^e,\qquad cc'\ne0,
\]
up to a nonzero scalar. This uses the extra \(Y\) in \(\Phi\). It holds without an actual balanced frame at this precise displacement.

Both pairs are now strictly inside the intervals of (3), so their only active indices are \(Y\)-index \(i\) on the left and \(X\)-index \(i\) on the right. We have \(i\ge1\) by (1). On this finer scale the equations (1) still hold up to errors of order \(\gg N\), choosing representatives of scaled nonzero coefficients. Each nonzero scaled coefficient has unscaled order \(o(N)\) with the original normalizations. In particular the right denominator must be nonzero on the scaled level, since otherwise the right pair would have \(X\)-index zero. The terms of the right residual with positive \(X\)-index are proportional to the corresponding terms of \(YD_R\) up to the same negligible errors. Therefore the separately normalized right denominator has just \(X\)-index \(i\) active. This follows also when \(\kappa=0\), in which case only the denominator can supply the index \(i\). Consequently \(i\ge2\) by (1).

The left denominator is a pure power on the finer scale as well. Thus the leading term of \(F_P YD_R\) after its own normalization has \(X\)-index \(a-i+i=a\). The leading terms of \(YD_P F_R\) after its own normalization can only have indices \(a-1,a-1+i\). These sets are disjoint, so no leading cancellation is possible. Neither contains \(e\) since \(a\ge e+2i\). This contradicts the displayed determinant and proves (2). See the [support and interval checks](Dec30IXDropTight.lean).

## Small incoming multiplicity at a strict drop

Return to the notation of Delay, with consecutive laws \(Z,A,P,R\) of degrees \(z,d,a,b\). Write \(g,f,e\) for the three multiplicities, so
\[
      3g=z+d-1,\qquad 3f=d+a-1,\qquad 3e=a+b-1.
\]
Use \(v\) for the terminal \(X\)-order of \(F_Z\), and \(k,u\) for the initial \(Y\)-order and terminal \(X\)-order of \(F_P\). Write \(K,U\) for the corresponding orders of \(\Phi_A\).

Mark each step with \(d>b\) and label \(1\) at \(A\). Then \(f>e\), and the terminal \(Y\)-order of \(\Phi_Z\) is one by (4) of Delay. We have \(z/2\le v,\ 3v+1\le g+z\). All intervening laws at \(Z\to A\) inherit the full power \(Q^g\) in the crosses with \(Z,A\), by (4) of Switch since \(\Phi_A\) has initial \(X\)-order zero and the left order there is positive. Hence \(g+2\le z\) by (1) of [Width](Dec30IXWidth.md), applied on the left. In particular \(d\le 2g-1\).

We claim that each mark with \(g\le10\) has
\[
             (g,z,d,b)=(7,12,10,7)\quad\text{or}\quad(10,16,15,9).
                                                                    \tag{4}
\]
Use (1), (6) and (7) of Delay. In particular
\[
          (2d+1)f+(2d-1)g\le 7gf,\qquad d\le19.
\]
If \(f=a-1\), we have \(d=2f,\ 5\le f\le9\). Substitution of these five values, using also the bounds on \(z,v\) above and \(2u\ge a,\ 3u+1\le e+a\), leaves only the first tuple in (4).

Suppose \(f<a-1\). The outside orders at \(P\) are zero, so (2) of Tent applies. Put
\[
             i=2k-a,\quad j=2u-a,\quad r=2e-a,\quad h=f-e .
\]
The slope identity becomes
\[
                      (i-j-1)(2r+1)=(2j+1)(2h+1).
\]
Here \(r\ge3j+2,\ 2h+r\ge3i-2,\ f\ge 2h+r+2\), and \(d=f+2h+r+1\le19\). Thus \(2h+r\le8,\ i\le3\). As \(i,j\) have the same parity and \(i\ge j+2\), we have \(i=j+2\). If \(j=1\), then \(r=3h+1\ge5\), contradicting \(2h+r\le8\). Hence \(j=0\), and \(h=r=2\). This gives
\[
      a=2e-2,\qquad f=e+2,\qquad d=e+9,\qquad 6\le e\le10 .
\]
For these five values the coverage inequality forces \(g=10\). Put \(X=4K-2d-1,\ Y=4U-2d+1\); both are positive. The incoming and outgoing orders of the crosses give \(K\le g,\ U\le f\), since the two outside orders at \(A\) are one and zero respectively. For \(7\le e\le10\), the integer slope equality
\[
                         X(4f-2d+1)=Y(4g-2d-1)
\]
forces \(K=g,\ U=f\). In each of these four cases one has
\[
           XYgf>\max(g,f)\big(7gf-(2d+1)f-(2d-1)g\big)(X+Y).
\]
This contradicts \(2\mu\le\max(g,f)V\) from (1) of Contact after clearing denominators. Thus \(e=6\), giving the second tuple in (4). The [integer checks](Dec30IXDropBound.lean) include both cases.

## Choosing the mark

At any mark the initial \(X\)-order \(p\) of \(D_A\) satisfies \(p=g-v\). Indeed \(F_A\) has an active index zero, and \(D_Z\) is a pure \(X^{z-1}\) by Delay. Thus \(D_ZF_A\) has \(X\)-order \(z-1>g\), and \(F_ZD_A\) supplies the lower index \(g\). We have \(p\ge1\) by (8) of Switch.

A mark with \(g\le10\) always has a preceding mark when all the neighboring steps are available in the interior under consideration. In either tuple of (4) we have \(z\) even and \(z>9\), while \(g<z-1\). An inactive preceding positive law would be exceptional by Delay and require \(z\le9\). Label \(2\) would require odd \(z\). Thus the preceding positive law has label \(1\). Its outgoing multiplicity \(f'\) satisfies
\[
                   f'\ge3k_Z-z-1\ge z/2+2
\]
by (1) of Delay, since \(2k_Z>z\) for the initial residual order of \(Z\). This is at least \(g\), and equality is impossible by the no-tie comparison at label \(1\) in Delay. Thus \(f'>g\), giving the preceding mark.

If \(g\ge11\) but \(p=1\), then \(v=g-1\) and the two bounds on \(v\) give \(z=2g-2\). Again \(z\) is even and greater than nine, and \(g<z-1\). The same comparison gives \(f'\ge g+1\), forcing a preceding mark.

By Delay, a string of more than \(4D_*+2\) interior steps contains a mark. Reserve at least \(D_*\) further interior steps on the left. Since each marked step decreases the positive degree strictly, we can go back at most \(D_*-1\) steps along consecutive marks. Hence we find a mark with \(g\ge11,\ p\ge2\). The [finite degree and path checks](Dec30IXDropBound.lean) include these backward implications and the bound on consecutive marks.

At its change \(Z\to A\), we have \(g+2\le z\le 2g-2\) from the bounds on \(v\) and Width. Thus both \(z-g\) and \(d-1-g\) lie strictly between zero and \(g\). Condition (1) for these laws follows from (2), (4) and (5) of Delay and \(p\ge2\). Apply (2) here with \(e=g\) to get an actual intervening degree at least \(3g+1\ge34\). This proves the theorem.

## Scope

The Lean modules verify the indicated arithmetic, weighted coefficient test, polynomial support test and finite path argument. The construction of their inputs from the limiting laws and the assembly of the theorem are on paper. Larger degrees, nonconstant cofactors and other types of changes remain possible. No centered row or integral representation of a new level follows.
