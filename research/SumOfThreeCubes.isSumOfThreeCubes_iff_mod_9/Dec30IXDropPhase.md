# Two orders at a cubic change and a degree bound of 38

**Paper theorem.** In the setting of [DropBound](Dec30IXDropBound.md), every sufficiently long pure cubic string forces an actual intervening degree **at least \(38\)**. The main point is an inequality valid at arbitrary multiplicity \(e\), obtained by following two individual components simultaneously on the finer scale.

For a local statement let \(P\to R\) be a change with degrees \(a=e+l,\ b=e+m+1,\ l+m=e,\ l,m\ge2\). Assume a pure cubic \(Q^e\) in the cross and full inheritance as in [Content](Dec30IXContent.md). Write \(S,T\) for the actual laws at the first and last intervening powers. They can be the same, and there may be other laws between them. Suppose on the scaled level of [Switch](Dec30IXSwitch.md) that
\[
 \begin{aligned}
 D_P&\sim X^{a-1},& \operatorname{ord}_Y F_P&\ge1,
       &\operatorname{ord}_X F_P&=u,\\
 F_R-\kappa YD_R&\sim Y^b,& \operatorname{ord}_X D_R&=p,
       &\deg_X D_R&\ge m+1,\\
             u+p&=e,& 1\le p,&\qquad 2p&\le m .
 \end{aligned}                                                    \tag{1}
\]
Here \(D=\bar D,\ \Phi=(YD,F)\) as in [Tent](Dec30IXTent.md), and \(p\) denotes an **index**, not the exceptional prime. Use a common choice of projective directions, transporting the coefficient \(\kappa\) by the same substitutions as for \(\Phi\).

Then there is an integer \(s\ge p\) such that at least one of the following holds.
\[
 \begin{array}{c|c|c}
    &\text{index bound}&\text{degree bound}\\\hline
   \text{left}& 2(s+1)\le l & \deg S\ge3e+2p+s+1\\
   \text{right}&2s\le m & \deg T\ge3e+2s
 \end{array}                                                       \tag{2}
\]
In particular \(\max(\deg S,\deg T)\ge3e+2p\). The right alternative will also give (11) below.

## The central change of slopes

Throughout the local proof use the unscaled orders up to bounded errors of [Cone](Dec30IXCone.md). The two outer half-gaps are \(w,v\) and the displacement from frame 1 of \(S\) to frame 2 of \(T\) is \(2D\). Use \(\phi,\psi\) for the left and right content orders of \(\Phi\) on projection, as in Content. Let \(W,V\) be the distances of the outer laws from the point where the two middle coefficients of \(Q\) have equal local order. Thus
\[
 W+V=2w+2D+2v,\qquad W=2w+t_1-y_1,\qquad V=2v+y_2-t_2,
\]
using the orders of [Block](Dec30IXBlock.md). We have \(W>w,\ V>v\), since \(0\le y_1<w,\ 0\le t_2<v\). Put \(A=W-w,\ B=V-v\). For the two middle cubic heights \(H_1,H_2\), we have \(H_1\ge w+y_1,\ H_2\ge v+t_2\). The estimates in Content give
\[
 \begin{aligned}
 c&=\phi(2w),& A_1&=(a+1/2)w-c-eH_1>0,\\
 d&=\psi(2v),& B_2&=(b-1/2)v-d-eH_2>0 .
 \end{aligned}
\]
In particular at displacement at least \(w\) every active slope of \(\phi\) is at most \(l\), and at displacement at least \(v\) every active slope of \(\psi\) is at most \(m\).

Work at displacements \(W+t,V-t\), respectively, with the two pairs in their raw transports before any content removal. We use the full interval \(-W\le t\le V\). Write
\[
 \begin{aligned}
 H&=F_P-\kappa YD_P,&
 h(t)&=\nu(H\text{ projected forward by }W+t),\\
 q(t)&=\nu(D_R\text{ projected backward by }V-t),\\
 Z+t&=\nu(YD_P\text{ projected forward by }W+t),&
 C&=\nu([Y^b]F_R).
 \end{aligned}
\]
The formula for \(Z+t\) uses (1). Every scaled nonzero coefficient has a representative of order \(o(N)\), and errors of order \(\gg N\) remain negligible in these displacements. We use \(\omega=\max(0,-\nu\kappa)\), with zero for \(\kappa=0\). Define
\[
       F(t)=h(t)-Z-t+\omega,\qquad G(t)=q(t)-C-\omega .
\]
These are concave, with \(F\) nondecreasing and all slopes of \(G\) at most \(-p\). Indeed \(H\) has \(Y\)-order at least one on the scaled level, and \(D_R\) has \(X\)-order \(p\).

By (1), in the chart \(Y=1\) the product of the projected \(H,D_R\) is the sum or difference of the unnormalized outer cross and a term of \(X\)-index \(a-1\) of order \(Z+t+C\), up to the negligible errors. At \(t=0\) the cross has all indices from \(e\) to \(2e\) active after its own content removal. This is the cubic with two middle terms of equal order. Each coefficient of the raw cross of index \(j\) acquires the increment \((a-j)t\), by the opposite substitutions. Write \(Z+C+\delta\) for its order at zero. Thus
\[
         F(t)+G(t)=\min\{0,\delta+(l-1)t,\delta-(m+1)t\}.         \tag{3}
\]
Indeed neither extreme index of the cross equals \(a-1\). Even when the monomial and the cross have equal orders the extremes cannot both be canceled.

For \(-A\le t\le B\) we have the two implications
\[
 \begin{aligned}
 F(t)\le0 &\ \Longrightarrow\ \text{index } e
                       \text{ is absent in the leading product }HD_R,\\
 G(t)\le0 &\ \Longrightarrow\ \text{index } 2e
                       \text{ is absent in the leading product }HD_R .
 \end{aligned}                                                     \tag{4}
\]
For the first, if \(e\) occurs then index \(u\) of \(H\) must occur by \(u+p=e\). Its \(Y\)-index \(a-u=l+p\) exceeds \(l\). It cannot be canceled by the shift with \(YD_P\), and \(F(t)\le0\) means this term is at the minimum for the left pair. For the second, the maximum \(X\)-index of \(HD_R\) on the scaled level is exactly \(2e\), by the same product formula and (1). Thus the maximum index of \(D_R\) must occur if \(2e\) does. That index exceeds \(m\), and \(G(t)\le0\) would make it active in the right pair by (1).

At zero at least one of \(F(0),G(0)\) is nonpositive by (3). In the first case \(F(-A)\le0\), so by (4) we have \(\delta>(l-1)A\). In the second case \(G(B)\le0\), giving \(\delta>(m+1)B\). In both cases \(\delta>0\) and \(F(0)+G(0)=0\).

Call the open interval where both nonconstant entries in (3) are positive the central interval. On it \(F,G\) are affine because their sum is zero and both are concave. Their slopes are \(s,-s\) for an integer \(s\ge p\). Equivalently, in this interval the leading \(H\) has only \(Y\)-index \(s+1\), and the leading \(D_R\) only \(X\)-index \(s\). The shift with \(YD_P\) has a distinct index, so we have
\[
 \begin{aligned}
 L(t)&=\phi(W+t)-(Z+t-\omega)=\min(0,F(t)),\\
 R(t)&=\psi(V-t)-C=\min(0,G(t)),\\
 L(t)-R(t)&=F(0)+st .
 \end{aligned}                                                     \tag{5}
\]
The equality for \(R(t)\) is valid everywhere, since \(p>0\). The one for \(L(t)\) holds also whenever \(F(t)\ne0\). Write \(\mathcal L(t)=F(0)+st\). Concavity gives \(F(t)\le\mathcal L(t)\) and \(G(t)\le-\mathcal L(t)\) throughout.

## The two tests

Use the increments
\[
 \begin{aligned}
 x&=\phi(2w)-\phi(w),& d_j&=\psi(2v+2D+jw)-\psi(2v+2D),\\
 y&=\psi(2v)-\psi(v),& c_j&=\phi(2w+2D+jv)-\phi(2w+2D)
 \end{aligned}
\]
for \(j=1,2\). In the left case \(F(0)\le0\), the interval \([-A,0]\) lies in the central interval. In particular the only active slope of \(\phi\) at \(w\) is \(s+1\) by (5) and \(F(-A)<0\). For \(t\) in the test range \([-A,B]\) and beyond the central interval on the right, (4) gives \(G(t)>0\), so \(F(t)<0\), \(L(t)-R(t)=F(t)\le\mathcal L(t)\). Apply this bound or (5) at \(t=2w-W\) and (5) at \(t=-A\). Taking the difference gives
\[
                            x+d_1\le(s+1)w.                     \tag{6}
\]
Likewise in the right case \(G(0)\le0\), the whole interval \([0,B]\) lies in the central interval and the only active slope of \(\psi\) at \(v\) is \(s\). In the test range beyond the central interval on the left, (4) gives \(F(t)>0,\ G(t)<0\), so \(L(t)-R(t)=-G(t)\ge\mathcal L(t)\). Now use \(t=V-2v,\ B\) to get
\[
                            y+c_1\le(s+1)v.                     \tag{7}
\]
The points used in both comparisons belong to \([-A,B]\) by \(W+V=2w+2D+2v\).

In the left case the slope \(s+1\) persists from \(w\) up to \(W\), and the slopes of \(\phi\) are always at least one. Thus \(c\ge2(s+1)w-s y_1\). In the right case the slope \(s\) persists from \(v\) up to \(V\), giving \(d\ge 2sv-s t_2\). Since \(s\le e\) by the interval of indices in the product and \(s\le a-1-u=l+p-1<e\), the height bounds give respectively
\[
 \begin{aligned}
      (e-s)y_1&<(l+1/2-2(s+1))w,& 2(s+1)&\le l,\\
      (e-s)t_2&<(m+1/2-2s)v,& 2s&\le m .
 \end{aligned}                                                     \tag{8}
\]
Here \(s\le a-1-u\) uses the \(X\)-index \(a-1-s\) of \(H\) in the central interval.

## Extra order at the extreme coefficients

Let \(M_1,M_2\) be the orders of the cross in frames 1 and 2 after the two outer pair contents have been removed but before normalizing the cross, as in Content for a pure power with full inheritance. We improve the bounds at the gap selected by (4).

On the left \(G(0)\ge0\), so \(q(0)\ge C+\omega,\ q(-W)\ge C+pW\) and \(\psi(W+V)=C\). At \(t=-W\), index \(e\) of the raw cross uses only \(F_P\) at index \(u\) and the projected \(D_R\) at index \(p\). The untransported \(F_P\) is integral. Hence this coefficient has order at least \(C+pW\). Its order gains \(2lw\) by the time it reaches frame 1. In that frame its order is \(M_1+c+\psi(2v+2D)+ey_1\). Thus
\[
 \begin{aligned}
       M_1&\ge2lw+d_2-c-ey_1+pW,\\
       M_1-A_1-d_1&\ge(l-1/2+2p)w-py_1 .                         \tag{9}
 \end{aligned}
\]
For the last step use \(d_2\ge d_1,\ W\ge2w-y_1,\ H_1\ge w+y_1\).

On the right \(F(0)\ge0\), so \(h(0)\ge Z-\omega\). The slope of \(h\) is \(s+1\) up to \(B\) and is at least one afterwards. Consequently \(h(V)\ge Z+V-\omega+s(V-v)\), so \(\phi(W+V)=Z+V-\omega\). At \(t=V\), index \(2e\) of the raw cross comes from \(HD_R\) only, with order at least \(h(V)+q(V)\). The right denominator is integral in that original frame. The order of this coefficient gains \(2mv\) on returning to frame 2. Thus
\[
 \begin{aligned}
      M_2&\ge2mv+c_2-d-et_2+s(V-v),\\
      M_2-B_2-c_1&\ge(m+1/2+s)v-st_2 .                          \tag{10}
 \end{aligned}
\]
Use \(c_2\ge c_1+v,\ V\ge2v-t_2,\ H_2\ge v+t_2\). In fact \(q(V)\ge\omega\) by the formula for \(F_R\) and the positive \(X\)-order of \(D_R\). The [component and height comparisons](Dec30IXDropPhase.lean) and [weighted estimates](Dec30IXDropCost.lean) give finite checks.

## Recovering degrees

Use the full real bound before rounding in the argument for (6) of Content. Specifically at the left gap put \(K=\deg S-3e-1\), and let \(i\) be the least active slope at \(w\), \(o\) the difference between the greatest and least. The two alternatives following (9) there give
\[
     M_1-A_1-d_1<(K+1+o)w+x+d_1
          \qquad\text{or}\qquad M_1-A_1-d_1<(K+i)w.
\]
Indeed in the first alternative the weighted leading degree \(\gamma\) satisfies \(\gamma w\le Kw+x+d_1\) by (7)–(8) there. In the second, \(Kw\ge M_1-iw+\gamma w-z-d_1\) with \(z<A_1\) the common coefficient order in that argument. The [real gap lemma](Dec30IXDropCost.lean) includes the weighted sparse test. The right estimates are the same using \(K'=\deg T-3e-1\) and the data at \(v\).

On the left, \(i=s+1,\ o=0\). Combine (6), (9) and the two alternatives to get
\[
                  (l-1/2+2p)w-py_1<(K+1+s+1)w .
\]
Since \(p\le e-s\), (8) gives \(2p+s-1<K\). On the right use \(i=s,\ o=0\) at \(v\), with (7), (10), to get
\[
                  (m+1/2+s)v-st_2<(K'+1+s+1)v .                \tag{11}
\]
Now \(s\le e-s\), and (8) gives \(2s-2<K'\). The integer conclusions are (2).

## Applying the bound to degree drops

Take the first mark in a consecutive sequence of marks as in DropBound, leaving room to apply the tests also to its predecessor. The incoming change \(Z\to A\) there has \(g\ge11,\ p\ge2\). Use \(e=g,\ a=z,\ b=d\) here. The incoming terminal pair on the left has a pure-power denominator and no top residual, and the initial pair on the right has the indicated linear relation in (1) by [Delay](Dec30IXDelay.md). Its greatest \(X\)-index is \(b-K_A\), with \(K_A\) the initial \(Y\)-order of \(\Phi_A\). By the relation this is also the greatest \(X\)-index of \(D_A\), since \(K_A\le g\) and \(b>g\). In particular \(b-K_A\ge m+1\). The remaining bounds in (1) follow from \(p=g-u,\ z\le2u,\ 3u+1\le g+z\), with \(u\) the terminal residual order of \(Z\). These also give
\[
                             2p\le m\le3p-1 .
\]
Moreover \(m\ge5\). If \(m=4\), then \(z=2g-4\) is even and greater than nine. As in DropBound the preceding positive law has label \(1\), with outgoing multiplicity at least \(z/2+2=g\), and equality is excluded by the no-tie test. This would be a preceding mark.

Thus (2) gives a degree at least \(38\) except possibly on the right when \(e=11,\ p=s=2,\ m=5\). In this case (8) gives \(9t_2<3v/2\), so (11) gives \(\deg T>37\). See the [finite predecessor and degree checks](Dec30IXDropPhase.lean) and the [small right case](Dec30IXDropCost.lean).

## Scope

The leading-reduction arguments, transport of orders and assembly of the estimates are on paper. The Lean files verify the indicated finite tests. These are necessary conditions at particular changes, with no conclusion yet for unbounded degrees, general cofactors or the existence of an integral solution.
