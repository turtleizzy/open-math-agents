# Looking inside a run of degree three or four

**Paper theorem.** The [absolute small-gap theorem](Dec30IXAxis.md) holds with the degree bound raised to four. More explicitly, consider the [one-prime centered-row hypotheses](Dec30IXBridge.md), with \(E\) supported on the denominator prime \(p\) and \(\eta_0<2/5\). If the eventual reduced interpolation degrees at balanced powers are at most four, then there is an absolute \(\epsilon>0\), independent of the row and of \(\eta_0\), for which infinitely many consecutive balanced exponents satisfy \(h'>(1+\epsilon)h\).

The proof compares two valuations at interior points of the same interval. It also uses the archimedean size of the denominator at a real zero, after two different quadratic factors have been transported to a common frame. No bound for arbitrary degrees or for all gap sizes is proved here. The result gives no construction of an appropriate row.

## Setup

We use the proof in [Axis](Dec30IXAxis.md) through the definition of runs, the endpoint support conditions (6), and the small-factor facts. Suppose the conclusion fails and take the same limit with balanced exponents dense in the scaled variable. In that proof replace the top degree three in the lattice of forms by four. The rank argument applies unchanged. Indeed the minimal critical degree is at most four, the rank there is at most two by the same linear-factor argument, and the slopes for rank \(j\in\{1,2\}\) and degree \(d\) are integers minus \(j(d/2-1/4)\), still nonzero. Thus \(\mathcal Z\), the zero set of the first limiting excess at degree four, has an isolated point in every nonempty subset. Every component of its complement is a run with strictly positive finite endpoints. We continue to use the no-linear-form interval \((1,1.37)\) of Axis.

Here are the conventions needed below. Valuations and base-\(p\) logarithms of heights are scaled by the same \(N\) as in Axis. A small integer form has logarithmic height \(o(N)\) before this scaling. Leading reduction retains the terms of valuation zero in integral \(p\)-adic expressions. The two \(p\)-adic basis coordinates are \(X=w_x,\ Y=(w_y-rw_x)/p^h\) at exponent \(h\). In the physical horizontal variables a law gives a homogeneous rational function of degree one. Its normalized local pair is \((\bar A,\bar D)\), of degrees \(d,m=d-1\), with
\[
 F=(\bar A-\mathcal L\bar D)/p^h,\quad
 \mathcal L=s_* w_x,\quad
 \Phi=(Y\bar D,F),\quad \min(v(\bar D),v(F))=0 .
\]
The height excess is \(-\gamma\), the loss of precision is \(z=v(\bar D)\), and \(b\) is the constant on the run defined in Axis by the height difference between the pair and its denominator. We have
\[
 b\ge0,\quad b\ge(2/3)(\gamma+z)-z,\qquad
             b=0\ \Longrightarrow\ z\ge2\gamma .                 \tag{1}
\]

Write \([0,E]\) for the scaled interval of a run \(P\), translating its start to zero. Here \(E\) denotes the length of the run, independently of the step in the row condition. Set
\[
 \lambda=d/2-3/4,\qquad L=d/2-1/4,\qquad
 q(t)=v(\bar D_{\rm start}(X,p^tY)),\quad
 f(t)=v(F_{\rm start}(X,p^tY)).
\]
Substitution by \(p^t\) has the limiting meaning of Axis. The margin is zero at the endpoints and strictly positive in the interior, with
\[
 \gamma(t)=\min(q(t)-\lambda t, f(t)-(\lambda+1)t),\quad
 z(t)=q(t)-\lambda t-\gamma(t).                                    \tag{2}
\]
In leading reduction, the indices \(j\) of \(X^jY^{d-j}\) in \(\Phi\) are all \(<L\) at the start and all \(>L\) at the end.

The crosses \(C_-,C_+\) with the preceding and following laws \(A,R\) are defined by
\[
            C(U,V)= F_U\bar D_V-\bar D_U F_V
            =(\bar A_U\bar D_V-\bar D_U\bar A_V)/p^h
\]
in the same local frame. The incoming cross compares \(A,P\) at the start, the outgoing one \(P,R\) at the end. Each is a nonzero small integer form in the original coefficient variables, of degree \(d_U+d_V-1\). For either pair the smaller of the two \(b\)'s is zero, as is the smaller of the two losses \(z\). These follow from the height and divisibility bounds of Axis. Also, across any change between consecutive actual balanced powers the two laws meet in a rational direction, by the midpoint comparison there.

For the argument on a single run, a facing run need not exist at a nonisolated endpoint. In that case take the diagonal choice of ends or starts approaching the endpoint from the other side, as in the descent argument in Axis. This gives a critical neighboring pair of degree at most four with the same small-cross comparisons. We only need the critical height and the fact that this law occurs in the original rows at a distance \(o(N)\) in exponents from the relevant endpoint of \(P\). In particular we will not assume the neighboring run has a positive limiting length when using this convention. In arguments using a chain of actual runs below, the intervening points of \(\mathcal Z\) will be isolated.

## Two content formulas

Let \(e_-\) be the order in \(Y\) of the leading reduction of \(C_-\), and \(e_+\) the order in \(X\) for \(C_+\). Thus we look at the forward direction on entering the run and at the backward direction on leaving it. For positive orders the small-factor facts give
\[
 2e_-\le d_A+d-1,\qquad 2e_+\le d_R+d-1 .                            \tag{3}
\]
In particular if an order is exactly half the degree, the cross is a scalar times an irreducible quadratic raised to this order. More generally, for each positive order there is a unique irreducible factor responsible for it. That factor itself has a simple leading zero at the direction.

Write \(c_-(t)\) for the content of \(C_-\) after transport forward by \(t\), and \(c_+(s)\) for that of \(C_+\) after transport back by \(s\), without dividing by the contents. Then
\[
                c_-(t)=e_-\min(t,x),\qquad
                c_+(s)=e_+\min(s,y)                                 \tag{4}
\]
for some \(x,y\in[0,E]\). Indeed \(x\) is the valuation of the forward value of the responsible factor, capped at \(E\). The linear term in the transverse variable has order zero. Other factors have unit leading value there. The statement for \(y\) is identical, and zero orders just give zero contents. If \(y<E\), the leading reduction after transporting \(C_+\) back by \(E\) and removing its content is a monomial in \(Y\). This follows because the constant term in \(X\) of the responsible factor then has strictly smaller order than all other terms. The same is true when \(e_+=0\). The analogous assertion holds in the other direction.

For every run, (2) gives
\[
                      c_-(E)\ge\lambda E,\qquad
                      c_+(E)\ge L E .                              \tag{5}
\]
For the first statement use \(q(E)\ge\lambda E,\ f(E)\ge(\lambda+1)E\). For the second, reverse transport of the terminal pair \((\bar D,F)\) by \(s=E-t\) gives the pair at \(t\) times a common scalar of valuation \(Ls+\gamma(t)\). In fact the powers divided out on forward transport from \(t\) to \(E\) have orders \(\lambda s-\gamma(t)\) and \((\lambda+1)s-\gamma(t)\) by (2). Reversing the substitutions contributes \(ms\) and \(ds\) by homogeneity.

From now through the degree exclusions, suppose \(b_P=0\). Then for \(0<t<E\), the first entry of \(\Phi\) is inactive by (1). Consequently
\[
             f(t)=(\lambda+1)t+\gamma(t),\qquad
             q(t)=f(t)-t+z(t).
\]
In particular \(F\) has nonzero leading reduction at each endpoint by continuity. Write \(k\) for its order in \(Y\) at the start and \(u\) for its order in \(X\) at the end. The initial slope of \(f\) is \(k\) and the final slope is \(d-u\). The slopes are nonincreasing integers. The support conditions imply
\[
                        k>\lambda+1,\qquad u>L .                   \tag{6}
\]
If \(k=d\), the denominator has zero leading reduction at the start. Otherwise it would continue to attain the minimum in (2) in a short initial interval, contradicting \(z>0\). Likewise if \(u\ge d-1\), the denominator has zero leading reduction at the end, since the active \(X\)-indices of \(Y\bar D\) can be at most \(d-1\).

Two comparisons will be useful.

* If \(\bar D_A\) has unit leading value at \(Y=0\) and \(z(t)>t\), then
  \[
                            c_-(t)=f(t).                           \tag{7}
  \]
  In the cross the term involving \(F_P\) has order \(f(t)\). The other has order at least \(q(t)>f(t)\).
* Put \(d_R^*(s)=v(\bar D_R(p^s X,Y))\) with \(R\) in the terminal frame of \(P\). If \(z(t)>d_R^*(s)\), then
  \[
                    c_+(s)=L s+\gamma(t)+d_R^*(s),
                     \qquad s=E-t.                                \tag{8}
  \]
  This uses the common scalar in reverse transport and the strict comparison between the two terms. In particular if \(\bar D_R\) has unit leading value at \(X=0\), the formula holds throughout the interior with \(d_R^*(s)=0\). In that case (4) yields
  \[
           e_+ y= L E,\qquad y<E,\qquad
           \gamma(t)=Lt\quad(0\le t\le E-y),\qquad k=d .             \tag{9}
  \]
  Indeed \(e_+\ge L\) by (5), hence \(e_+>L\) by integrality. Compare at \(t=0\) by continuity and use \(L+\lambda+1=d\).

## Degree three cannot have \(b=0\)

Here \(\lambda=3/4,\ L=5/4\). We first exclude \(k=3\). In this case the leading initial denominator of \(P\) vanishes. Thus \(C_-\) has leading order at least three in \(Y\). By (3) we need \(d_A=4\), and \(C_-\) is a scalar times \(Q^3\) for an irreducible quadratic \(Q\). Also \(\bar D_A\) has unit leading value at \(Y=0\), since the order there is exactly three.

Use the divisibility argument of Axis [for the third power](Dec30IXKinkTransfer.lean) at \(Y=0\). To spell this out, take the actual law \(S\) immediately before the first occurrence of \(P\) in its block of balanced powers. It is critical at the limiting start scale. With \(V_U=(\bar D_U,F_U)\), use
\[
                   V_P C(A,S)-V_A C(P,S)+V_S C(P,A)=0 .
\]
At the forward direction \(V_P\) has zero leading value, \(V_A\) has nonzero leading value and \(Q\) vanishes. Thus \(C(P,S)\) has zero leading value there, so \(Q\mid C(P,S)\) by the small-factor facts. The same identity with rational numerator-denominator pairs and coprimality of the pair for \(P\) then gives \(Q\mid C(A,S)\). Divide all three crosses by primitive \(Q\). Their quotients remain small. Repeat twice, giving \(Q^3\mid C(P,S)\). But this last cross is nonzero of degree at most six and must have a rational root by the actual change at the start of the block. This contradiction is valid even when the law \(A\) used in the argument was taken by the diagonal convention.

We now have \(k=2,\ u\ge2\). As \(u\ge d-1\), the leading terminal denominator vanishes. By (9), \(\bar D_R\) has zero leading value at \(X=0\). The leading outgoing cross is \(F_{\rm end}\bar D_R\). Its order in \(X\) is at least \(u+1\), so by (3)
\[
         e_+=3,\qquad u=2,\qquad d_R^*(s)\le s .
\]
The last comparison uses the nonvanishing leading coefficient of \(X^1\) in \(\bar D_R\). By (5), \(y\ge5E/12\).

The slopes of \(f\) now go from two to one and \(f(E)=7E/4\). Thus
\[
                    \gamma(t)=\min(t/4,3(E-t)/4).
\]
Take \(t=7E/10,\ s=3E/10\). Then \(\gamma(t)=7E/40\), so \(z(t)\ge7E/20>s\). Apply (8). By (4) and \(y>s\) it gives
\[
              9E/10=3s\le 5s/4+7E/40+s=17E/20 ,
\]
impossible.

## Degree four cannot have \(b=0\)

Here \(\lambda=5/4,\ L=7/4\). We have \(k\ge3\). If the initial denominator were active, then \(q(0)=0\) and \(q(t)\le3t\). Thus \(\gamma(t)+z(t)\le7t/4\). But \(\gamma(t)\ge3t/4\) initially, and (1) gives \(\gamma(t)+z(t)\ge9t/4\). Hence the initial denominator has zero leading reduction. It follows that \(e_-\ge k\), so (3) implies
\[
             e_-=k=3,\quad x\ge5E/12,\quad
             \bar D_A\text{ has unit leading value at }Y=0 .
\]
We used (5) for the bound on \(x\).

If \(u\ge3\), the terminal denominator also has zero leading reduction. The leading outgoing cross is \(F_{\rm end}\bar D_R\), of order at most three in \(X\) by (3). Hence \(\bar D_R\) has unit leading value at \(X=0\), forcing \(k=4\) by (9). Thus \(u=2\). Now the slopes of \(f\) go from three to two, with \(f(E)=9E/4\), so
\[
                    \gamma(t)=\min(3t/4,(E-t)/4).
\]
At \(t=3E/10\) we again have \(\gamma(t)=7E/40\), hence \(z(t)>t\). This time (7) and \(t<x\) give
\[
                    9E/10=3t=f(t)=9t/4+7E/40=17E/20 ,
\]
also impossible. [Lean checks the two-slope formula and the arithmetic at both interior points](Dec30IXKinkPrice.lean).

## The remaining degree patterns

We now look at a chain of runs separated by isolated points of \(\mathcal Z\). Every run with \(b=0\) has degree one or two. Its leading denominator vanishes at **both** ends. At the start this follows from \(k=d\) by (6), and at the end from \(u\ge d-1\). Its leading initial residual is proportional to \(Y^d\). No two such runs are consecutive, because their common cross would have zero leading reduction. Two runs of positive \(b\) cannot be consecutive by the height comparison. The two kinds therefore alternate.

Consider an interior run \(P\) of positive \(b\) with neighbors \(A,R\) having \(b=0\). Its leading denominator is active at each end. In particular \(d\ge2\) by (6). The outgoing cross, transported backwards through \(P\), has
\[
                           c_+(E)=LE.
\]
Indeed divide the transported pair of \(P\) by the common power of valuation \(LE\) in (5). The following pair has zero leading denominator and its residual has unit leading value at \(X=0\). Thus the reversed cross after division reduces to a nonzero multiple of \(\bar D_{\rm start} Y^{d_R}\). By (4), \(y=LE/e_+<E\) since \(e_+>L\). Hence that same reduction is a monomial in \(Y\), proving
\[
                 \bar D_{\rm start}\sim Y^{d-1}
                    \quad\text{in leading reduction}.             \tag{10}
\]
The incoming cross now has order at least \(d-1\) in \(Y\). From (3),
\[
                                 d\le d_A+1 .
\]
Also if \(d_R=2\), the outgoing cross contains \(Y^2\) in leading reduction, so \(d+d_R-1\ge4\). Consequently any degree-two run with \(b=0\), in a chain extending far enough to its left, must have a degree-three predecessor with positive \(b\), and before that another degree-two run with \(b=0\). [Lean checks the discrete order comparisons and the forced pattern of degrees](Dec30IXKinkPattern.lean).

## Two quadratic factors at a common scale

We exclude the pattern of five runs
\[
                             2,\ 3,\ 2,\ 3,\ 2
\]
with \(b=0\) on the degree-two runs. Work on the central degree-two run \(P\) with \(\lambda=1/4,\ L=3/4\). Both crosses have degree four. On the incoming side the denominator of the previous degree-three run is active and proportional to \(X^2\) at its end by (6). The initial residual of \(P\) is proportional to \(Y^2\). On the outgoing side the denominator of the next run is proportional to \(Y^2\) by (10). Hence both crosses are scalars times squares of primitive irreducible quadratics \(Q_-,Q_+\), with \(e_-=e_+=2\). Each quadratic has leading reduction proportional to \(XY\). For the outgoing side this follows because the cross has a backward zero as well, from \(u\ge1\).

By (9), \(y=3E/8\), and at \(t_0=E-y=5E/8\),
\[
            \gamma(t_0)=15E/32,\qquad z(t_0)\ge15E/16>t_0 .
\]
By (7), \(c_-(t_0)=f(t_0)=2t_0\), so \(x\ge t_0\). In particular at the interior frame for \(t_0\) both quadratics are small after primitive normalization. This uses the quadratic transport calculation in Axis. On moving a distance \(t_0\) from the left, or \(y\) from the right, the archimedean cost equals the removed content. We take balanced powers tending to this interior scale. The quadratics are physically distinct since \(y<E\). If they were the same, the outgoing quadratic transported all the way back would be small after normalization, whereas its limiting logarithmic height there is \(E-y>0\).

Here we also use the archimedean heights. Take a real unit vector at the root of the linear denominator of \(P\) in the **original coefficient frame** at the start. At that vector the incoming cross has absolute value at most
\[
                              p^{-b_A N+o(N)}
\]
by (4) of Axis, since the numerator of \(P\) is multiplied by the denominator of the preceding law of positive \(b_A\). Thus \(Q_-\) itself has absolute value at most \(p^{-b_A N/2+o(N)}\) there. The scalar in the factorization is a nonzero integer by primitivity. The other endpoint gives the same bound for \(Q_+\) with \(b_R>0\).

At \(t_0\) the physical denominator root of \(P\) is the same for the two comparisons. Represent it by a real unit vector in that frame. Under either basis change its image equals the earlier unit vector up to a real multiplier whose absolute value has limiting logarithm half the displacement. Evaluating the quadratic therefore costs the displacement, canceled by primitive normalization. So both small integer quadratics in the common frame have values of absolute size \(p^{-\Omega(N)}\) at the same unit vector. Their resultant is a nonzero integer, yet has absolute value \(o(1)\). Indeed rotate that vector to a coordinate direction. The Sylvester determinant is unchanged in absolute value, one column has entries \(p^{-\Omega(N)}\) or zero, and the other columns have entries \(p^{o(N)}\). For an explicit [Lean-verified bound](Dec30IXKinkRoot.lean), if the coefficient norms are at most \(H\) and the values at a common real maximum-norm unit vector are at most \(\delta\) in absolute value, the absolute resultant is at most \(12H^3\delta\). This contradiction excludes the pattern.

## Global conclusion

Two distinct degree-one runs cannot lie arbitrarily close in a compact interval of positive scaled exponents. More precisely, take interior points \(t<t'\) on distinct such runs with \(t'/t<1.37\). Their integer linear forms in physical coordinates are independent by the no-return argument. They have heights of limiting logarithms at most \(t/4,t'/4\), and common precision at least \(t\) in scaled exponents. Since \((1+1.37)/4<3/5\), their [vector cross product](Dec30IXSpanVector.lean) contradicts the scalar obstruction.

If \(\mathcal Z\) had an accumulation point, take an interval around it of multiplicative width less than \(1.37\). By the isolated-point property in Axis there would be arbitrarily long strings of consecutive isolated points within this interval. Among the intervening runs at most one has degree one. After excluding it we still get arbitrarily long chains. The alternating rule and the degree bounds adjoining (10) would now force the excluded five-run pattern. Thus \(\mathcal Z\) is locally finite.

Every run now has both a predecessor and a successor, since its endpoints are positive and finite. A degree-two run of zero \(b\) would have a degree-three predecessor and before that a degree-two run of zero \(b\). Repeating once more gives the excluded pattern. Thus all runs of zero \(b\) are linear. The positive-\(b\) runs between them have degree two by (10) and its consequences. They have \(z(0)=0\) since their initial denominator is active. The [degree-two length calculation](Dec30IXPencilInterval.lean) gives length at most one third of their initial scaled exponent. But the entire interval \((1,1.37)\) admits no linear run, so must lie on one such degree-two run. This is impossible and proves the theorem.

## Verification scope

The four Lean modules linked above prove finite algebra, arithmetic and degree comparisons for the indicated inputs. The valuation transport, limiting argument, derivation of those inputs and assembly of the theorem are on paper.
