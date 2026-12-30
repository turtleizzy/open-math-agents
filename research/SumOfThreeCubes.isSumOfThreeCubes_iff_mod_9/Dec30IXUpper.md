# An upper width bound from the two internal slopes

**Paper theorem.** Under the assumptions of [WideZero](Dec30IXWideZero.md), for all sufficiently large \(e\) any change has
\[
                      \frac{161}{80}D < w < \frac{219}{100}D .
\]
Every limiting ratio in the real comparisons below is strictly inside the same interval. Here \(w\) is the common outer half-width and logarithmic height of the primitive cubic in both middle frames, and \(D>0\) is the internal half-width. We retain the two distinct intervening laws \(S,T\), the zero and positive limiting prices of the two outer laws \(P,R\), the pure power \(Q^e\) in their cross, the degrees and slopes of [Window](Dec30IXWindow.md) including \(j=0,\ 1\le i\le\operatorname{ord}_X\bar D_R\), and the scale choice in [Angular](Dec30IXAngular.md).

By [Loss](Dec30IXLoss.md) and [Padé](Dec30IXPade.md) we already have the lower bound, with a noncancelling strict side tie at the internal midpoint. We give two lower bounds for the sum of the intervening degrees and use them with two different weights. The key to controlling the upper bound is to continue the root count to the far weight, where the syzygy determines the order of the cross quotient.

## The initial bounds

Suppose we have examples with \(e\) unbounded. Use the normalized limits of Padé. We realize finite comparisons as in [Res](Dec30IXRes.md), before dividing the polynomial degrees, orders and logarithmic heights by \(e\), and resultant orders by \(e^2\), using \(D\) as the logarithmic unit. Keep
\[
\begin{gathered}
 W=2+z=w/D,\quad C=W/2,\quad x=m-l,\quad B=(1+x)C,\quad L=(1-x)C,\quad I=iW,\\
 a=(3-x)/2,\quad b=(3+x)/2,\quad M=2B-d+r,\quad N=M+x+h\ge2L-c,\quad r\ge0,\quad i\le h\le2i,\\
 u+i=C-y-j_0,\quad v=C-y+j_0,\quad s=C+\Delta-i+y+j_0,\quad t=C+\Delta-i+y-j_0 .
\end{gathered}
\]
Thus \(j_0\) denotes the asymmetry of the two midpoint orders in Padé. We have the inequalities (1)–(3) there and (1) of Loss. In particular
\[
\begin{gathered}
 1/80<z\le1,\quad x\ge0,\quad (3W+1)x\le3(1-z),\quad
 0\le32i\le3(1-z),\quad 9i\le2z,\\
 N\le B/2+3b/2,\quad c\ge2I,\quad 0\le d\le3/2,\quad
 y\ge c+xW/2+|j_0|,\quad 2y+\Delta\le1-z+i,\quad 0\le3\Delta\le2z,\\
 3\Delta+y+5|j_0|+d+2c-3i+xW/2\le2z,\\
 3\Delta+y+5|j_0|+3d-5i-3xW/2\le2z .                              \tag{1}
\end{gathered}
\]
For the bound on \(2y+\Delta\) use \(W+H\le n\le3+u+v\) in Padé. For the last line use \(\rho\le z+B-d+i-\max(u+i,v)\) instead of the estimate from the other side.

## The two endpoints

Write \(S(\theta),T(\theta)\) for the internal weighted orders of the pairs as in [Vanish](Dec30IXVanish.md) and continue to \(J=2+W\). These are the orders before removing any new content. Let
\[
              \sigma=(S(J)-s)/(1+W),\qquad
              \tau=(T(J)-t)/(1+W),\qquad R_0=\sigma+\tau .
\]
Then \(0\le R_0\le\Delta\). Indeed concavity gives \(S(2)-s\ge\sigma,\ T(2)-t\ge\tau\). Also the least active exponents at the midpoint of each of the two pairs are at least \(\sigma,\tau\) in their respective weighted coordinates. Their widths in (5) of [Tie](Dec30IXTie.md) can therefore be decreased by those amounts before applying the sparse bound. It follows that
\(W+H\le n\le2H+2i-\sigma-\tau\).

The [endpoint bounds](Dec30IXUpperRange.lean) give
\[
\begin{aligned}
  1&\le s,t\le 2-z/2,\qquad 0\le y\le1/2,\qquad
     u\ge h+I,\qquad t-a-u\le0,\qquad d\le y+xW/2+i,\\
  N+S(J)&<J b,\qquad M+T(J)<J a .                                \tag{2}
\end{aligned}
\]
For the last line use \(N\le B/2+3b/2,\ M\le N-x\), \((1+W)\sigma,(1+W)\tau\le8z/3\), and \(3x(W+1)/4\le 27(1-z)/28\).

Use \(U_S,V\) and \(U,V_T\) for the two pairs of cross quotients in Res, and \(k,k'\) for the normalized degrees of \(S,T\) less three. Both are positive by the height bounds
\[
     \epsilon=k+3-W-S(2)\ge0,\qquad
     \epsilon'=k'+3-W-T(2)\ge0 .
\]
Keep \(q,q'\) for the multiplicities at the first and last external rational directions in the internal cross quotient. The proof of (6) of Loss for \(q'\) applies without any leading cancellation. For \(q\), the alternative \(q\ge a\) along a subsequence at finite degree again implies \(d\ge(W-1)/2+2x+8i\), by the price calculation there. But \(d\le y+xW/2+i\le(1-z+i)/2+xW/2+i\), impossible. Thus all the rational factor comparisons used at (8), (9) of Res apply, with the far half-width \(W\) as in [WideFull](Dec30IXWideFull.md).

Write \(Y_S,Y_T\) for the orders of \(U_S,V_T\) at internal weight \(J\), and \(U_1=b+v-i,\ V_1=a-h+i+u\) for their midpoint orders. We have
\[
             Y_S=N+S(J)-h-\kappa,\qquad
             Y_T=M+T(J),\qquad 0\le\kappa\le I .                 \tag{3}
\]
Indeed in frame 1 at this weight the product of \(V\) with the right pair has order at least \(v+Jb\). The other product in (1) of Res therefore has order \(N+S(J)\), and the left pair has order \(h+\kappa\) by the slope bound. In frame 2 the product of \(U\) with the left pair has order at least \(u+Ja-h-I\), whereas the right pair has order zero. This proves (3).

The same strict comparisons hold on a left neighborhood of \(J\) in each sufficiently large finite realization. The rational factors in Res give \(q'\) roots of \(U_S\) and \(q\) roots of \(V_T\) at distance \(J\), in their respective charts. By the root formula for changes of weight, the slopes immediately before \(J\) for these two forms are at least \(q',q\). The pair orders in their products in the syzygies have nonnegative slopes, so the same lower bounds apply to \(S,T\). Concavity gives
\[
                S(J)-S(2)\ge Wq',\qquad T(J)-T(2)\ge Wq .
\]

## The two lower bounds

Write \(g,g'\) for the external weighted orders at distance \(W\) of \(U_S,V_T\), each in its own frame. The coefficient bounds of Res and WideFull are
\[
 \begin{aligned}
 Y_S&\le S(2)+x+M-g'+\epsilon-q+Wq',\\
 Y_T&\le T(2)-x-h+N-g+\epsilon'-q'+Wq .
 \end{aligned}
\]
Thus (3) gives \(\epsilon\ge g'-I,\ \epsilon'\ge g\). This is our first lower bound.
\[
                k+k'\ge 2W+s+t-6+g+g'-I+R_0.                   \tag{4}
\]

For the other, keep the unweighted contents \(z_V=\nu(V)=\nu(U_S)\), \(z_U=\nu(U)=\nu(V_T)\). Define
\[
    Z=z_U+z_V,\qquad G=N-L+2I,\qquad G'=M-B-I,\qquad H_0=\max(0,I-r).
\]
We have
\[
                     g\ge G+z_V,\qquad g'\ge G'+H_0+z_U .        \tag{5}
\]
These are the estimates at (6) of Res and in WideFull with the [contents](Dec30IXContent.md) retained. Indeed let \(\gamma\) denote the degree of a weighted leading reduction at the first external direction as at (24) of [Block](Dec30IXBlock.md). In the first alternative there,
\[
                  N\le L-c+(\omega+\gamma)W,\qquad g\ge z_V+\gamma W .
\]
Use \(c\ge(2i+\omega)W\). In the second alternative \(N\le g\), and \(z_V\le L-c\). At the second external direction, the first alternative gives
\[
  M\le B-d+c_1+(\omega'+\gamma')W,\qquad g'\ge z_U+\gamma' W ,
\]
where \(c_1\le I\) is the order increase of the left pair from the last middle frame through one more half-gap. Here also \(M\ge2B-d+c_1\) by the opposite extreme coefficient estimate in Content, since the further increase through the full gap dominates \(c_1\). Consequently \(g'\ge M-B-I+z_U\) and \(g'\ge B-d+z_U\) by \(d\ge\omega'W\). In the second alternative \(M\le g'\) and \(z_U\le B-d\), with the same conclusions.

Now \(V\) has degree \(k+a\), internal midpoint order \(v\), and external weighted order at least \(W(a-i)+g\) by Res. Take any coefficient active without weighting. Its two complementary exponents are at least \(v-z_V\) and \(a-i+(g-z_V)/W\), respectively. Applying the same argument to \(V_T\), with its two orders \(V_1,g'\), gives
\[
 \begin{aligned}
       W k &\ge W(v-i-z_V)+g-z_V,\\
       W k'&\ge W(u+i-h-z_U)+g'-z_U .
 \end{aligned}
\]
This is the other lower bound.
\[
                W(k+k')\ge W(u+v-h-Z)+g+g'-Z .                  \tag{6}
\]

## The upper bound

The external root gains in Res and WideFull are unchanged, including the total angular width bound \(i\). At distance \(\theta\) internally use the following target at roots of \(U_S\).
\[
 N+s\min(\theta,1)+\sigma\min\big(\max(\theta-1,0),1+W\big)-b\min(\theta,J).
\]
The first two additions recover a lower bound for \(S(\theta)\) by concavity. At distances less than \(J\) the right pair has a unique active index since its original displacement exceeds \(W\). At distance at least \(J\) the target is negative by (2). For the roots of \(V_T\) use \(M,t,\tau,a\) in place of \(N,s,\sigma,b\). The angular comparison (11) of Res costs at most \(M\) per unit width as before. Indeed at distance at most one the target minus the weighted order of \(U\) is at most \(M+(t-a-u)\theta\le M\), and the difference is nonincreasing beyond one since \(\tau<a\).

Set \(f_S=a(B-d+b)+b(L-c)\) and \(f_T=a(B-d)+b(L-c+a-h)\). Inserting these targets into the root formula and using the Sylvester bound gives
\[
\begin{aligned}
 W k &\le f_S-bN-g+bY_S-sU_1-\sigma(Y_S-U_1),\\
 W k'&\le f_T-aM-(1-2i)g'+aY_T-tV_1-\tau(Y_T-V_1)+Mi .
\end{aligned}
\]
We have discarded the costs of the unweighted contents with coefficients \(k+2-s,\ k'+2+2i-t\), both nonnegative by (2). As in Res one can use the actual degrees before normalization and reduce each target by \(o(1)\) to allow for any differences on the bounded weight intervals.

Substitute (3). The resulting coefficients of the slope gains \(\sigma,\tau\), after dropping negative quadratic terms, are respectively
\[
   (1+W)b+U_1-N-s+h=3+L+d-r-\Delta-2y,\qquad
   (1+W)a+V_1-M-t=3+L+d-r-\Delta-2y-x(W+1)+i-h .
\]
Both are at most \(3+C\) by (1), (2). We have also dropped \(-(b-\sigma)\kappa\). Define
\[
                   F=f_S+f_T-b h-s(v-i)-t(u+i-h)+Mi .
\]
Our [upper bound](Dec30IXUpperCount.lean) is therefore
\[
              W(k+k')\le F-g-(1-2i)g'+(3+C)R_0 .                \tag{7}
\]

## Two choices of weight

Let \(1/2\le\theta\le2/3\), and put \(A=W(u+v-h)\) and \(B_0=2W+s+t-6-I\). Use (4) with weight \(\theta\) and (6) with weight \(1-\theta\), comparing the result with (7). By (5) the remaining cost of \(Z\) in the lower bound is \((2\theta-1)W Z\), which we can drop. Use \(R_0\le\Delta\). The [combined bound](Dec30IXUpperMix.lean) reads
\[
 \begin{aligned}
 0\le\Phi_\theta={}& F-A-2G-(2-2i)G'+\theta\big(A+G+G'-W(B_0+G+G')\big)\\
                   &+(3+C-\theta W)\Delta-(2-2i+\theta(W-1))H_0 .
 \end{aligned}
\]
We give the details of the remaining polynomial inequalities. In the [expansions](Dec30IXUpperFormula.lean) use \(h_1=h-i,\ c_*=c-2I\), both nonnegative. First
\[
                 \Phi_{1/2}\le
             3/2-15z/2-3z^2+2y^2+Wd-17i/2-11x .
\]
Indeed the terms with \(\Delta,h_1\) are
\[
    \Delta(2i+2y-2z-1)+h_1(\Delta-i-j_0+y-x+z/2-7/2)\le0
\]
by \(2y+\Delta\le1-z+i,\ |j_0|\le y,\ 9i\le2z\). Use \(d x\le3x/2\), and the remaining omitted terms are nonpositive.

If \(z\ge1/4\), use \(2y^2\le(1-z+i)y\) and \(3d\le2z-y+5i+3xW/2\) from (1). Then \(\Phi_{1/2}\le3/2-37z/6-7z^2/3<0\), using \(W\le3,\ y\le1\) and \(1-z-W/3\le0\). Thus [the first bound](Dec30IXUpperCoarse.lean) gives \(z<1/4\). Also \(x\le1/4\), since (1) and \(y\ge c+xW/2\) give \(xW\le2z\).

Next use \(N\ge2L-c\) to bound \(d\), and keep most of the extra gain from \(H_0\).
\[
           d\le(2W+1)x+h+c+r,\qquad
 (2-2i+\theta(W-1))H_0\ge (2-2i+\theta(W-1)-1/10)(I-r).
\]
The coefficient of \(d\) in the expansion is \(1+2\theta(W-1)+x-3i>0\). Substitution gives
\[
         0\le\Phi_\theta\le
   1/2+2\theta-(5+5\theta)z-(3/2+3\theta)z^2+2y^2+(2-4\theta)(2+z)y . \tag{8}
\]
For clarity, the discarded terms after the two substitutions are
\[
\begin{aligned}
 &\Delta\big(2+2i+2y-z/2-\theta(3z+6)\big)
       + h_1\big(\Delta-\theta-4i-j_0+y+3z/2-1\big)\\
 &+c_*\big(2\theta(z+1)-3i-2\big)
       +r\big(\theta(z+1)-2i+x-11/10\big)-i^2(6z+17)-2j_0^2\\
 &+i\big(\theta(3z^2+11z+9)-x(4z+11)-19z/10-39/5\big)\\
 &+x\big(x(z+5/2)+\theta(2z^2+7z+5)-2z-5\big).
\end{aligned}
\]
These are all nonpositive by \(0\le z,x\le1/4,\ \Delta+2y\le1-z+i,\ |j_0|\le y,\ 9i\le2z\).

Finally, if \(z\ge19/100\), (8) at \(\theta=1/2\) forces \(y>1/8\). But at \(\theta=2/3\) the right side is negative for \(1/8\le y\le1/2\), by convexity and the two endpoint values. This [contradiction](Dec30IXUpperFine.lean) proves the theorem.

## Verification scope

The six linked Upper modules check the stated real inequalities given their inputs. The algebraic setting, root formulas, endpoint identities, passage to limits and assembly are paper arguments. The interior of the stated width interval, other configurations for the centered-row question and the three-cube conjecture remain open here.
