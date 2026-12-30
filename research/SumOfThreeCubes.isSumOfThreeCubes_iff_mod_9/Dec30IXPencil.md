# Three nearby conics and the length of an unchanged law

**Paper theorem.** Use the [one-prime centered-row hypotheses](Dec30IXBridge.md) with \(E\) supported on the denominator prime \(p\), and with any \(\eta_0<2/5\). Suppose that at all sufficiently large balanced powers the primitive interpolation graph has degree at most two. Then there are infinitely many pairs of consecutive balanced powers \(p^h,p^{h'}\) satisfying
\[
                         h'-h>10^{-12}h .
\]
Thus the amount of allowed imbalance in this degree range can be taken independent of the distance from \(2/5\). There is no assertion that all the gaps satisfy the reverse inequality. The high-degree case near \(2/5\) also remains open, and the theorem does not supply a row for any new level.

The constants in this argument were chosen for convenience. The proof uses both a linear relation obtained from three neighboring quadratic laws and a second application of the scalar test within a single unchanged law.

## Local notation and price

Use \(r,s_*\in\mathbb Z_p\), \(\Lambda_B\) and the [scalar test](Dec30IXBridge.md) there, with \(B=p^h\) and lift \(k\equiv Gs_*x\bmod B\) for horizontal vector \((x,y)\). We may use the exponent \(3/5\) in that test. A balanced basis matrix \(U\) has columns of norm \(O_p(\sqrt B)\) and determinant \(B\). It has inverse of norm \(O_p(1/\sqrt B)\). Write \(\mathcal L\) for the mark \(s_*\) times its first row, viewed as a linear form.

For clarity, the [primitive graphs](Dec30IXJetGap.md) used in the theorem are obtained with a fixed \(\eta\) strictly between \(\eta_0\) and \(2/5\), close enough to \(2/5\) that
\[
          0<\sigma=3/2-1/(2\eta)<1/4,\qquad \tau=1/2+\sigma.
\]
The fixed-menu and diagonal interpolation arguments there apply with the degree cutoff chosen large enough to have \((t+1)\sigma+t\tau<t\). Their degree bound from the resultant at \(.388\) is not used. The hypothesis here concerns the reduced degree. At each large balanced power we thus have integer homogeneous forms \(A,D\) of degrees \(d,d-1\) for \(d=1\) or \(2\), with no common homogeneous factor, and \(D\) has a unit coefficient at \(p\). The pair has no common integer content. Let \(z\) be the minimal nonnegative loss such that
\[
          A-\mathcal L D\equiv0\pmod{p^{h-z}} .
\]
We use base \(p\) logarithms with \(\log 0=-\infty\), and set
\[
 u=\log\|D\|,\quad V=\max(u,\log\|A\|-h/2),\quad
 b=V-u,\quad Z=h/4-V,\quad \gamma=Z-z .
\]
Thus \(V+z\le\sigma h+o(h)\). The symbols \(u,b,Z\) in this note refer to these heights.

In addition to \(b\ge0,\ Z\ge z\), we have in the limit
\[
                              b\ge (2/3)Z-z.                        \tag{1}
\]
In fact in a fixed menu one can choose a short direction with \(|D|\) comparable to its coefficient height and \(v_p(D)=O(1)\). For a linear denominator take sufficiently many evaluations at \((1,i)\). All but at most one have bounded valuation by interpolation, and two of the remaining evaluations control the height. For a constant denominator the assertion is immediate. The direction has nonzero physical first coordinate. Apply the scalar test at \(p^{h-z}\) with denominator as multiplier and its full prime-to-\(p\) part as divisor, adjusting signs. The two costs have logarithms at most \(h/2+V+O(1)\), well below \(h-z\), so
\(h/2+V\ge (3/5)(h-z+u)+o(h)\). This is (1).

Unless otherwise specified, comparisons of logarithms will be on subsequences after dividing by the scale \(h\), or another stated comparable scale, and taking limits. We continue to write the same letters for the scaled quantities. Equivalently all upper bounds in the exponent comparisons have errors \(o(h)\). Strict margins are used to obtain eventual statements for the fixed row.

## Comparisons and no returns

By an unchanged law we mean an unchanged rational function of the **physical** horizontal vector \(w\), given by \(A(U^{-1}w)/D(U^{-1}w)\). At two balanced logarithmic scales \(h,h+x\) of bounded ratio, the later basis is \(U M\), with \(M\) integral, \(\det M=p^x,\ \|M\|\ll p^{x/2},\ \|M^{-1}\|\ll p^{-x/2}\).

If the laws differ, the nonzero form
\[
               (A\circ M)D'-(D\circ M)A'
\]
has valuation at least \(h-\max(z,z')\). Its logarithmic height is at most \(h/2+x+V+V'-\min(b,b')\). This uses only \(d\le2\) for the earlier law. We obtain
\[
       \gamma+\gamma'+\min(z,z')+\min(b,b')\le 5x/4 .                  \tag{2}
\]

Suppose next that a quadratic law at \(p^a\) occurs again at \(p^{a+E}\). At each intermediate balanced power \(p^{a+x}\) write \(M_x\) for the basis matrix relative to the first one. At \(p^a\) define
\[
        F=(A-\mathcal L D)/p^{a-z_a},\qquad
        q(x)=v_p(D\circ M_x),\qquad f(x)=v_p(F\circ M_x),
\]
using the minimum valuation over coefficients. In the two \(p\)-adic coordinates \(X_0=w_x,\ Y_0=(w_y-rw_x)/p^a\) of the initial basis, composition imposes \(p^x\mid Y_0\). These coordinates are unimodular over \(\mathbb Z_p\). As \(D\) is linear with a unit coefficient, we have
\[
       q(x)=\min(x,q),\qquad q=q(E),\qquad
       f(x)=\min(f_0,f_1+x,f_2+2x),                                   \tag{3}
\]
where the \(f_i\) are the initial orders of the three coefficients of \(F\) in these coordinates. This extends the order functions to the whole real interval.

For the transformed law divide the composed pair by \(p^{q(x)}\). The height and loss expressions are
\[
\begin{split}
 V_{a+x}&=V_a+x/2-q(x)+O(1),\quad u_{a+x}=u_a+x/2-q(x)+O(1),\\
 Z_{a+x}&=Z_a+q(x)-x/4+O(1),\\
 z_{a+x}&=\max(0,z_a+x+q(x)-f(x)),\\
 \gamma_{a+x}&=\min\big(Z_a+q(x)-x/4,\ \gamma_a+f(x)-5x/4\big)+O(1).
\end{split}                                                          \tag{4}
\]
At the endpoints the transformed pair is the actual primitive pair up to sign, since off \(p\) the matrix is invertible, and the actual denominator has unit content at \(p\). The last height expression without the bounded error is concave. Consequently, since the two endpoints have \(\gamma\ge(1/4-\sigma)(a+x)+o(a)\), all intermediate balanced powers have this same strict margin in the transformed expression. In particular \(z_{a+x}<a+x\), so the transformed pair really is integral at \(p\) with the indicated congruence. It is integral away from \(p\) as well. The cross product with the actual law at that same balanced power must vanish by the strict height margin against the available precision. This proves that a quadratic law cannot disappear and then return in a bounded ratio of scales. It also proves (4) for the actual graphs on an unchanged interval, with \(b=V-u\) constant up to \(O(1)\).

## The first loss on a long interval is small

Assume for contradiction that all sufficiently late gaps satisfy \(h'-h\le\varepsilon h\), where \(\varepsilon=10^{-12}\). There must be infinitely many changes, since a fixed nonlinear law contradicts the primitive sample height bound of the [balanced argument](Dec30Ladder.md), and an eventual linear law is impossible by the [linear bridge](Dec30IXBridge.md).

Take an unchanged quadratic interval whose first logarithmic scale \(a\) is just after a change. We allow truncation at a later balanced power \(a+E\), and for the estimates take
\[
                10000\kappa\le E\le a/2,\qquad \kappa=\varepsilon a .
\]
By (2) at the preceding change, \(\gamma_a\le 5\kappa/4\) and \(\min(z_{\rm prev},z_a)\le5\kappa/4\). At the far end, (4) and \(\gamma_{a+E}\ge0\) give
\[
                f_0\ge 5E/4-2\kappa,\qquad f_1\ge E/4-2\kappa.          \tag{5}
\]
We claim that \(z_a\le100\kappa\) in the limit.

Otherwise take a subsequence with \(z_a\ge100\kappa\) in the limit. Let \(M\) be the change from the preceding balanced basis. Consider the actual integer binary form
\[
       C=\frac{(A_{\rm prev}\circ M)D_a-(D_{\rm prev}\circ M)A_a}
                  {p^{a-z_a}} .
\]
The preceding congruence has precision exceeding \(a-z_a\) by at least \(97\kappa\), with room for the limiting errors. Hence the form is integral. It is nonzero, of degree two or three, with logarithmic height at most \(5\kappa/4+o(a)\) by the same cross estimate as (2). After subtracting the common mark, it satisfies
\[
             C\equiv -(D_{\rm prev}\circ M)F
                            \pmod {p^{\lfloor 96\kappa\rfloor}} .
\]
By (5) the right side is divisible as a polynomial by \(Y_0^2\) modulo this power.

Choose a bounded integral unimodular basis of the coefficient lattice in which the last basis vector \(v\) satisfies \(Y_0(v)\) a unit and \(C(v)\ne0\). Indeed start with a vector having a coefficient equal to one and \(Y_0\) a unit, complete it to a bounded basis, and vary it by bounded multiples of \(p\) times the other basis vector. At most three of these choices can be lost. In the new coordinates the equation \(Y_0=0\) has a representative \((1,t)\) over \(\mathbb Z_p\). The polynomial \(P(T)=C(1,T)\) has degree at least two. Both \(P(t)\) and \(P'(t)\) vanish modulo \(p^{\lfloor96\kappa\rfloor}\).

Here is a direct [integer double-root argument](Dec30IXPencilRoot.lean). For \(P=A T^3+B T^2+C_1 T+D_1\) use
\[
  9A P-(3A T+B)P'=(6A C_1-2B^2)T+9A D_1-B C_1 .
\]
If the two coefficients vanish, then \(3A P'=(3A T+B)^2\), with \(3A,B\) not both zero. Apply either identity to an integer representative of \(t\). It gives integers \(x,y\), not both zero, of logarithmic size at most \(5\kappa/2+o(a)\), satisfying
\(xt+y\equiv0\bmod p^{\lfloor45\kappa\rfloor}\).

Thus the physical vector with new basis coefficients \((x,-y)\) is nonzero, has logarithmic size at most \(a/2+5\kappa/2+o(a)\), and lies in \(\Lambda_{p^{a+\lfloor40\kappa\rfloor}}\). But the preceding or equal balanced power has logarithmic scale at least \((a+\lfloor40\kappa\rfloor)/(1+\varepsilon)\). Its shortest vector bound excludes this size. This proves the claim.

## A length bound and a loss in the denominator

We now have \(0\le Z_a\le102\kappa,\ q\ge E/4-102\kappa\) by (4), and (5) holds. We can use a balanced power within \(2\kappa\) of \(a+E/4\), and one within \(2\kappa\) of \(a+q\), both inside the interval. This follows from the assumed gap bound and \(E\le a/2\).

At the first such power write \(x\) for the increase in logarithmic scale. Then (3) gives \(f(x)\ge E/2-6\kappa\), so (4) gives \(Z_{a+x}\ge 3E/16-103\kappa,\ z_{a+x}\le110\kappa\). At the second, \(f(x)\ge E/4+q-106\kappa\), giving \(Z_{a+x}\ge3q/4-3\kappa,\ z_{a+x}\le q-E/4+210\kappa\). In particular by (1) at the two powers,
\[
             b\ge E/10,\qquad b\ge E/4-q/2-212\kappa .                \tag{6}
\]

Set \(R=\operatorname{Res}(A_a,D_a)\ne0,\ \rho=v_p(R)-a+z_a\). By subtracting the mark in the resultant, \(\rho\) is the order of \(\operatorname{Res}(F,D_a)\). The primitive root vector of \(D_a\) over \(\mathbb Z_p\) lies in \(p^q\mid Y_0\), since in the coordinates of (3) the coefficient of \(X_0\) in \(D_a\) has order at least \(q\). Evaluation there gives
\[
 \rho\ge f(q)\ge E/4+q-106\kappa,\qquad \rho+2b\le a/4.
\]
The second bound follows from \(|R|\ll\|A_a\|\|D_a\|^2\) and the height constraints. Combining with (6) gives \(E\le .334a\) in the limit.

[Lean verifies the two price comparisons and the length bound](Dec30IXPencilRough.lean) for their input inequalities. The [zero-error version](Dec30IXPencilInterval.lean) gives \(b\ge E/8\) and \(E\le a/3\), and that file also checks the arithmetic in (2).

Consequently every sufficiently late maximal run of an unchanged quadratic law, starting at \(a\), has length \(E\) satisfying
\[
 E\le .335a,\qquad E\ge11000\varepsilon a\ \Longrightarrow\ b\ge E/11  \tag{7}
\]
at its endpoints. To see this, a run reaching beyond \(a+a/2\) could first be truncated at a balanced power between \(1.34a\) and \(1.35a\). For the remaining runs take a subsequence violating one of (7) and divide all logarithms by \(a\). The limiting bounds just proved contradict the violation, and bounded norm factors do not affect those bounds.

## Scales with a small linear form

Call an integer scale \(h\) good if some nonzero integral linear form \(\pi(X,Y,Z)\) satisfies
\[
                 \|\pi\|\le p^{.251 h},\qquad
                 \pi(1,r,s_*)\equiv0\bmod p^h .
\]
A balanced power with a linear graph is good when large. Indeed the form
\[
        p^z\left(p^{-h}A(\operatorname{adj}U\,(X,Y)^t)-D Z\right)
\]
is integral by the mark congruence, has logarithmic height at most \(h/4+o(h)\), and has the required precision since both entries of \(\operatorname{adj}U\,(1,r)^t\) have order at least \(h\).

There are arbitrarily large windows \([N,1.37N]\) containing no good scale. Otherwise successive sufficiently late good scales have ratio at most \(1.375\). By the [cross-product test](Dec30IXSpanVector.lean) their forms must be proportional, since \(.251(1+1.375)<3/5\). The resulting fixed primitive linear form has unbounded precision, even after the possible common integer multiples are removed. This gives a rational linear relation at \((1,r,s_*)\), impossible by irrationality of \(r\) and the scalar test as in the [linear bridge](Dec30IXBridge.md).

Take such a window. Every balanced power in it has a quadratic law. Work in a subinterval of length \(N/5000\), and let \(h\) be the first balanced scale there. We claim that the physical quadratic conics in the subinterval span a rational vector space of dimension at most two. For the basis \(U_i\) at \(h_i\) write
\[
   \mathcal P_i=F_i-G_i Z,\qquad
   F_i=p^{z_i-h_i} A_i(\operatorname{adj}U_i\,(X,Y)^t),\quad
   G_i=p^{z_i} D_i(\operatorname{adj}U_i\,(X,Y)^t).
\]
Here \(Z\) inside the polynomial denotes the third variable. By the same mark substitution as in the [three-graph argument](Dec30IXSpan.md), these forms are integral, have logarithmic height at most \(3h_i/4+o(h_i)\), and satisfy \(v_p(\mathcal P_i(1,r,s_*))\ge2h_i\).

Suppose three of them are independent. Take \(w=(x,y)\) primitive of size comparable to \(p^{h/2}\) in \(\Lambda_{p^h}\), with \(x\) a unit and \(v_p(y-rx)=h\). Choose it so that
\[
                     F_1(w)G_2(w)-F_2(w)G_1(w)\ne0 .
\]
The latter binary cubic is nonzero since the two laws are distinct. As in the [two-direction choice](Dec30IXPolar.md), the two independent functionals \(X_0,Y_0\) at \(h\) can be made units on a bounded coefficient vector with one coefficient equal to one. Complete it to a basis and vary by bounded multiples of \(p\) times the other basis vector, avoiding at most three roots. The physical vector is primitive as only \(p\) can divide both coordinates of the image of a primitive coefficient vector.

We have \(p^h\mid G_i(w)\) and \(v_p(F_i(w)-s_* xG_i(w))\ge 2h\). Hence all three evaluation determinants are divisible by \(p^{3h}\). Define
\[
               c_i=\frac{F_j(w)G_k(w)-F_k(w)G_j(w)}{p^{3h}}
             \qquad ((i,j,k)\text{ cyclic}).
\]
With \(d=\max_i(h_i-h)\le N/5000\) we have
\[
                     \log\max_i|c_i|\le 3d/2+o(h).
\]
This follows by inserting the heights of \(w,\mathcal P_i\) in each product, quadratic times linear.

The nonzero form \(\sum c_i\mathcal P_i\) vanishes at \((x,y,Z)\) for all \(Z\). Thus it is \((xY-yX)\pi\) with \(\pi\) an integral linear form. The exact order of \(x r-y\) gives precision at least \(h\) for \(\pi(1,r,s_*)\). The logarithmic height of \(\pi\) is at most
\[
                    3d/2+3(h+d)/4-h/2+o(h)<.251 h .
\]
This contradicts absence of good scales. [The minor identities](Dec30IXPencilMinor.lean), [the linear factor](Dec30IXPencilPlane.lean) and [the construction of the plane](Dec30IXPencilTriple.lean) are verified in Lean for their finite integer hypotheses.

In a two-dimensional space of these conics, the binary cross differences of any two distinct laws are all scalar multiples of the same nonzero cubic. Each change within the subinterval gives a distinct rational root of that cubic. Indeed the adjacent graphs have a shared value at the primitive horizontal vector associated with their gap by the [midpoint comparison](Dec30IXSpan.md). Such vectors for different changing gaps are distinct in direction since the exact valuation of \(y-rx\) for the primitive vector belongs to the interior of its gap. Changes at bounded gaps are already excluded by the strict \(\sigma<1/4\) and the ordinary cross estimate. There are therefore at most three changes within the subinterval.

## Overlap

Inside each such subinterval, at most four maximal runs are represented. Their lengths here refer to the full maximal runs, including any portions outside the subinterval. Take a sequence of windows tending to infinity and the fixed grid of subintervals of length \(N/5000\), starting at \(N\) and advancing by \(N/10000\) until the last right endpoint \(1.37N\). Work in limits after dividing by \(N\), or equivalently use the following estimates with \(o(N)\) errors. There are only finitely many grid positions and at most four runs at each. By (7) all the starting scales of the represented runs are comparable with \(N\).

Delete the shortest remaining run at each step until one remains. If the total length already deleted is \(L\), two consecutive retained runs in this subinterval have their facing endpoints at distance at most \(L+6\varepsilon N\), since there were at most three gaps between runs and each is at most \(2\varepsilon N\). The laws of the retained runs differ by the no-return argument. By (2) and (7), the next deleted length \(d\) therefore satisfies
\[
          d\le 16\cdot10^{-9}N
          \qquad\text{or}\qquad
          d/11\le (5/4)(L+6\varepsilon N).
\]
The first alternative covers a run shorter than \(11000\varepsilon a\). Thus
\[
            L+d\le 15 L+17\cdot10^{-9}N .
\]
Starting at zero and taking at most three steps gives total deleted length below \(5\cdot10^{-6}N\). Including the gap pieces at both ends and between runs, the surviving run covers the subinterval except for length at most \(6\cdot10^{-6}N\) in the limit.

Neighboring grid positions overlap by \(N/10000\), so their surviving runs must coincide. A single run starts by \(N+N/5000\) and ends after \(1.37N-N/5000\), contrary to (7). The margins here are strict, so taking limits does not affect the overlap contradiction. [Lean checks the rational scale comparisons](Dec30IXPencilRates.lean). This proves the paper theorem.

The Lean proofs in this note concern the indicated finite identities and inequalities. The graph construction at general exponent, transfer between balanced bases, asymptotic reduction and assembly of the paper theorem are not claimed as Lean proofs.
