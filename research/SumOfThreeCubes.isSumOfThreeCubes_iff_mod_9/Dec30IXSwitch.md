# A common factor at changes of interpolation law

**Paper theorem.** In the [single-prime centered-row setup](Dec30IXBridge.md) with \(E\) supported on the denominator prime \(p\) and \(\eta_0<2/5\), suppose the reduced interpolation laws at all sufficiently large balanced powers have degree at most seven. There is an absolute \(\epsilon>0\) such that infinitely many consecutive balanced exponents satisfy \(h'>(1+\epsilon)h\).

There is also a reduction valid for every **fixed** degree bound. In the limiting setup below, an arbitrarily long chain of runs connected only by quadratic axial factors is impossible. The remaining issue for this argument in higher degrees is a cubic axial factor. Here “quadratic” and “cubic” refer to the degree of a factor of the cross of two successive laws. The laws themselves may have much higher degree.

This extends the [degree-four result](Dec30IXKink.md). The proof first looks at an actual gap, before dividing heights and valuations by the limiting scale. It then uses both horizontal directions throughout a sequence of runs. Large relative gaps and the construction of the row remain separate problems.

## Setup

Use the [Axis argument](Dec30IXAxis.md) with a fixed upper degree \(D_*\) in place of three. Suppose the conclusion fails, so we can take rows with all sufficiently late ratios of consecutive balanced exponents tending uniformly to one. Use scales \(N\) tending to infinity as fast as necessary in these rows. All balanced exponents \(h\) with \(h/N\) in a fixed compact positive interval have strict margins \(\gamma\) tending to infinity before scaling. In particular we can make these margins arbitrarily large relative to the logarithms of all bounded-degree and basis constants. This uses the positive row-dependent margin in (1) of Axis.

As there, take limits along a free ultrafilter, dividing logarithms to base \(p\) and \(p\)-adic valuations by \(N\). We specify explicitly where we use the original, unscaled quantities. A small integral form has unscaled logarithmic height \(o(N)\). Leading reduction retains coefficients of limiting valuation zero among coefficients of nonnegative limiting valuation. We use the \(p\)-adic horizontal coordinates
\[
  X=w_x,\qquad Y=(w_y-rw_x)/p^h.
\]
They differ from the short-basis coefficient coordinates by an invertible integral \(p\)-adic change. The directions \(Y=0\) and \(X=0\) are called forward and backward respectively.

The passage to runs in Axis works for every fixed \(D_*\). At a zero of the first limiting excess in top degree, the minimal degree with zero first excess has at most two zero minima, by the same rank argument. The slopes in the local sum for \(j=1,2\) are integers minus \(j(d/2-1/4)\), hence nonzero. Thus every nonempty subset of the closed zero set in the positive half-line has an isolated point. The components of the complement are runs of fixed physical laws with finite positive endpoints. In particular there are arbitrarily long strings of consecutive runs separated by isolated points. Indeed a locally finite zero set gives such strings since every run has two finite positive ends. At an accumulation point one uses the last paragraph of the isolated-point argument in Axis.

We work in arbitrarily long finite strings. We can discard a bounded number of runs at either end whenever neighbors are required. Denote the normalized pair and the residual by \((\bar A,\bar D)\) and \(F=(\bar A-\mathcal L\bar D)/p^h\) as in Axis, and put
\[
  V=(\bar D,F),\qquad \Phi=(Y\bar D,F),\qquad
  m=d-1,\qquad \lambda=m/2-1/4,\qquad L=m/2+1/4 .
\]
The degree of \(F\) is \(d\), that of \(\bar D\) is \(m\), and \(v(V)=0\). Use \(b\ge0\) for the price, the height difference of the pair and its denominator in Axis. On a run \([0,E]\) of length \(E\) in the scaled variable, independent of the arithmetic progression step, we have
\[
\begin{aligned}
q(t)&=v(\bar D_{\rm start}(X,p^tY)),&
f(t)&=v(F_{\rm start}(X,p^tY)),\\
\gamma(t)&=\min\{q(t)-\lambda t,\ f(t)-(\lambda+1)t\},&
z(t)&=q(t)-\lambda t-\gamma(t).
\end{aligned}
\]
The margin \(\gamma\) is positive in the interior and zero at the ends. The price is constant and \(b=0\) implies \(z\ge2\gamma\). In the leading reduction of \(\Phi\) all active \(X\)-indices are \(<L\) initially and \(>L\) terminally. An endpoint pair with constant projective direction and nonzero first component implies \(b>0\), since the denominator continues to attain the minimum on a short interior interval.

An isolated change from law \(P\) of degree \(d\) to law \(R\) of degree \(s\) gives a nonzero small integer form in basis coordinates
\[
 C(P,R)= F_P\bar D_R-\bar D_P F_R
       =(\bar A_P\bar D_R-\bar D_P\bar A_R)/p^h
\]
of degree \(d+s-1\). The smaller price is zero and the smaller endpoint loss \(z\) is zero. We can include other critical laws at this same limiting point, for example an actual law immediately after \(P\) or before \(R\) in the original rows. The first and last actual powers carrying a run's law in its consecutive block approach the corresponding endpoints. Intermediate distances \(o(N)\) in exponents preserve all limiting comparisons on transporting to a common frame. The same small-cross facts apply to every distinct pair of these critical laws.

By the small-factor argument in Axis, if such a cross has positive leading order in \(X\), there is a unique primitive irreducible factor responsible for it. That factor has degree at least two and its leading zero there is simple. Its multiplicity is the indicated order. The same holds at \(Y\). Uniqueness also holds across the different nonzero small crosses in a common frame. We use the term *axial factor* for such an irreducible factor. Irreducibles and their multiplicities are taken over the rationals in the original rows. At different frames they are compared up to proportionality in physical coordinates.


## The cost of a common factor at an actual gap

Write \(\operatorname{ord}_X,\operatorname{ord}_Y\) for orders in leading reduction, taking the minimum on a pair and \(+\infty\) on a zero component. At a limiting change \(P\to R\), put
\[
 a=\operatorname{ord}_X V_P,\quad c=\operatorname{ord}_Y V_P,\quad
 h_0=\operatorname{ord}_Y\Phi_P,\qquad
 j=\operatorname{ord}_X V_R,\quad g=\operatorname{ord}_Y V_R .
\]
The endpoint support conditions give
\[
 2a\ge d,\qquad 2c\le d,\qquad c\le h_0,\qquad
 2j<s,\qquad 2g+1\ge s.                                      \tag{1}
\]

Suppose one primitive irreducible \(Q\) vanishes in leading reduction at **both** axes and has multiplicity \(e\) in \(C(P,R)\). Consider the first actual change after \(P\) and the last actual change before \(R\), allowing these to be the same change. Write \(k_+\) and \(k_-\) for the multiplicities of \(Q\) in their respective crosses.

We claim
\[
             k_++2h_0\le d,\qquad k_-+2j\le s-1.                \tag{2}
\]
The argument also applies to any factor vanishing at both axes in the actual cross, without requiring a specified multiplicity in \(C(P,R)\).

For this calculation use **unscaled** heights and valuations. At an actual change with left and right exponents \(H,H'=H+2w\), use the [adapted short bases](Dec30IXBridge.md). The right basis is the left basis times
\[
 T=\begin{pmatrix}p^v&l\\0&p^u\end{pmatrix},
 \qquad u+v=2w,\quad u,v=w+O(1),\quad \|T\|\ll_p p^w .
\]
The forward map in the local \(p\)-adic variables is \(X\mapsto X,\ Y\mapsto p^{2w}Y\). The adjugate in reverse gives \(X\mapsto p^{2w}X,\ Y\mapsto Y\).

For the first actual change, transport \(P\) forward. Its raw numerator and denominator become \(p^{2w}(\bar A_P,\bar D_P)\circ T\), its raw residual becomes \(F_P\circ T\). These expressions are integral in the appropriate rings. The raw pair for the cross, consisting of the denominator and residual, has content of order at least \(2wh_0\). Indeed this is the common substitution in \(\Phi_P\), and terms of lower \(Y\)-order had original valuations \(\gg N\) while \(w=o(N)\). The same power divides the numerator by the residual congruence. Form the integer cross against the actual right law at \(H'\), removing this power. Its logarithmic height is at most
\[
          (d+1/2-2h_0)w-\gamma_{\rm left}-\gamma_{\rm right}+O(1).
\]
This follows from the local height bounds \(3H/4-\gamma_{\rm left}\) and \(H/4-\gamma_{\rm left}\) on the numerator and denominator and the analogous bounds on the right.

For the last change, transport \(R\) back. The raw numerator and denominator become
\[
  p^{-2w}\bar A_R\circ\operatorname{adj}T,\qquad
            \bar D_R\circ\operatorname{adj}T .
\]
The residual is \(F_R\circ\operatorname{adj}T\). This proves integrality even in the first expression, by the congruence and the fact that the only possible denominator is a power of \(p\). Now remove \(2wj\) powers of \(p\) and form the cross at \(H\). The height bound is
\[
          (s-1/2-2j)w-\gamma_{\rm left}-\gamma_{\rm right}+O(1).
\]
Even without removing powers these bounds and nonvanishing show that \(w\) tends to infinity, with all fixed logarithmic constants \(o(w)\) by our choice of scales.

The first basis vector on the left has \(Y\)-coordinate divisible by \(p^u\), and the first one on the right has \(X\)-coordinate divisible by \(p^v\). In each frame take the primitive representative of \(Q\). Its value on that basis vector is a nonzero integer since \(Q\) has degree at least two and is irreducible. Its valuation is at least \(u\) on the left and \(v\) on the right. Here we used the positive limiting orders of the pure coefficients at both axes, which persist over these \(o(N)\) displacements. Hence \(Q\) has logarithmic height at least \(w-O(1)\) in either frame. The height of a product is comparable to the product of heights in bounded degrees. Gauss's lemma and the two upper bounds now give (2), using the half-integer offsets.

For a **cubic** \(Q\), at least one of the two frames in any actual change has logarithmic height of \(Q\) at least \(2w-O(1)\). In the left \(X,Y\) coordinates let \(B_1\) be the valuation of its \(X^2Y\) coefficient. If \(B_1\ge u\), evaluation on the left first vector has order at least \(2u\). Otherwise the forward substitution has content at most \(B_1+u+v\) and the primitive right form has \(XY^2\) coefficient of order at least
\(2(u+v)-(B_1+u+v)\ge v\). Its value on the right first vector has order at least \(2v\). No prime other than \(p\) occurs in the removed content, since the substitution is invertible there. Either orientation is possible in this argument. In particular if both actual degrees are at most seven, applying the forward and backward bounds to **that same gap** without the support gains shows
\[
        \text{the multiplicity of a cubic axial factor
        vanishing at both axes is at most three.}                  \tag{3}
\]
For example in the right frame its doubled multiplicity is at most the actual left degree. [Lean checks the two height comparisons and the cubic alternatives](Dec30IXSwitchGap.lean).

## From actual changes to limiting changes

For any other critical law \(S\) at this change, either both crosses with \(P,R\) are divisible by \(Q^e\), or both have the same multiplicity \(k<e\) of \(Q\). This follows by the alternating minor identity
\[
             V_P C(R,S)-V_R C(P,S)+V_S C(P,R)=0                  \tag{4}
\]
up to a common sign, first using the same identity with rational numerator-denominator pairs. Those pairs are coprime as polynomials, so the smaller multiplicity below \(e\) cannot occur just once. A zero cross causes no issue.

In the second case divide (4) by \(Q^k\) and take leading reduction. All the nonzero quotients are small with nonzero reductions. The first two cross quotients have order zero at each axis by uniqueness of the factor there. Thus \(a>j\) implies \(e-k\le j\) by taking \(X\)-orders, and \(c<g\) implies \(e-k\le c\) by taking \(Y\)-orders. The same comparison works on a single component of the pairs when its two orders differ. These conclusions also hold as lower bounds on either multiplicity in the first case.

Apply this argument to the laws just after \(P\) and just before \(R\). Equations (1) and (2) give
\[
\begin{array}{rl}
 a>j &\Longrightarrow e+j\le s-1,\\
 c<g &\Longrightarrow e+2h_0\le d+c,\\
 c=0<g &\Longrightarrow e+2j\le s-1 .
\end{array}
\]
Together with \(2e\le d+s-1\) these imply the sharp bounds
\[
 \boxed{\quad e\le d,\qquad e\le s-1,\qquad
    e=d\Rightarrow h_0=0,\qquad e=s-1\Rightarrow j=0.\quad}       \tag{5}
\]

Indeed if \(e\ge d\), then \(s\ge d+1\), so \(c<g\) except possibly for \(s=d+1,\ c=g=d/2\). In that case the left denominator has zero leading reduction, since \(\deg\bar D_P=d-1\) and every active \(X\)-index is at least \(d/2\). The right denominator has \(Y\)-order \(d/2\), since its residual has order at least \(d/2+1\). Thus the same bound \(e+2h_0\le d+c\) holds by the component comparison. As \(h_0\ge c\), we get \(e=d,\ h_0=0\). Next if \(e\ge s-1\) we have \(d\ge s-1\), so \(a>j\) except possibly for \(d=s-1=2j\). In that exception \(e=d\), so \(c=0<g\), giving the last comparison above. [Lean checks this arithmetic](Dec30IXSwitchBudget.lean).


## Why there is a common factor

Suppose \(P\) has price zero. Refer to the [content formulas](Dec30IXKink.md) for a run \([0,E]\). Its active residual has \(Y\)-order \(k\) at the start and \(X\)-order \(u\) at the end, where
\[
  k>\lambda+1,\qquad u>L,\qquad
  \alpha=k-(\lambda+1)>0,\quad \beta=u-L>0 .
\]
In the interior
\[
             f=(\lambda+1)t+\gamma,\qquad
             q=f-t+z,\qquad z\ge2\gamma .
\]
Thus \(f\) is concave with initial slope \(k\) and final slope \(d-u\). If the initial denominator is active, its \(Y\)-order is at least \(\lambda+3\alpha=k+2\alpha-1\), by comparing the initial slopes. In reverse the active terminal denominator has \(X\)-order at least \(L+3\beta=u+2\beta\). In particular these integer orders are at least \(k\) and \(u+1\), respectively, when active.

At an incoming change to this law the cross has \(Y\)-order at least \(k\) and \(X\)-order at least half the preceding degree. Two different axial factors would need more than its degree, since \(2k>d\). Hence (5) applies and \(k\le d-1\). This also eliminates degrees one and two for a zero-price run.

We give a stronger comparison valid for **every distinct critical neighbor** at the corresponding endpoint, including the actual neighbor across a gap. With \(A,R\) denoting such neighbors on the two sides, write \(e_-\) for the \(Y\)-order of \(C(A,P)\) and \(e_+\) for the \(X\)-order of \(C(P,R)\) in leading reduction. The orders need not yet refer to a common factor. Let \(c_-(t)\) be the forward content of the first cross after substitution \(Y\mapsto p^tY\), and \(c_+(s)\) the backward content of the second after \(X\mapsto p^sX\). As in Kink, with \(0\le x,y\le E\),
\[
    c_-(t)=e_-\min(t,x),\qquad c_+(s)=e_+\min(s,y).               \tag{6}
\]
For example the axial factor in \(Y\) has a simple zero there, so \(x\) is the valuation of its pure \(X\) coefficient capped at \(E\). The other factors have unit leading value there. We will also use
\[
                      e_-x\ge\lambda E,\qquad e_+y\ge L E         \tag{7}
\]
for runs of either price, by transporting the pairs in the two crosses as in Kink.

Take the first kink of the reversed residual order
\[
                    f^*(s)=ds+f(E-s)-f(E)=L s+\gamma(E-s).
\]
It occurs at some \(s_0\in(0,E)\), since \(\gamma\) vanishes at both ends and is positive inside. Its right slope is positive because \(d-k>0\). Write \(q_R^*(s)=v(\bar D_R(p^sX,Y))\). If \(z(E-s_0)>q_R^*(s_0)\), the term involving \(F_P\) strictly controls the cross locally, so \(c_+=f^*+q_R^*\) there. This is impossible. The sum is concave with a strict kink and positive right slope, whereas any kink in (6) has right slope zero. Thus
\[
 q_R^*(s_0)\ge z(E-s_0)\ge 2\beta s_0.
\]
In particular \(\bar D_R\) has \(X\)-order at least \(\lceil 2\beta\rceil\) in leading reduction and
\[
                         e_+\ge u+\lceil2\beta\rceil=3u-d+1.     \tag{8}
\]
In particular its order is strictly greater than \(d/2\).

For a facing run \(R\), degree one is now impossible by \(2e_+\le d+s-1\). In higher degree the \(Y\)-order is at least \(\lfloor s/2\rfloor\). Again two distinct axial factors cannot fit. Thus (5) gives \(e_+\le d\), whence \(u<d\). This proves the common-factor assertion for all changes in the string away from its ends, since at least one price is zero. The common factor has degree two or three. Indeed \(4e>d+s-1\) by the same order counts.

Now at the first forward kink \(t_0\) of \(f\), the right slope is positive by \(u<d\). If \(z(t_0)>t_0+q_A(t_0)\), where \(q_A(t)=v(\bar D_A(X,p^tY))\), the strict comparison gives \(c_-=f+q_A\) locally, again impossible. Thus \(q_A(t_0)\ge(2\alpha-1)t_0\). Using also the initial denominator order gives
\[
                       e_-\ge k+\lceil2\alpha-1\rceil=3k-d-1.   \tag{9}
\]
Both (8) and (9) apply even if the other law has no run of positive limiting length. The slope and integer comparisons have [finite Lean checks](Dec30IXSwitchKink.lean).

For degrees at most seven, every zero-price run now has degree six or seven. Indeed (8), (9) and (5) imply \(3u+1\le2d,\ 3k\le2d\), leaving degrees five, six and seven. In degree five \(u=3\) and the outgoing order is five. The terminal denominator is inactive because its \(X\)-order would be at least five. By (5) the terminal residual has both \(X^3Y^2\) and \(X^5\) active. The outgoing leading cross is this residual times the next denominator, hence has width at least two in \(X\)-indices. The width of a product is the sum of the widths. Yet it has \(X\)- and \(Y\)-orders five and total degree at most eleven, a contradiction.

In degrees six and seven, (8) and (9) are both at least four. If the common factor at a change were cubic, use the first or last actual change on the side of the zero-price law. At least four powers of the same factor occur by (8) or (9) and uniqueness at the relevant axis, contrary to (3). This proves that **all the changes are quadratic** in this degree range.


## Following a quadratic through several runs

The rest of the proof works for any fixed \(D_*\) in a string of quadratic changes. A quadratic at a change has leading reduction proportional to \(XY\). If transported forward by \(t\), it remains small after primitive normalization exactly as long as \(t\le x\) in (6). The basis change costs \(t\) in the height of the quadratic and the removed content is \(\min(t,x)\). Similarly in reverse. Over an interval with the same physical quadratic at both ends, the quadratic stays small with leading reduction proportional to \(XY\) throughout. These are the quadratic transport calculations in Axis.

A *switch* is a run where the incoming and outgoing quadratics differ physically. Then
\[
                              x+y\le E.                          \tag{10}
\]
Otherwise the two primitive quadratics would be small at a common interior frame and have a common leading zero there, impossible by the resultant. At the meeting point when \(x+y=E\) both are small, though one should no longer presume the same leading zeros.

We need a projection observation about a change \(P\to R\) with quadratic \(Q\). At an earlier frame reached while \(Q\) stays small with an \(X\)-factor in leading reduction, normalize both transported pairs \(\Phi\) by the minimum valuation of their components. If this frame is at or before the **start** of \(P\), the two leading projective directions coincide. Indeed if the determinant is nonzero in leading reduction, it is divisible by \(X^e\). The determinant before transport is, up to sign, \(Y C(P,R)\). Under substitution the factor \(Q^e\) persists, and taking contents and leading reductions is multiplicative. On the other hand the maximum \(X\)-index in the transported first pair is at most \(a-1\) by the initial support condition on \(P\). The second has maximum \(X\)-index at most \(j\) after moving strictly backwards from the change. A backward displacement favors smaller \(X\)-indices. Thus the determinant has \(X\)-degree less than \(e\), since \(e\ge a+j\).

There is a forward counterpart at or after the **end** of \(R\) while \(Q\) stays small with a \(Y\)-factor. The forced \(Y\)-power is now \(e+1\). The first pair has maximum \(Y\)-index at most \(h_0\), and the second has maximum strictly below the original minimum \(Y\)-index of \(\Phi_R\). Again the determinant vanishes in leading reduction. Here projective equality is over the field of rational functions in the coordinate ratio. [Lean checks the degree and constant-direction tests](Dec30IXSwitchProject.lean).

A consecutive block of changes with one physical \(Q\) has bounded length in terms of \(D_*\). At each change in this block the two different projective directions are those of the **first** law transported forward and the **last** law transported backward, by the observation just proved. Each of these outer laws has at most \(D_*\) points where the active index can change, since its content is the minimum of lines with slopes among \(0,\ldots,d\). Off those points its leading direction is constant on each interval and independent of the coordinate ratio. This follows also for the ratio of two entries at an active index, since the entries of \(\Phi\) undergo the same substitution and normalization.

Every interior run of price zero contains at least one of these exceptional points in its closure. Otherwise the last law's direction at its start and the first law's direction at its end would both have to be vertical, meaning that the first component vanishes. The two outer directions would then be identical at the adjacent changes, a contradiction. Each exceptional point is in the closure of at most two such runs. Since two positive-price runs cannot be consecutive, this bounds the block length. Hence arbitrarily long strings of quadratic changes would give arbitrarily long lists of successive switches.

## Two successive switches

At a switch \(P\) of degree \(d=m+1\) the incoming and outgoing orders satisfy
\[
                  e_-=m,\qquad e_+\in\{m,m+1\}.                 \tag{11}
\]
Indeed by (5) they are at most \(m,m+1\). If \(e_-\le m-1\), (7) and (10) would require
\[
                  \lambda/(m-1)+L/(m+1)\le1,
\]
which is false, with \(m=1\) already impossible under this order bound. Using \(e_-=m\) now gives the other assertion. If \(e_+=m\), necessarily
\[
                x=\lambda E/m,\qquad y=L E/m.                  \tag{12}
\]
[Lean verifies the coverage arithmetic](Dec30IXSwitchMeet.lean).

Whenever \(e_-x=\lambda E\), the terminal denominator of \(P\) is active and proportional to \(X^m\). Indeed \(x<E\), and after forward transport of the incoming cross through \(P\) the leading reduction after division by content is a pure power of \(X\) by (6). The term using the terminal residual of \(P\) has order at least \((\lambda+1)E\). The other term must give the entire leading reduction. This requires an active terminal denominator, multiplied by the pure \(X\) term of the preceding residual.

At **every** switch the terminal residual of \(P\) has active \(X^d\) term. In case \(e_+=m+1\) this follows from (5). In case \(e_+=m\), its terminal denominator has just been shown to be a pure \(X\)-power. Thus \(c=0\) on leaving the switch. The following run has degree at least two, hence \(g>0\), so the multiplicity in the first actual change is at least \(e_+\) by (4). Equation (2) forces \(h_0=0\) again.

Let \(P,S\) be successive switches with the common intervening quadratic \(Q\). We claim
\[
                  d_S\ge d_P,\qquad
     d_S=d_P\ \Longrightarrow\ \text{the switches are adjacent}. \tag{13}
\]
For adjacent runs the same order is at least \(m_P\) by (11) for \(P\), and equals \(m_S\) by (11) for \(S\). This proves the degree inequality there.

Suppose there is an intervening run and \(d_S\le d_P\). Let \(I\) be the first intervening run. The forward projection of \(P\) is vertical at every strictly later frame, by its terminal \(X^d\) term. By (11) and (5) the backward projection of \(S\) is constant at every strictly earlier frame, given by its active \(X\)-index zero. We show it is nonvertical.

* If there are at least two intervening runs, compare the distinct projected directions at a change strictly inside the intervening interval.
* If \(I\) is the only intervening run, then \(Q^{m_S}\) divides both \(C(P,I)\) and \(C(I,S)\) by (11) and \(d_S\le d_P\). It divides \(C(P,S)\) by the rational version of (4) and coprimality of the pair for \(I\). At the start of \(S\) the terminal pair of \(I\) projects to the vertical direction of \(P\), so the denominator of \(S\) has nonzero leading reduction. Transport \(P\) to this same frame. Its normalized \(\Phi\) has leading pair proportional to \((0,X^d)\). The cross of these normalized laws has nonzero leading reduction proportional to \(X^d\bar D_S\). This leading reduction is divisible by \(Y^{m_S}\) because \(Q\) still has leading reduction proportional to \(XY\). Thus the initial denominator of \(S\) is a pure \(Y\)-power in leading reduction.

In either case \(I\) at its start projects to the same constant nonvertical direction, so \(b_I>0\) and \(b_P=0\). Moreover the projection remains nonvertical for \(I\) on shifting back any distance \(0<s<y\) into \(P\). Indeed \(Q\) stays small with both leading zeros in that interval, and we apply the projection observation to each contact from \(I\) to \(S\). Put
\[
                    \psi(s)=v(\Phi_I(p^sX,Y))
\]
using the frame at the start of \(I\). For \(0<s<y\), the reversed pair of \(P\) is vertical in leading reduction since \(b_P=0\) and the scaled point is interior to \(P\). Thus the determinant after normalization has nonzero leading reduction, and
\[
                e_+s=L s+\gamma(E-s)+\psi(s).
\]
Both \(\gamma(E-s)\) and \(\psi(s)\) are concave. Their sum is affine here, so each is affine on \([0,y]\) by continuity. The first has initial slope \(u-L\), hence \(\psi(y)=(e_+-u)y\). On reversing by all of \(E\) the two transported pair contents give
\[
                   e_+ y\ge L E+\psi(E)\ge L E+(e_+-u)y
\]
since \(\psi\) is nondecreasing. The use of \(\Phi\) in this comparison adds a factor \(Y\) to the cross that is unchanged in reverse.

It follows that \(u y\ge L E\). But \(u\le m,\ x\ge\lambda E/m,\ y\le E-x\), forcing \(u=m,\ x=\lambda E/m\). As explained after (12), the terminal denominator of \(P\) is active. Its \(X\)-order must be at least \(u+1=m+1\) by the zero-price endpoint estimate. This contradiction proves (13).



## The last contradiction

By (13) and the fixed degree bound, an arbitrarily long list of switches would give arbitrarily long strings of **adjacent** switches of the same degree \(d\). Now both powers at each interior switch equal \(m=d-1\), and (12) holds. Both crosses there have the form \(Q^m J\) up to scalar, with \(J\) linear, since their degree is \(2m+1\).

First we show that the prices alternate. For a zero-price switch \(P\), reverse the outgoing cross through the whole run. Its content is \(L E\) by (12), and after removing this content its leading reduction is a pure \(Y\)-power, since \(y<E\). The next pair reversed by this distance retains only its \(X\)-index zero in leading reduction, which is active by (5). Thus for constants \(c_0,c_1\) the initial pair of \(P\) satisfies
\[
                  c_0 F_{\rm start}-c_1Y\bar D_{\rm start}
                                      \ \sim\ Y^d
                  \quad\text{in leading reduction}.             \tag{14}
\]
Here \(c_0\) is the next denominator's backward value. The residual has \(Y\)-order \(k<d\), and the other term has order at least \(k+1\). Therefore \(c_0=0\) and the initial denominator of \(P\) is a pure \(Y\)-power. Two zero-price switches cannot be consecutive, since applying this conclusion also to the next one would give \(c_0\ne0\). Two positive-price laws cannot be consecutive either.

Take a zero-price switch \(P\) with positive-price neighbors \(A,R\). The two quadratics \(Q_-,Q_+\) are physically distinct. Transport them to the meeting frame at distance \(x\) into \(P\), or \(y\) back from its end. Use balanced powers tending to this scale. After primitive normalization the two quadratics are small, as noted above. In particular their resultant is a nonzero integer of logarithmic size \(o(N)\).

Take archimedean leading reduction in this common frame. Precisely, use real sequences of absolute value at most \(p^{o(N)}\), modulo those of absolute value at most \(p^{-\Omega(N)}\), with limits along the same ultrafilter. This gives a field by inversion when the limiting logarithm divided by \(N\) is zero. Normalize each nonzero form by its coefficient maximum norm. Leading reductions of products are products up to nonzero scalar by the two-sided height bound for products. The two quadratic reductions are coprime since their normalized resultant is nonzero in this field. Moving a form between balanced frames preserves its normalized archimedean reduction up to an invertible linear substitution and nonzero scalar. Indeed the real frame changes are uniformly well conditioned on the logarithmic scale after dividing by the square root of the determinant ratio.

The incoming cross, in normalized archimedean reduction, is proportional to \(\bar A_A\bar D_P\) with each factor normalized. The other term is exponentially smaller since \(b_A>0,\ b_P=0\). The outgoing cross is likewise proportional to \(\bar A_R\bar D_P\). Thus the normalized reduction of the same physical denominator of \(P\) in the meeting frame divides both
\[
                             Q_-^m J_-,\qquad Q_+^m J_+ .
\]
Coprimality of the quadratics forces its degree to be at most two. For example, dehomogenize in a generic direction preserving degrees and use Bézout's identity for the two powers. [Lean checks this common-divisor bound](Dec30IXSwitchArch.lean). But \(m\ge4\) by the two kink inequalities and (5) for any zero-price run, even before imposing the degree-seven restriction. This contradiction proves the assertion for strings of quadratic changes, and completes the theorem.

## Verification scope

This is a paper proof. The six linked Switch modules check the finite order and height arithmetic, slope comparisons, polynomial tests, coverage arithmetic and common-divisor step. The compactness argument, transfer from the row to these hypotheses, the two-scale use of actual gaps, projection along a block and the passage to the archimedean field remain on paper. The result gives no numerical \(\epsilon\) and does not settle the three-cube conjecture.
