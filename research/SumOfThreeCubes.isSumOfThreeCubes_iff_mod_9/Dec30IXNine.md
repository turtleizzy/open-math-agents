# Cubic factors through degree nine

**Paper theorem.** In the [single-prime setup](Dec30IXBridge.md), with \(E\) supported on the denominator prime \(p\) and \(\eta_0<2/5\), suppose the reduced interpolation laws at all sufficiently large balanced powers have degree at most nine. Then for an absolute \(\epsilon>0\) there are infinitely many consecutive balanced exponents \(h<h'\) with \(h'>(1+\epsilon)h\).

This extends [Switch](Dec30IXSwitch.md). The proof uses a comparison at the last actual change inside a limiting change. For instance, an intervening law between degrees six and seven at a cubic contact of order four would have to have degree at least eleven. The degree restriction and the need to handle large gaps remain.

## Notation and order bounds

Use the limiting setup and notation of Switch with \(D_*=9\). All references to numbered formulas below are to that note unless explicitly specified. Suppose the conclusion fails, and work in arbitrarily long finite strings of runs joined by isolated changes. Only boundedly many end runs need to be discarded when neighbors or a whole block of quadratic contacts are required, by the uniform block length bound there.

A change of degree \(d\) to degree \(s\) has cross \(C\) of degree \(d+s-1\), and a single axial factor vanishing at both axes with multiplicity \(e\). Its degree is two or three. In either case \(e\le\min(d,s-1)\) by (5). Orders in \(X\) or \(Y\) without further qualification are those of the leading reduction. A zero component has infinite order. For a law of degree \(d\), put
\[
                 m=d-1,\qquad \lambda=m/2-1/4,\qquad L=m/2+1/4 .
\]
We will refer to the active \(X^d\) term of the terminal residual as the **top term** and to the presence of \(X\)-index zero in the initial pair as the **index zero condition**. We distinguish the initial and terminal denominators, meaning their leading reductions in the respective frames.

Every zero-price run has degree at least five by (8), (9), (5) and the strict slope bounds there. For such a run write \(k\) for the initial \(Y\)-order of its residual and \(u\) for the terminal \(X\)-order. Then \(2k>d,\ 2u\ge d\), and the incoming and outgoing orders against **any** distinct critical neighbors satisfy
\[
                         e_-\ge 3k-d-1,\qquad e_+\ge3u-d+1 .
\]
In particular the outgoing order is at least four, and the following initial denominator has \(X\)-order at least \(2u-d+1\) by the proof of (8).

At an actual change the cubic multiplicity is at most four, since one of the two height costs doubles as in (3) and the actual degrees are at most nine. The preceding order bounds therefore give the following alternatives at a limiting cubic change.

* A zero-price law on the left has \(d=6,\ u=3\).
* A zero-price law on the right has \(s=5,\ k=3\) or \(s=7,\ k=4\).

Indeed one uses the actual gap immediately leaving or entering the zero-price run. The same cubic occurs there by uniqueness of the small irreducible at the relevant axis. At least one of the alternatives holds. Moreover the limiting order is at most four. Otherwise \(3e\le d+s-1\) leaves only \(d=9,\ s=7,\ e=5\). Then the left \(X\)-order is at least five so the right \(X\)-order is zero. Comparison (4) transfers all five powers to the actual change before the right law, impossible. In particular a cubic change can start only at degree at most eight.

## Mixed changes and projections

At a run with incoming and outgoing axial factors of degrees \(a,b\) write \(x,y\le E\) for their forward and backward durations in (6), where \(E\) is the scaled length of this run. If either factor is cubic, the two factors are physically different. Indeed a cubic transported a distance \(E\) has logarithmic height at least \(E/2\) after primitive normalization, since the archimedean cost is \(3E/2\) and the removed content is at most \(E\).

For different factors we have
\[
                  (b-1)x+(a-1)y+\min(E,x+y)\le ab E/2 .
\]
To see this take the resultant in the initial frame of the incoming factor and the outgoing factor transported back without removing content. The right side bounds its logarithmic absolute value. For the lower bound on the valuation work in the local \(X,Y\) coordinates. The incoming polynomial has a simple leading zero at \(Y=0\). In the actual \(p\)-adic fields Hensel lifting gives a root \(Y_0\) at \(X=1\) of scaled order at least \(x\). Indeed the derivative at zero has order \(o(N)\) before scaling and the constant term has order \(\gg N\). Divide by \(Y-Y_0 X\) over the \(p\)-adic integers. The degree \(a-1\) quotient contributes at least \((a-1)y\) to the resultant order by content. In evaluating the other factor at the root, the pure \(Y^b\) term has order at least \(y+b x\), and a term of positive \(X\)-index \(i\) has order at least \(i E+(b-i)x\). This proves the inequality.

In particular for degrees two then three, \(2x+y\le2E\), and for three then two, \(x+2y\le2E\). This includes the simpler case \(x+y\le E\). Use (7), namely \(e_-x\ge\lambda E,\ e_+y\ge LE\).

Consider a maximal block of changes with a fixed physical quadratic. Call its final run \(T\), with degree \(t\), and let \(j\) be the minimum active \(X\)-index in its initial \(\Phi\). Then
\[
   j\le1,\qquad b_T=0\Rightarrow j=0,\qquad
   t\ge8\Rightarrow e_-=t-1 .
\]
Here and below the final run has a following change.

Indeed if the next change is quadratic, \(T\) is a switch in the sense of (11), so \(e_-=t-1,\ j=0\). If it is cubic and \(b_T=0\), then \(t=6\) and \(e_-\ge5\) by the kink bound, with the same conclusion. Otherwise the preceding run has zero price, \(e_-\ge4\), and \(5\le t\le8\). For \(t=7,8\) the mixed bound
\[
                2\lambda/e_- + L/4\le2
\]
forces \(e_-\ge5,7\), respectively. The preceding terminal \(X\)-order \(a_0\) is at least three. We have \(a_0+j\le e_-\), and \(a_0>j\) gives \(e_-+j\le t-1\) by the proof of (5). These inequalities, \(2j<t\) and the implication \(e_-=t-1\Rightarrow j=0\) give the assertions. [Lean checks the mixed inequalities](Dec30IXNineGate.lean) and [the order alternatives](Dec30IXNineOrders.lean).

Thus an intervening run in the block has initial direction given by projecting \(T\) backwards with \(X\)-degree at most one, by the projection observation in Switch. If this intervening run has zero price and active initial denominator, the projected first component must be a nonzero constant in the chart \(Y=1\), while the second has degree one. Indeed the maximum \(X\)-index of the residual is strictly larger than that of the denominator, by the zero-price initial slope bound. The difference of the two degrees is unchanged by projective equality. At every strictly earlier frame the projection of \(T\) is then constant and nonvertical, since the active first component has index zero. [Lean checks the polynomial tests for these comparisons](Dec30IXNineProject.lean).


## A vertical direction and increasing degree

In this section let \(P\to R\) be a quadratic change with the top term active in \(P\). Say the initial pair of \(R\) has a **vertical value** if the minimum \(X\)-index is attained by its residual alone. This definition allows the minimum to exceed zero. In the chart \(Y=1\), after removing a common \(X\)-power, the first component vanishes at zero and the second does not.

**Active denominator.** If \(R\) has a vertical value and its initial denominator is active, \(R\) must be the final run of this quadratic block. Indeed suppose \(R\) is intervening. It cannot have zero price by the preceding projection test, which would give it a nonvertical value. Its successor \(I\) therefore has zero price. The terminal denominator of \(R\) is inactive, since it projects to \(P\) transported forward, which is vertical by the top term. Thus \(I\) has active initial denominator. If \(I\) is intervening, the projection test gives a constant nonvertical direction at the start of \(R\), impossible. If \(I=T\), the initial minimum index of \(I\) is zero, so its backward projection is constant. But the initial direction of \(R\) is nonconstant, since its first component is active and it has a vertical value.

**A final run of degree at least seven.** Suppose \(R=T\) has degree \(s\ge7\), incoming order \(m=s-1\), and a vertical value. Then the minimum initial \(X\)-index is zero by (5). We show this case is impossible.

First, its terminal denominator is either inactive or a pure \(X^m\) in leading reduction. If active, the term from the top residual of \(P\) times this denominator gives the entire leading reduction after transporting the incoming cross through \(R\). The content is then \(\lambda E\) and the leading cross a pure \(X\)-power, as explained after (12).

Write \(S\) for the next run. Its denominator cannot have a nonzero backward value \(\bar D_S(0,1)\) in leading reduction. Otherwise the reversed outgoing cross through \(R\) has content \(L E\), because the initial residual of \(R\) has a nonzero backward value and its denominator does not. The duration \(y=LE/e_+\) is strictly below \(E\), since \(e_+\) is integral and \(L\) is not. Hence as in (14) the initial pair of \(R\) would satisfy
\[
                         F_R-cY\bar D_R\sim Y^s
\]
for some constant \(c\). This contradicts the incoming \(Y\)-order \(m\). Indeed if \(\bar D_R\) is active at the start, its \(Y\)-order is at most \(m-1\), since it misses \(X\)-index zero. The term \(F_P\bar D_R\) controls this order in the incoming cross, as the top term of \(P\) is active. If \(\bar D_R\) is inactive the order is at least \(s\). [Lean verifies this monomial incompatibility](Dec30IXNineReverse.lean).

The change to \(S\) cannot be cubic. Its order would be at most four, while the terminal denominator of \(R\) has \(X\)-order at least \(m\) and the terminal residual order at least four. An order at most four would require precisely the nonzero backward value just excluded. Thus this change is quadratic, and \(R\) is a switch. The alternative \(e_+=m\) in (11) gives (12), hence content \(L E\) and a nonzero reversed cross in the initial frame after dividing by that order. This too requires a nonzero backward value of the next denominator, since the initial denominator of \(R\) vanishes at the backward direction.

We must therefore have \(e_+=s\). By (5) the top term of \(R\) is active. Comparing at \(Y=0\) in (4) transfers this full order to the last actual gap into \(S\), so by (2) the minimum initial \(X\)-index \(j_S\) satisfies
\[
                         s+2j_S\le d_S-1\le8 .
\]
Thus \(d_S>s,\ j_S=0\). The initial residual of \(S\) has nonzero backward value. Its denominator is active, since otherwise the outgoing cross has \(X\)-order \(m\) or vanishes, and its backward value is zero by the exclusion above. By the active denominator argument \(S\) is the final run of its new quadratic block. Since \(d_S\ge8\), its incoming order is \(d_S-1\). We have reproduced the same case at strictly larger degree. This is impossible under the degree bound.

The argument also excludes a final run of degree \(s\ge7\) **of zero price** with a vertical value, even if its predecessor has no active top term. Its next change is quadratic by the cubic alternatives, so the run is a switch and the incoming order is \(m\). If \(e_+=m\), (14) forces its own initial denominator to be a pure \(Y^m\), impossible. If \(e_+=s\), (8) excludes a nonzero backward value of the next denominator. The increasing-degree step just proved applies again. In checking activity of the next denominator in this case, an inactive one would require a terminal denominator of degree \(s-1\) to have \(X\)-order \(s\).

## Eliminating zero-price degrees five and seven

Let \(P\) have zero price and degree \(d=5\) or \(7\). The outgoing change \(P\to R\) is quadratic. The order across the first actual gap is at least five or six, respectively, by the kink bound. Thus the top term of \(P\) is active by (2). In the actual gap immediately before \(R\) the same lower bound applies to the multiplicity of this factor, by (4) when the order of \(P\) in \(Y\) is zero. As \(d_R\le9\), (2) gives initial minimum \(X\)-index at most one for \(R\). Its denominator has \(X\)-order at least two, since \(u=3\) or \(4\) and (8) applies. So \(R\) has a vertical value.

In degree five the terminal denominator of \(P\) is inactive, and the width argument in Switch implies \(d_R\ge8\), since the cross has width at least two and order five at both axes. Its initial denominator must be active, so \(R\) is the final run of this block. But its incoming order would have to be \(d_R-1\ge7\).

In degree seven the terminal denominator of \(P\) is either inactive or a pure \(X^6\), by the terminal order bound. Here \(d_R\ge7\), and if \(R\) is the final run its incoming order must be \(d_R-1\). Indeed it is at least six, and the stronger bound holds in degree at least eight. This contradicts the increasing-degree argument.

It remains to check the case of an intervening \(R\) with inactive initial denominator. The cross then has leading reduction proportional to \(X^6 F_R\), where \(F_R\) is the initial residual. Thus its \(Y\)-order \(k_R\) is at least six. Zero price for \(R\) would give \(k_R\ge3k_R-d_R-1\), impossible for \(d_R\le9\). Its successor \(I\) has zero price and active initial denominator by the forward projection of \(P\). If \(I\) is intervening the projection test again gives a nonvertical value for \(R\). Thus \(I\) is the final run. Its minimum initial index is zero, and its value must be vertical by projecting back to \(R\). Degree at least seven has just been excluded for a final zero-price run of this kind. In degree at most six, the incoming order \(m_I=d_I-1\) is smaller than the order at \(P\to R\). Hence the shared quadratic to power \(m_I\) divides \(C(P,I)\) by (4). At the start of \(I\), transport \(P\) forward. Its leading direction comes from the pure \(X^7\) term and the denominator of \(I\) is active. As in the single intervening run argument in Switch, divisibility by \(Y^{m_I}\) forces the initial denominator of \(I\) to be a pure \(Y\)-power. This contradicts the vertical value.


## The price of an intervening law at a cubic change

Here is a general estimate, valid before imposing nine as the degree bound. Consider a limiting cubic change \(P\to R\) of degrees \(a,b\) with axial factor \(Q\) to power \(e\), and put
\[
                    j=a+b-1-3e .
\]
Suppose \(1\le k\le e\) powers of \(Q\) occur at both the first actual change leaving \(P\) and the last entering \(R\). Assume
\[
                    2k>b-1,\qquad 2k>a+j .
\]
There must be at least one intervening actual law, since otherwise the doubled cubic height cost at the one actual gap is impossible at both ends. For the actual law \(T\) immediately before \(R\), we claim
\[
 d_T\ \ge\
           3k+1-\left\lfloor\frac{a-k}2\right\rfloor
               -\left\lfloor\frac{b-1-k}2\right\rfloor .           \tag{15}
\]

The following argument uses **unscaled** \(p\)-adic valuations and heights. We review precisely how reductions are taken, since a coefficient of order \(o(N)\) need not be a unit for these comparisons.

1. Across the first actual gap of length \(2w_1\), transport \(P\) forward without removing content as in Switch. If its transported \(\Phi\) has content \(p^{c_P}\), the height upper bound on the raw cross is \((a+1/2)w_1+o(w_1)\). Removing content from the pair and using the \(k\) powers of \(Q\) of height at least \(w_1-O(1)\) gives \(c_P\le (a+1/2-k)w_1+o(w_1)\). Here and below a height of a factor is logarithmic. The transported \(\Phi\) has every term of \(Y\)-index \(i\) divisible by \(p^{2w_1 i}\). Hence after dividing by content and reducing modulo \(p\), its minimum \(X\)-index is at least \(a-\lfloor(a-k)/2\rfloor\). This lower bound persists on transporting further forward, since the substitution favors larger \(X\)-indices.
2. Work now in the left frame of the last actual gap, of length \(2w\). Let \(\widehat\Phi_P\) be this transported normalized pair, and let \(\Phi_R^\#\) be the reverse transport from the right without removing any content. The same calculation in reverse gives maximum \(X\)-index at most \(\lfloor(b-1-k)/2\rfloor\) for \(\Phi_R^\#\) after dividing by content and reducing modulo \(p\). The height bound in reverse uses \(b-1/2\) in place of \(a+1/2\).
3. Write \(H\) for the logarithmic height of the primitive \(Q\) here and \(t\) for the valuation of its \(X^2Y\) coefficient. In the adapted gap bases let \(u,v\) be the two exponents in Switch, both \(w+O(1)\). We must have \(t<u\). Otherwise \(H\ge2u\) by evaluation on the first basis vector. This contradicts the reverse upper bound \((b-1/2)w+o(w)\) since \(2k>b-1\). The same evaluation gives \(H\ge u+t\). Under forward substitution the content order of \(Q\) is at most \(2w+t\).

For two pairs in this frame, write their cross as their determinant up to sign divided by \(Y\), so that it is \(C\) of Switch. Let \(M\) be the content order of \(C(\widehat P,R^\#)\), and \(N_0\) that of \(C(T,R^\#)\). Here \(\widehat P,R^\#\) refer to the pairs in step 2. The latter cross satisfies
\[
               N_0+kH\ \le\ (b-1/2)w+o(w)
\]
by its height, since removing \(p\)-content leaves an integer polynomial in the short-basis variables still divisible by the indicated power of the primitive \(Q\). On composing the first cross forward again, the raw reversed pair from \(R\) contributes \(2bw\) by homogeneity. Removing the \(Y\) factor costs \(2w\). On the other hand this cross is \(Q^e\) times a form of degree \(j\). A form of degree \(j\) gains at most \(2jw\) orders on substitution. Thus
\[
                M+e(2w+t)+2jw\ \ge\ 2(b-1)w .
\]
These two inequalities imply **\(M>N_0\)**. Indeed \(M-N_0\) is bounded below by
\[
     (b-3/2-2e-2j+k)w-(e-k)t-o(w)
        \ \ge\ (2k-a-j-1/2)w-o(w) .
\]
[Lean checks this comparison and the integer arithmetic in (15)](Dec30IXNineMicro.lean).

Finally \(Q^k\) divides all three crosses among \(\widehat P,T,R^\#\), by (4) and coprimality in physical variables. The normalization scalars do not affect this polynomial divisibility. Divide the alternating identity by \(Q^k\). Since \(Q\) is primitive this does not change any content order in this frame. The term multiplying \(\Phi_T\) has order \(M>N_0\). The term multiplying \(\widehat\Phi_P\) has order \(N_0\), so the remaining term has the same order. Divide by \(p^{N_0}\) and reduce modulo \(p\). We obtain a nonzero pair of polynomials in the form
\[
              \widehat\Phi_P\, V
                       = \widehat\Phi_R\, U ,
\]
with both pairs on this line reduced after removing their respective contents, and \(U\) of degree \(a+d_T-1-3k\). By steps 1 and 2 its \(X\)-indices must start at least at \(a-\lfloor(a-k)/2\rfloor\) on the left and cannot exceed \(\lfloor(b-1-k)/2\rfloor+a+d_T-1-3k\) on the right. This proves (15). The [polynomial degree comparison](Dec30IXNineProject.lean) works over an arbitrary field. No small-factor uniqueness is being claimed for the ordinary reductions modulo \(p\) used here.

## Completion through degree nine

Every remaining cubic change would have degree six on the left, with zero price, and multiplicity four. Its right degree \(b\) is at least seven by the total degree. The bound \(e_+\ge4\) for the left law against **every** distinct critical neighbor forces four powers of \(Q\) at the first actual gap. It forces four at the last as well, by (4) using the left law and the actual neighbor before the right one. For \(b=7,8\) we can use (15) with \(a=6,\ e=k=4,\ j=b-7\). It gives \(d_T\ge11\).

The only possibility left is a change into a degree-nine run \(R\) of positive price. Its next change must be quadratic. Here \(\lambda=15/4,\ L=17/4\). The mixed inequality and the coverage bounds on \(R\) give
\[
                   x+2y\le2E,\quad
                   x\ge15E/16,\quad y\ge17E/32 .
\]
Thus equality holds throughout, the outgoing order is eight and the next degree is nine. The terminal denominator of \(R\) is a pure \(X^8\), by equality \(e_-x=\lambda E\) as in Switch. The top term of \(R\) is active by (2) and (4), since its terminal denominator has \(Y\)-order zero and the outgoing multiplicity is eight.

The next law \(S\) has zero price and its minimum initial \(X\)-index is zero. If \(S\) ends this quadratic block, it is a switch with both orders eight. Its initial denominator is a pure \(Y^8\) by (14). But this makes the \(Y\)-order of the cross entering \(S\) equal to the initial residual order \(k_S\le6\), using the pure \(X^8\) denominator of \(R\) and \(3k_S\le2d_S\).

If \(S\) is intervening, its initial denominator is again active. Indeed otherwise the same \(Y\)-order contradiction applies. So its initial direction is nonconstant by zero price. Yet every possible final run of this block has minimum initial \(X\)-index zero. This follows from (11) for a switch with two quadratic changes, and from the degree-six zero-price calculation for the only surviving kind of cubic change. Its projection back to the start of \(S\) is constant, also impossible.

There are therefore no cubic changes away from bounded end portions of the strings. This contradicts the impossibility of arbitrarily long strings of quadratic changes proved in Switch.

## Verification scope

This is a paper proof. The five linked Nine modules verify the indicated finite order, projection, polynomial, degree and height comparisons. The limiting and valuation arguments, derivation of the hypotheses for these comparisons and assembly of the global theorem have not been verified in Lean. No conclusion for unrestricted degree, for all gap sizes, or for the existence of a centered row is claimed.
