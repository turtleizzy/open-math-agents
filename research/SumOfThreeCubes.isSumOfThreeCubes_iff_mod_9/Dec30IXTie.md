# A necessary tie at the internal gap of a cubic change

**Paper theorem.** Use the [Switch](Dec30IXSwitch.md) limiting setup and the notation of [Block](Dec30IXBlock.md). Let the cross of two consecutive limiting laws \(P,R\) be a scalar times \(Q^e\), where \(Q\) is a primitive irreducible cubic with simple leading zeros at both axes. Assume
\[
               a=\deg P=e+l,\quad b=\deg R=e+m+1,\quad
               l+m=e,\qquad l,m\ge1 .
\]
Suppose there are exactly two intervening actual powers, carrying different laws \(S,T\), both different from the outer laws. Suppose all four crosses of the intervening laws with the outer laws inherit the full \(Q^e\). Consider the four exponents
\[
                  h,\quad h+2w,\quad h+2w+2D,\quad h+4w+2D
\]
with the two middle heights of \(Q\) both equal to \(w\), up to the bounded errors of Block. Here \(D>0\). Also assume \(V\) and \(U\), defined below at the first and second middle frames, both have **nonzero values at the rational direction shared across the internal gap**. The middle frames are called 1 and 2 in order.

At the internal midpoint there are three terms in the determinant identity (3) below. **For all sufficiently large \(e\), the two outside terms have equal order, strictly smaller than that of the middle term.** No bound on the intervening degrees beyond the fixed degree bound of Switch is used. Beyond the stated nonvanishing, no assumption is made on the prices or the relative sizes of \(l,m\). The result leaves open what happens when the two outside terms tie, including the possibility of leading cancellation.

## Midpoint orders

Use the unscaled logarithms and \(p\)-adic orders modulo bounded errors as in Block. For the finite comparisons through (5) take \(D\) as unit, writing \(W=w/D\) and writing the same letters for orders in these units. This is notation for comparisons after clearing \(D\). By (20) of Block the relative valuations of the two middle cubic coefficients at frames 1,2 are \(D,-D\), respectively. Evaluation at the adapted rational direction of the internal gap gives \(W\ge2\).

Use the pairs \(\Phi=(Y\bar D,F)\) and their outer transports \(\widehat\Phi\) in each frame, removing the contents. Write
\[
\begin{array}{ll}
 c=\phi(2w),& d=\psi(2w),\\
 \bar c=\phi(2w+2D)-c,&\bar d=\psi(2w+2D)-d,\\
 p_0=\phi(2w+D)-c,&q_0=\psi(2w+D)-d
\end{array}
\]
using the two functions of Block, with the orders expressed in units of \(D\). Take \(i,j\) to be the greatest active slopes at displacement \(2w\) in the two functions. Thus
\[
 0\le p_0\le i,\quad 0\le q_0\le j,\quad
 c\ge2i W,\quad d\ge2j W,\quad \bar c\ge p_0,\quad \bar d\ge q_0.
\]
At frame 1 use \(V=C(\widehat P,S)/Q_1^e\), and at frame 2 use \(U=C(T,\widehat R)/Q_2^e\). Here \(C\) is the cross of Switch. At frame \(j\) write \(\tau_j=C(\widehat P,\widehat R)/Q_j^e\) and \(M_j=\nu(\tau_j)\). These quotients are nonzero and integral, with \(\tau_j\) a scalar.

Make the substitutions \((X,p^D Y)\) on frame 1 forms and \((p^D X,Y)\) on frame 2 forms. Denote substituted forms by primes. Use frame 1 for \(P,S\), frame 2 for \(T,R\). The orders of the four substituted pairs are \(p_0,s,t,q_0\), respectively. Write \(u=\nu(U')\), \(v=\nu(V')\), and
\[
                            K=M_1-b+\bar d .
\]
Then
\[
\begin{array}{ll}
 0\le u<(m+1/2)W-d,&0\le v<(l+1/2)W-c,\\
 2lW-c-b+q_0\le K,&2mW-d-a-1+p_0\le K .
\end{array}                                                        \tag{1}
\]
For the first line, each weighted order is at most the order of the value on the corresponding adapted first vector at the internal gap. In each frame this integral value is nonzero by assumption, and its absolute value is bounded by the polynomial height up to bounded factors. Apply the height bounds in Block. In particular \(2i\le l,\ 2j\le m\) by integrality. For the second line use the extreme coefficients of the outer determinant as in Block. These give \(M_1\ge2lW-c,\ M_2\ge2mW-d\). Calculating the same determinant at the midpoint gives \(K=M_2-a-1+\bar c\), as checked below.

## Three products

Write \([P,R]\) for the determinant of the two substituted pairs, with the sign convention \([\Phi_P,\Phi_R]=F_P(Y\bar D_R)-(Y\bar D_P)F_R\). The notation in brackets always refers here to the midpoint. We have \(Q_1'=Q_2'\) up to units because both heights are equal. The factors in transporting the opposite outer laws to the midpoint are \(p^{bD-\bar d D}\) for the right law via frame 1 and \(p^{aD-\bar c D}\) for the left law via frame 2. Hence
\[
 [P,R]=p^{(1-b+\bar d)D}\tau_1 Y(Q_1')^e
       =p^{(-a+\bar c)D}\tau_2 Y(Q_2')^e ,
\]
up to units. This gives the formula for \(K\).

In frame 1 transport \(T\) back from frame 2, removing its content of order \(d_T^*\) in units of \(D\). Write \(d_T=\deg T\). The form \(J=C(S,\widehat T)/Q_1^e\) is integral and nonzero. Indeed the alternating four-column minor identity and the full inheritance in all four outside crosses give the divisibility, since \(C(\widehat P,\widehat R)=\tau_1 Q_1^e\). The same height calculation as at the last gap gives
\[
                      \log\|J\|/D<d_T-1/2-d_T^*-eW .              \tag{2}
\]
All statements about powers of \(p\) in the midpoint calculations are up to bounded order errors.

Take the same generic linear combination \(G\) of the two entries of each substituted pair, writing \(G_P,G_R,G_S,G_T\). We can choose constant integral coefficients so each polynomial retains the full leading order of its pair. Use
\[
 G_P G_R[S,T]=G_S G_T[P,R]-G_P G_S[T,R]-G_R G_T[P,S].
\]
After dividing by \(p^D Y(Q_1')^e\) this reads, up to scalar factors of order zero on the terms,
\[
 p^{(-d_T+d_T^*)D}J'G_P G_R =
       p^{KD}G_S G_T-p^{-D}G_P G_S U'-G_R G_T V'.                 \tag{3}
\]
Define the respective orders on the right, subtracting \(p_0+q_0\), by
\[
 Z=K+s+t-p_0-q_0,\qquad A=s+u-1-q_0,\qquad B=t+v-p_0 .
\]
The theorem states that \(A=B<Z\).

Let \(n\) be the multiplicity in \(J\) of the internal rational direction in frame 1, allowing zero. Its first nonzero coefficient in that adapted chart has order strictly less than the right side of (2). After weighting the chart at the midpoint the coefficient gains \(n\), so
\[
            n>eW+1/2+\min(A,B,Z).                               \tag{4}
\]
In fact \(\nu(J')\ge d_T-d_T^*+\min(A,B,Z)\) by (3). To see that the weighted chart works, complete the adapted first vector by a bounded integral vector with unit \(Y\)-coordinate. In the local coordinates after dividing \(Y\) by \(p^D\), the first vector has two nonzero leading coordinates and the weighted second vector has nonzero leading \(Y\)-coordinate and zero leading \(X\)-coordinate. This is an invertible change up to bounded errors. Consequently the leading reduction of \(J'\) has a nonzero finite root of order at least \(n\) in the chart \(Y=1\). One can also see this by factoring out the \(n\) rational linear factors before substitution.

In the leading reduction of the right side of (3), the products attaining the minimum order have possible \(X\)-indices as follows after subtracting \(\deg S\).
\[
\begin{array}{c|cc}
 &\text{left endpoint}&\text{right endpoint}\\ \hline
 A&a-p_0-s&a+u\\
 B&-b-v&-b+q_0+t\\
 Z&-s&t
\end{array}                                                       \tag{5}
\]
Indeed the first substitution penalizes the \(Y\)-index and the second the \(X\)-index. The polynomial \(V\) has degree \(\deg S-b\). When the sum of the minimal products does not cancel identically, that sum has a nonzero root of multiplicity at least \(n\) by (3). When all three products occur, the middle product divides the product of the other two in the Laurent ring, by their displayed factors.

## The finite comparisons

A single minimal term is impossible. Its support width in (5) bounds its multiplicity above, contradicting (4) and (1). If \(Z\le A,B\), then
\[
           s<b-(l-1/2)W,\qquad t<a-(m-1/2)W,\qquad s+t<e+3 .
\]
Thus for \(e\ge30\) we have \(W<4,\ p_0+s+t<a,\ q_0+s+t<b\). In particular all three intervals in (5) are disjoint. When just \(Z,A\) are minimal the combined width is at most \(a+s+u\), and for \(Z,B\) it is at most \(b+t+v\). Each contradicts (4). The [finite comparisons](Dec30IXTieCost.lean) check these estimates. It remains to rule out \(A=B=Z\) for sufficiently large \(e\).

## A sequence of triple ties

Suppose there are triple ties with unbounded \(e\). Take ordinary real limits after dividing the orders and degrees by \(e\) in (1), (4), (5), keeping \(W\) unchanged. More explicitly, for each \(e\) the finite comparisons in the ordered group can be realized in the reals by a perturbation preserving the relevant finite list of equalities, strict inequalities and non-strict inequalities, and then setting \(D=1\). This includes comparisons for all actual support indices and \(n\). To justify such a perturbation, take the rational span of the finitely many group elements and its rational coordinates. The strict positive differences generate a cone with no nontrivial nonnegative relation summing to zero, by the total order. A real nonnegative relation would give a rational one by solving the finite rational linear system on its positive support. Separating zero from the convex hull thus gives the required real functional. Include the signs of any non-strict differences that are nonzero.

All normalized quantities in (1), (4), (5) are bounded. This uses \(W<4\), the bounds for \(s,t\), and the equalities \(K=v+q_0-s=u+p_0-1-t\). The number of terms in (5) bounds \(n\) since the characteristic-zero leading polynomial is nonzero. Take a subsequence. In the rest of this note use \(a,b,l,m,p_0,q_0,c,d,u,v,s,t,K\) for their normalized limits, and \(W\) for the limit of \(W\). Put
\[
                       r=u+v+p_0+q_0-K .
\]
We have \(l+m=1,\ a=1+l,\ b=1+m\), and
\[
\begin{aligned}
 &W\ge2,\quad 2p_0\le l,\quad 2q_0\le m,\quad c\ge4p_0,\quad d\ge4q_0,\\
 &u\le mW-d,\qquad v\le lW-c,\\
 &K\ge2lW-c-b+q_0,\qquad K\ge2mW-d-a+p_0,\\
 &s=v+q_0-K,\qquad t=u+p_0-K .
\end{aligned}                                                       \tag{6}
\]
The outside intervals have normalized width \(r\), the middle one width \(r-K\). Therefore (4) and the [sparse bound](Dec30IXConeSparse.lean) give
\[
                     W+r-p_0-q_0\le\lim n/e\le 3r-K.              \tag{7}
\]
Some useful consequences of (6), (7) are
\[
 \begin{gathered}
 l,m\ge1/3,\quad r-K\le3-W,\quad
  3/4-(p_0+q_0)/4\le r\le3/2-3(p_0+q_0)/2,\\
                r+K-p_0-q_0\le W-4(p_0+q_0).
 \end{gathered}
\]
For example \(s\le b-lW,\ t\le a-mW\), proving the first three bounds on \(l,m,r-K\). The last bound follows by adding the bounds on \(u,v\).

### When there is room for a prime

We have
\[
                 2(3+r+K-p_0-q_0)\le 3(W+r-p_0-q_0).              \tag{8}
\]
Indeed \(r-2K\ge c+d-2(p_0+q_0)\) by combining (6) with (7), so the difference of right and left sides is at least \(3(W-2)+c+d-3(p_0+q_0)\).

If (8) is strict, take a positive real \(y\) satisfying
\[
\begin{aligned}
 \max\left(r,\ r-K,\ (a+r-p_0)/2,\ (b+r-q_0)/2,\
                     (3+r+K-p_0-q_0)/3\right)&< y,\\
 y&<\min\left((W+r-p_0-q_0)/2,\ 3-(r-K)-p_0-q_0\right).
\end{aligned}
\]
The strict interval follows from the preceding bounds by the [linear comparisons](Dec30IXTieScale.lean). Shift the first support in (5) to the left by \(y\) and the second to the right by \(y\), in normalized units. The full union now has width strictly less than \(y\). This follows by comparing the nine upper and lower endpoint differences, using also \(r-K<a-p_0,\ r-K<b-q_0\).

Take primes \(\ell\) with \(\ell/e\to y\) by the prime number theorem. Then for all sufficiently large members of the sequence the corresponding shifts by \(\ell\) give width at most \(\ell-2\), while \(2\ell\le n\). The [three-block theorem](Dec30IXResidue.md) contradicts (3)–(5).

### The boundary

If (8) is an equality, (6), (7) force
\[
  W=2,\quad p_0=q_0=c=d=0,\quad
  K=2/3,\quad r=4/3,\quad u=2m,\quad v=2l,\quad
                     7/15\le l\le8/15 .
\]
This follows first by vanishing of the lower bound for the difference in (8), then equality in the bounds for \(u+v\) and in (7). The two lower bounds on \(K\) give the last interval.

Translate the supports in (5) by \(l-1/2\) in normalized units, realized by an integer translation up to \(o(e)\) in the original polynomials. With \(m_*=e/6\) in the original units and \(h_*=3-6l\) the resulting supports have endpoints
\[
       [7m_*,15m_*],\qquad[-15m_*,-7m_*],\qquad
       [(-2+h_*)m_*,(2+h_*)m_*]
\]
up to \(o(e)\). Here \(|h_*|\le1/5\), and the required order is \(20m_*-o(e)\). This contradicts the [five-block theorem](Dec30IXFive.md). Hence triple ties cannot have unbounded \(e\), proving the paper theorem.

## Verification scope

The [determinant and support checks](Dec30IXTieSupport.lean) include the arbitrary linear combination, the strict shifted width and the translation at equality. The linked modules above cover the finite arithmetic and the three-block theorem. The scale passage, derivation of inputs, five-block argument and assembly are on paper. In particular the two nonvanishing assumptions at the internal rational direction are used for (1). When either value vanishes, its weighted order can exceed its logarithmic norm and the height upper bound needs separate justification. No conclusion here excludes the remaining two-term tie or proves a three-cube representation.
