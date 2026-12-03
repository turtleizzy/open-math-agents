# An integer coordinate and two rational cubes at almost every admissible level

There is an absolute \(c>0\) such that, for all but \(o(X)\) admissible integers \(0<|n|\le X\), at least
\[
 cX^{1/3} \prod_{p^2\mid n}(1-1/p)
\]
distinct integers \(z\), with \(2X^{1/3}<|z|\le3X^{1/3}\), have the following properties. The integer \(|n-z^3|\) is squarefree. The curve \(x^3+y^3=n-z^3\) has algebraic rank exactly one and has an integral point over every \(\mathbb Z_p\). In particular there exist rational \(x,y\) at this exact level \(n\). The count is \(\gg X^{1/3}\) with an absolute implied constant on squarefree \(n\). For arbitrary levels the product is bounded away from zero outside a set of arbitrarily small upper density. The argument uses the published cubic-twist Selmer averages and their good-reduction-at-two converse, together with Weyl's inequality. These analytic steps are outside Lean. A density-zero exceptional set may contain all integers in an individual cube class.

The [finite Lean certificate](CubeShiftRankTransfer.lean) proves the finite cyclic Fourier transfer for bounded indicators and the pointwise inequality for the two Selmer sizes. A clean audit compiled its five research modules and checked 71 declarations. The Weyl estimate, asymptotic orbit counts, and rank converse enter through the classical argument below.

## Rational points in every fixed compatible progression

Use the positive integers \(D\) satisfying
\[
 D\text{ squarefree and odd},\quad D\equiv7,8\bmod9,\quad
 D\equiv1,2,5,6\bmod7.
\]
The Fermat cubic \(x^3+y^3=D\) is the elliptic curve \(E_D:Y^2=X^3-432D^2\). For these \(D\) it has good supersingular reduction at 2 and root number \(-1\). At primes \(p\ge5\) dividing \(D\), multiply \((-3/p)\) to get \((D/3)\). At three all units of either indicated residue class differ by a local cube, and the two local signs are \(+1,-1\), respectively. These follow, for example, by using the two reference parameters \(7,17\) and the local root-number formulas. The real sign is \(-1\). The condition modulo seven supplies a smooth affine point there. At three a unit congruent to \(\pm1\bmod9\) is a cube in \(\mathbb Z_3\): use \(D+1\) for class 7 with first coordinate \(-1\), and use \(D\) for class 8 with first coordinate 0. At two and five all classes are soluble. At \(p\ge11\) the Hasse bound leaves an affine smooth point if \(D\ne0\bmod p\), and \((1,-1)\) is a smooth residue point otherwise. [Fixed-coordinate local argument](fixed_coordinate_rank.md) · [Lean local statements](FixedCoordinateLocal.lean) · [Alpöge–Bhargava–Shnidman, Proposition 6.1 and Section 7](https://arxiv.org/pdf/2210.10730#page=38)

Fix \(Q\) divisible by \(2,9,7\) and divisible by \(p^2\) for every \(p\mid Q\). Call a class \(a\bmod Q\) compatible if it satisfies the three finite residue requirements and \(p^2\nmid a\) for each \(p\mid Q\). For fixed \(0<b<B\), the number \(N_a(X)\) of squarefree positive \(D\in[bX,BX]\) in this class is
\[
 (B-b)\frac{X}{Q}\prod_{p\nmid Q}(1-p^{-2})+o_Q(X).
\]
This follows by Möbius inversion. On this class at least \((1/3-o(1))N_a(X)\) have algebraic rank one.

Here are the details of the last assertion, including the Archimedean restriction. The parameters in a fixed compatible class with the squarefree conditions are an acceptable congruence family in Definition 5.2 of Alpöge–Bhargava–Shnidman. Their Theorems 5.3 and 5.4 give average sizes 3 and 2 for the full 2-Selmer group and the kernel of localization at 2. The local quotient \(E_D(\mathbb Q_2)/2E_D(\mathbb Q_2)\) has order two. One can keep only positive parameters in these averages. In the proof of the orbit count in Section 4.1.2, the height-one part of \(A_1=0\) has two disjoint real orbits represented by \(v_+\) and \(v_-\), distinguished by the sign of \(A_3\). Keep the bump \(\beta\) on the desired branch and set it zero on the other. The averaging identity (4.4) then counts just the selected sign, since the normalization \(1/2\) is the stabilizer factor on each branch. The smooth weight has the same derivative and support bounds. The cusp and large-square-divisor upper bounds continue to hold by domination by the original nonnegative count. The factor at infinity in (5.1) and the real parameter volume in the denominator at the end of the proof of Theorem 5.3 both shrink by one half, as is also seen by integrating the Jacobian change of variables in the invariant over just that half-interval. This proves the one-sided versions with the original averages. The restriction to \([bX,BX]\) follows by subtracting the two one-sided asymptotics. [ABS, real orbit averaging](https://arxiv.org/pdf/2210.10730#page=20) · [Selmer and localization averages](https://arxiv.org/pdf/2210.10730#page=36)

The authors also use their averages after decomposing the root-number conditions on positive parameters in Corollary 6.2 and the proof of Theorem 7.1. The 2-Selmer dimension \(r\) is odd by the proven 2-parity theorem. Rational 2-torsion is absent at these odd squarefree levels. The average \(2^r=3+o(1)\) bounds the fraction with \(r\ge3\) by \(1/6+o(1)\). If \(s\) is the strict kernel size, then \(2s-2^r\) equals \(2^r\) when the whole Selmer group is locally trivial and equals zero otherwise. Its average is \(1+o(1)\). In particular at most \(1/2+o(1)\) have \(r=1\) and trivial localization. This leaves at least \(1/3-o(1)\) with a one-dimensional group and nonzero localization. The good supersingular two-converse gives algebraic rank one on each such curve. This last localization condition is essential to this application of the cited result. [ABS, proof of Theorem 7.5 and Corollary A.2](https://arxiv.org/pdf/2210.10730#page=43)

## Approximating the distribution of cubic shifts

Put \(Y=X^{1/3}\). Give the atom \(t=v^3\), \(2Y<v\le3Y\) integral, mass \(3v^2/X\), and call the resulting measure \(\nu_X\) on the integers. Given \(K\ge7\) set \(Q=(K!)^2\) and define
\[
 L_Q(t)=\#\{r\bmod Q:r^3\equiv t\bmod Q\},\qquad
 \nu_{X,Q}(t)=X^{-1}L_Q(t)\mathbf1_{8X<t\le27X}.
\]
In the Fourier convention \(e(t)=\exp(2\pi i t)\), \(\widehat\nu(\alpha)=\sum_t\nu(t)e(\alpha t)\), these satisfy
\[
 \limsup_{X\to\infty}\sup_{\alpha\in\mathbb R/\mathbb Z}
 |\widehat\nu_X(\alpha)-\widehat\nu_{X,Q}(\alpha)|\ll K^{-1/5}.
 \tag{1}
\]
The order of limits is important: \(Q\) is fixed as \(X\) increases.

For the proof choose a reduced Dirichlet approximant \(\alpha=a/q+\theta\) with \(q\le Y^{5/2}\) and \(|\theta|\ll 1/(qY^{5/2})\). If \(q\ge Y^{1/4}\), classical Weyl differencing and partial summation give
\[
 |\widehat\nu_X(\alpha)|\ll_\epsilon Y^\epsilon
       (q^{-1}+Y^{-1}+qY^{-3})^{1/4}=o(1)
\]
for \(\epsilon<1/16\). Integer parts in the Dirichlet bound can be used so that \(|\theta|\le q^{-2}\). If \(q<Y^{1/4}\), sum in individual residue classes by Riemann integration to get
\[
 \widehat\nu_X(\alpha)=S_q(a)J(X\theta)
       +O\big(q(1+X|\theta|)/Y\big),\quad
 S_q(a)=q^{-1}\sum_{r\bmod q} e(ar^3/q),\quad
 J(s)=\int_8^{27}e(st)\,dt .
\]
The error is \(O(Y^{-1/2})\). The same Weyl inequality at length \(q\) gives \(S_q(a)\ll q^{-1/5}\) for \(q>1\), and \(J(s)\ll\min(1,|s|^{-1})\). Thus except within \(K/X\) of a rational of reduced denominator at most \(K\), the cubic transform is \(O(K^{-1/5})+o(1)\). On each of these finitely many arcs the Riemann-sum formula with that fixed denominator applies directly. [Vaughan, The Hardy–Littlewood Method, Chapter 2](https://doi.org/10.1017/CBO9780511470929)

The transform of \(\nu_{X,Q}\) is the finite Fourier expansion of \(L_Q\) against the interval sum \(X^{-1}\sum_{8X<t\le27X}e(\gamma t)\). Near a point \(a/q\) of the grid of denominator \(Q\), in lowest terms, its coefficient is \(S_q(a)\). Uniformly in \(\alpha\), all terms other than a nearest grid point contribute \(O_Q(X^{-1})\) by the geometric-sum bound. The nearest term is \(O(K^{-1/5})\) if its reduced denominator exceeds \(K\), and \(O(K^{-1})\) if its distance exceeds \(K/X\). On the remaining arcs the interval sum is \(J(X\theta)+o_K(1)\). Every \(q\le K\) divides \(Q\), proving (1).

## The local product and the exceptional set

Let \(f(D)\) be the indicator of the specified good squarefree, rank-one parameters in \(1\le D\le30X\). Write \(R_X(m)=\sum_t\nu_X(t)f(m+t)\) and \(P_{X,Q}(m)=\sum_t\nu_{X,Q}(t)f(m+t)\). Parseval on \(\mathbb Z\) and (1) give
\[
 \limsup_{X\to\infty}X^{-1}\sum_m |R_X(m)-P_{X,Q}(m)|^2\ll K^{-2/5}.
 \tag{2}
\]
Take \(m=\pm n\) with \(m\bmod9\in\{0,6,7,8\}\). For \(|m|\le X\), the interval \([10X,24X]\) lies within \(m+(8X,27X]\). Since \(L_Q\) is nonnegative, the progression result on this common interval gives
\[
 P_{X,Q}(m)\ge c_1 Q^{-1}
 \#\{r\bmod Q:\ m+r^3\text{ is in a compatible class}\}+o_Q(1)
\]
with absolute \(c_1>0\), uniformly in \(m\). Here \(\prod_{p\nmid Q}(1-p^{-2})\ge 1/\zeta(2)\), and for each fixed \(Q\) there are only finitely many classes.

At 2 the required odd value occurs on half the residues. At 3 one of the three classes of \(r\bmod3\) gives \(m+r^3\equiv7,8\bmod9\). At 7 one of the seven classes puts the value in \(\{1,2,5,6\}\). For each other prime \(p\mid Q\), if \(p\nmid m\) at most three classes modulo \(p^2\) give \(p^2\mid m+r^3\), by simple lifting. If \(p\mid m,\ p^2\nmid m\), none do. If \(p^2\mid m\), precisely the multiples of \(p\) do. The Chinese remainder theorem and the positive product \(\prod_{p\ge5}(1-3/p^2)\) now give
\[
 P_{X,Q}(m)\ge c_2 w(m)+o_Q(1),\qquad
 w(m)=\prod_{p^2\mid m}(1-1/p)
\]
for \(m\ne0\), with an absolute \(c_2>0\). The same residue choices occur in the [fixed-coordinate local theorem](FixedCoordinateLocal.lean).

The sum of \(-\log w(m)\) over \(1\le |m|\le X\) is \(O(X)\), since it is bounded by \(4X\sum_p p^{-3}\). For any \(0<\eta<1\) the upper proportion with \(w(m)<\eta\) is \(O(1/\log(1/\eta))\). For the other \(m\), (2) bounds the limsup of the proportion having \(R_X(m)<c_2w(m)/2\) by \(O(\eta^{-2}K^{-2/5})\). First send \(K\) to infinity, then \(\eta\) to zero. This proves the claimed exceptional-set bound. Each atom has mass at most \(27X^{-1/3}\). Each successful \(v\) gives \(z=-v\) for \(m=n\), or \(z=v\) for \(m=-n\), with the sign of both rational companions reversed in the latter case.

This argument supplies no uniform bound on their common denominator and does not give an integer representation for the remaining levels.
