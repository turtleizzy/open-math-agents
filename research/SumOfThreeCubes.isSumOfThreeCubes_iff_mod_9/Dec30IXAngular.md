# The left residual at the internal rational direction

**Paper lemma.** Use the setup of [Window](Dec30IXWindow.md), with its active slope hypotheses, and the choice of scales specified below. Put \(W=w/D\) and assume \(2\le W\le3-\delta\) for a fixed \(\delta>0\). Suppose \(e\) is large, \(2l\le e\), and there is a prime \(q>6\) with \(m<q\le e\), where \(m=e-l\). In the internal midpoint calculation of [Tie](Dec30IXTie.md), the order \(\mu_P\) of the **evaluated** pair of the transported left law satisfies
\[
                          i\le\mu_P<i+W+1 .                       \tag{1}
\]
Here orders are in units of \(D\), with no division by \(e\). The pair is the one transported to frame 1 and substituted at the midpoint without removing the additional content \(i\). Neither internal nonvanishing assumption of Tie is needed.

In particular if \(W=2\) and \(l/e\) stays bounded below by a positive constant as \(e\) tends to infinity, the prime number theorem supplies \(q\) for all sufficiently large \(e\). After division by \(e\), the evaluated order and the pair order then have the same limit.

## A binomial tail

Use the integral polynomial
\[
    H(Z)=(1+Z)^e-\sum_{j<l}\binom ej Z^j
                          =\sum_{j=l}^e\binom ej Z^j .
\]
All its nonzero roots are simple and different from \(-1\), by the identity
\[
        (1+Z) Z H'(Z)-e Z H(Z)= l\binom el Z^l .
\]
There is no nonzero rational root. Indeed a rational root \(z\) is integral by monicity, and for \(|z|\ge6\) the root equation implies
\[
                 |z+1|^e\le 2^e |z|^l ,
\]
impossible since \(|z+1|^2>4|z|\) and \(2l\le e\). Modulo \(q\) the polynomial is \(Z^q(1+Z)^{e-q}\). This follows from \((1+Z)^q=1+Z^q\) in that characteristic, with \(e-q<l\le q\). Thus \(|z|\le5\) implies \(z=0,-1\), as required. The [differential identity and simplicity](Dec30IXBinomial.lean) and [exclusion of nonzero rational roots](Dec30IXBinomialPrime.lean) are checked in Lean.

### Scale choice

The Diophantine input on paper is the \(p\)-adic Subspace Theorem, in the two-dimensional case. See [Evertse, Theorem 9.2](https://pub.math.leidenuniv.nl/~evertsejh/dio17-9.pdf#page=1). For fixed \(p\), a fixed algebraic root \(\alpha\) of \(H\) different from zero, and \(\kappa>2\), there are only finitely many rationals \(z\) such that
\[
                      |z-\alpha|_p\le {\rm ht}(z)^{-\kappa}
\]
with the usual maximum height of a coprime numerator and denominator. In fact for the primitive vector \((u,v)\) giving \(z=u/v\), take \(u,v\) at the real place, and \(u-\alpha v,v\) at \(p\). The product of the four absolute values is at most \({\rm ht}(z)^2 |z-\alpha|_p\). Each rational line from the theorem gives at most one fraction.

Choose \(\kappa\) strictly between 2 and \((4-\delta)/(2-\delta)\), taking \(0<\delta\le1\). For each individual row and the fixed degree bound of [Switch](Dec30IXSwitch.md), apply the preceding finiteness for that row's \(p\) and all the finitely many possible \(H\) with the indicated prime condition and all their nonzero roots. When choosing the scales in Switch take the positive unscaled margins to grow faster than the base-\(p\) logarithms of the exceptional heights, and than all required finite orders of differences between distinct roots or between such roots and the exceptional rationals. Include the orders of the nonzero roots themselves. One can impose these finitely many size conditions per row because of the positive row-dependent power savings and the freedom to take the scale as large as needed. The gap width \(D\) also dominates these bounds. Indeed the nonzero integral cross at either external gap has height at most a fixed degree constant times \(w\) minus both adjacent margins in logarithmic units, up to bounded errors. Use \(w\le3D\). This choice does not require uniform Diophantine approximation bounds as \(p\) varies.

Consequently in the ordered group of [Block](Dec30IXBlock.md) no rational \(z\) of order zero can have
\[
        \log_p {\rm ht}(z)\le (W-1)D,\qquad
                        \nu_p H(z)\ge (W+1)D .                    \tag{2}
\]
For if the second comparison holds, factor \(H\) in an algebraic closure of the local field. At least one nonzero root has distance order tending to infinity, and all other distance orders then cost only bounded errors by separation of the roots. Equivalently the bounded errors here can be taken to be negligible compared with \(D\) by the scale choice. Thus some nonzero root is approached beyond the chosen exponent \(\kappa\), since \(W+1-\kappa(W-1)\) is bounded below by a positive constant. The exceptional rationals are excluded by the same choice.

## A rational approximation from the cubic

Use \(P_0=p^{D}\), taking an integral exponent rounded to bounded error. A rational of bounded logarithmic height will be called a bounded scalar. All the comparisons below are modulo bounded errors, including the ones concerning unit orders. We write congruence to order \(L\) if the difference has valuation at least \(LD\) up to bounded error.

In frame 1 let \(E\) be the adapted first direction of the internal gap and \(E_1\) that of the first external gap. Let \(E_2\) denote the last external direction in frame 2. With \(T\) the transition matrix from frame 2 to frame 1, we may write
\[
                           T E_2=\lambda E+P_0 E_1,                \tag{3}
\]
after rescaling \(E_1\) by a bounded nonzero scalar. Here \(\lambda\) has order zero, logarithmic height at most \(D\), and denominator of bounded logarithmic height. Indeed \(E,E_1\) are a basis up to a bounded determinant which is a unit at \(p\), and \(T\) has entries of logarithmic size at most \(D\). Its determinant has order \(2D\) in the original units and it sends the first internal vector in frame 2 to a multiple of \(E\) of order \(D\). The other coefficient in (3) therefore has order \(D\) and differs from \(P_0\) by a bounded factor. The \(X\)-coordinate of \(T E_2\) is a unit.

In local coordinates write
\[
                     E=(x,P_0 y),\qquad E_1=(p^w r,s)
\]
with all four entries \(x,y,r,s\) of order zero. Rounding in \(w\) can be included in \(r\). The \(Y\)-coordinate of \(T E_2\) has order \(W+2\), so
\[
                       s+\lambda y\equiv0
                              \quad\text{to order }W+1 .          \tag{4}
\]
The two middle coefficients of the primitive cubic \(Q_1\) in these local variables are \(P_0 A,B\) with \(A,B\) of order zero, by Window. Its pure coefficients have order much larger than \(w\).

Expand the rational polynomial in the coefficient chart,
\[
  P_0^{-2} Q_1(E+P_0 Z E_1)
              = C_0+C_1Z+C_2Z^2+P_0p^w C_3Z^3 .
\]
Substituting the local coordinates gives the coefficientwise congruence
\[
  C_0+C_1Z+C_2Z^2
           \equiv x(y+sZ)\big(Ax+B(y+sZ)\big)
                           \quad\text{to order }W+1 .             \tag{5}
\]
In particular \(C_2\) has order zero. The coefficients \(C_0,C_1,C_2\) have bounded denominators in logarithmic height and logarithmic heights at most \((W-2)D,(W-1)D,WD\), respectively. This follows from the cubic height \(w\), the bounded coefficients of \(E,E_1\), and \(p\)-integrality up to bounded errors by (5). Since the nonzero value at \(E_1\) has order \(w\) in original units, \(C_3\) is a bounded scalar.

The cubic gains content of order \(3D\) under this transition because its two heights are equal. The value of \(Q_2\) at \(E_2\) has logarithm and order \(w\). Thus \(Q_1(T E_2)=P_0^3 p^w C'_3\) with \(C'_3\) a bounded scalar. By (3) we get the **exact** rational equality
\[
       \lambda(C_0\lambda^2+C_1\lambda+C_2)
                              =P_0p^w(C'_3-C_3).                  \tag{6}
\]
If \(C'_3-C_3\ne0\), the part prime to \(p\) of the numerator of \(\lambda\) divides a nonzero integer of bounded logarithmic height by clearing denominators. The \(p\)-part is bounded in this sense as well, since \(\lambda\) has order zero and bounded denominator. Thus \(\lambda\) has bounded logarithmic height. Now the left side has logarithmic size at most \(WD\), whereas the right side has logarithm \((W+1)D\), which is impossible. It follows that \(C_2=-\lambda(C_1+\lambda C_0)\).

Writing \(R=Ax/(By)\), equations (4), (5) give
\[
         1+R\equiv \lambda^2 C_0/C_2
                     =-\lambda C_0/(C_1+\lambda C_0)
                               \quad\text{to order }W+1 .
\]
Thus \(R\) is congruent to order \(W+1\) to a rational \(z\) of logarithmic height at most \((W-1)D\), namely
\[
                         z=-\frac{C_1+2\lambda C_0}{C_1+\lambda C_0}.
\]
The [chart checks](Dec30IXChart.lean) include an integer version of the divisibility estimate and the ratio identity in any commutative ring.

## Separation beyond leading order

Return to the two products of the outer determinant at the internal midpoint in Window. Use the midpoint substitutions \((X,P_0 Y)\) on frame 1 and \((P_0 X,Y)\) on frame 2. Write the pair entries as \((D_P,F_P)\) and \((D_R,F_R)\) for this paragraph, so the first entries include the factor \(Y\) in the respective pair. At this weight, \(F_P,F_R\) have orders \(i,0\), and \(F_P D_R,D_P F_R\) have the same order. These are the disjoint-product conclusions in the proof of (5) of Window.

There is more separation. Every term of \(F_R\) of positive \(X\)-index \(j\) costs at least \(j(W+1)\) beyond its order at this weight. This is because the right order is constant from original displacement \(W\) to \(2W+1\). Every term of \(F_P\) of \(Y\)-index \(k>i\) costs at least \((k-i)(W+1)\) beyond its own polynomial order, since the left slope equals \(i\) throughout that same interval. The terms of \(D_R\) of \(X\)-index below \(i\) have positive limiting order on the scale of Switch and remain negligible here. The largest \(X\)-index of \(D_P\) is at most \(a-1\).

Consequently after removing the common order of the products, the part of their difference with \(X\)-indices at least \(a=e+l\) is congruent to the first product alone to order \(W+1\). The whole normalized determinant, up to a scalar of order zero, is congruent to
\[
                         X^e Y^{e+1}(AX+BY)^e
\]
to at least that order, since the pure cubic coefficients have positive limiting order on the scale of Switch. Evaluate the part of indices at least \(a\) at the midpoint vector \((x,y)\). Its value is a scalar of order zero times \(H(R)\), up to the same accuracy. If \(\mu_P\ge i+W+1\), the evaluated first product after normalization would have order at least \(W+1\), so \(H(R)\), and thus \(H(z)\), would have that order. This contradicts (2). The lower bound in (1) is immediate from the pair order. This proves the paper lemma.

The use of the \(p\)-adic Subspace Theorem, scale choices, transport, arithmetic height estimates, weighted comparisons and assembly are on paper. The linked Lean modules check the indicated binomial and algebraic statements.
