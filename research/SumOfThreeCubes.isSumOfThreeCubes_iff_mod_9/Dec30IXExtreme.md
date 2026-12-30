# The cubic with an inactive left denominator

**Paper theorem.** Take a pure cubic change in the setup of [Presence](Dec30IXPresence.md), with inactive terminal denominator of \(P\). Write \(e\) for the multiplicity in the cross. Suppose \(e\ge7\). There must be **at least three actual balanced powers** strictly between the last power of \(P\) and the first of \(R\). There is no extra degree bound on intervening laws and they need not be distinct.

More quantitatively, denote the half-widths of the two outer actual gaps by \(w,v\), the half-distance between the first and last intervening powers by \(D\), and the height logarithm of the primitive cubic in the first intervening frame by \(H_1\). Then
\[
    H_1\ge2w,\qquad
    5 e^2 (H_1+D)<(6e+3/2)(e+1/2)(w+D),\qquad D>H_1.              \tag{1}
\]
Thus the lower bound on \(D/w\) tends to at least four as \(e\) increases. All comparisons are with the unscaled convention of [Cone](Dec30IXCone.md), modulo bounded errors.

## Shape and heights

By Presence the degrees are \(a=2e,\ b=e+1\), the left price is positive on the limiting scale of [Switch](Dec30IXSwitch.md), and the right price is zero there. In the scaled leading field
\[
       Q\sim XYL,\qquad F_P\sim X^e L^e,\qquad D_R\sim Y^e ,
\]
with \(L\) linear and both its coefficients nonzero. A direct actual change is impossible. Across an actual gap the two laws have the same rational value on the adapted first direction, so their cross has a rational zero. A power of an irreducible cubic does not.

The four exponents are \(h,h+2w,h+2w+2D,h+2w+2D+2v\). Call the two intervening frames 1 and 2, allowing \(D=0\), and write \(H_1,H_2\) for the logarithmic heights of the primitive cubic there. Both actual crosses at the ends contain at least \(e\) copies of the cubic. Indeed \(D_R\) has leading \(X\)-order zero, so use the denominator component of (4) of Switch.

Let \(y_1\) be the order of the \(XY^2\)-coefficient in the primitive cubic in frame 1. Use \(c,d\) for the contents of \(\Phi_P,\Phi_R\) on transporting forward by \(2w\) and back by \(2v\), respectively. The actual gap bounds and the first rational direction give
\[
   c+eH_1<(2e+1/2)w,\quad d+eH_2<(e+1/2)v,\quad
                   H_1\ge\min(w+y_1,2w).
\]
By the displayed shape of \(F_P\), we have \(c\ge e\max(0,2w-y_1)\). This uses the finer valuation in the scaled field, as in (5) of Presence. It follows that \(y_1>w\) and \(H_1\ge2w\).

Thus \(X^2Y\) is the unique active term of the cubic at this finer scale in frame 1, and remains so on moving to frame 2. The content gain across the middle interval is \(2D\), so \(H_2=H_1+D\) by (20) of [Block](Dec30IXBlock.md). The normalized pair of \(P\) gains no further content. Its residual in frame 2 has leading reduction proportional to \(X^{2e}\). In frame 2 denote the first rational direction of the last actual gap by \(E_2\). It has local orders \((0,v)\), so the cubic has order \(v\) there. Consequently
\[
              H_2\ge v,\qquad d<v/2 .                             \tag{2}
\]

## The last actual law

Work in frame 2. Let \(T\) be its actual law, and put hats on the two outside laws transported there with the contents removed. Define
\[
 U=C(T,\widehat R)/Q_2^e,\qquad V=C(\widehat P,T)/Q_2^e,\qquad
 \tau=C(\widehat P,\widehat R)/Q_2^e,\qquad M=\nu(\tau).
\]
The two polynomials and the scalar are nonzero integral forms in coefficient variables by Gauss's lemma. With \(Q_2\) the primitive cubic, we have
\[
      U\widehat\Phi_P+V\widehat\Phi_R=\tau\Phi_T,\qquad
               \log\|U\|<(e+1/2)v-d-eH_2\le v/2.                 \tag{3}
\]
All implicit constants are covered by the growing margins of Switch.

Let \(z\) be the order of the pure \(Y^e\)-coefficient of \(D_R\) in its original frame. The only active term of its scaled leading reduction is this one. In particular \(z=o(N)\), using the scale \(N\) of Switch. Since \(D_P\) is inactive at that scale, the outer determinant in frame 2 has order \(z-d\). Thus
\[
                              M=z-d .                             \tag{4}
\]
The orders of the two components of \(\Phi_R\) at the first rational direction in its original frame have minimum \(d\). Indeed that direction has local orders \((v,0)\). By (2), every term with positive \(X\)-index still has strictly higher order, and some term of index zero has order \(d\). The denominator itself has value of order \(z\).

Put \(J=\nu(V(E_2))\). We have \(U(E_2)=0\) by the shared rational direction, so \(V(E_2)\ne0\) by (3). The order \(z'\) of the denominator of \(T\) at this vector satisfies
\[
                         z'=ev+z-d+J-M=ev+J .                    \tag{5}
\]
The factor \(Y\) in the first entries of (3) cancels. The reversed right denominator at \(E_2\) gains \(ev\) by homogeneity and then loses the content \(d\).

## Two high coefficients

We claim
\[
                              M\le J+v.                            \tag{6}
\]
Make the substitution \(E_2+p^v Z E'\), completing the vector with a bounded coefficient vector having unit \(Y\)-coordinate. Here as in Cone the exact exponent can be used up to bounded errors. The leading part of \(X\) is a nonzero constant and that of \(Y/p^v\) is linear in \(Z\) with nonzero root. The pair \(\widehat\Phi_R\) has order \(bv\) and a nonzero leading component proportional to the \(b\)-th power of that linear polynomial. In fact the reverse displacement on the original \(\Phi_R\) was \(2v\), so after removing \(bv\) the resulting displacement is \(v\), where the unique active index is still zero by (2). The pair \(\widehat\Phi_P\) has order zero with constant leading reduction.

Suppose \(M>J+v\). Write \(\xi\le J\) for the order of \(V\) after the substitution. The other product \(U\widehat\Phi_P\) has just one index \(n_0\) in leading reduction. Indeed every nonzero coefficient of \(U(E_2+Z E')\) has order less than \(v/2\) by (3) and integrality, so the substitution selects a unique least index. The order of the product cannot be less than \(\xi+bv\), since its term at \(n_0\) then has order less than \(v/2<M\) before weighting and cannot be supplied by either other term of (3).

In a nonzero leading component of \(V\widehat\Phi_R\) there are at least \(b+1\) terms by the [sparse polynomial argument](Dec30IXConeSparse.lean). Thus there are at least two indices \(i\ge b-1\). Each such coefficient before weighting has order
\[
                    \xi+bv-iv\le J+v<M.
\]
It must be matched by the other product at that same weighted order. This would require both indices to equal \(n_0\), a contradiction. These [finite support and height tests](Dec30IXExtreme.lean) include the first-gap comparison.

## The scalar payment and length

Write \(h_T=h+2w+2D\) for the exponent in frame 2. Use the reduced rational value \(k/G\) common across the last gap, measured on the **left** physical first vector. Set
\[
     G_*=\log G,\qquad
     \rho=\log\max(1, |k/G|p^{-h_T/2}).
\]
As in (13) of Cone, \(G>0\) is prime to the denominator prime and the scalar test applies to the shared value after charging its loss of precision. This loss is \(z-d=M\). Indeed the right value has the extra multiplier of logarithm \(v\), and in the right frame the minimum of the residual and denominator orders on its first direction is \(d\). Thus the precision for the left value, capped at the midpoint, is \(h_T+v-M\). All these displacements and losses are \(o(N)\). The midpoint lift from [Axis](Dec30IXAxis.md) gives the required size test, as in Cone. The scalar obstruction and the height of the evaluated pair of \(T\) give
\[
    \tfrac35(h_T+v-M+G_*)\le h_T/2+G_*+\rho,\qquad
                   z'+G_*+\rho<h_T/4 .
\]
Use (5), (6) to get
\[
                              2ev<3\rho+J.                       \tag{7}
\]

In the archimedean estimate for \(C(\widehat P,T)(E_2)\) the term using the denominator of \(T\) gains \(\rho\) from the shared value. The other product gains the price of \(P\) which is positive at the scale of Switch. All the upper bounds before these gains have logarithms \(o(N)\), so nonvanishing and integrality allow the gain of \(\rho\) on the whole cross as in (15) of Cone. Since the primitive cubic at \(E_2\) has order \(v\), its nonzero integral value has logarithmic absolute value at least \(v\). This gives
\[
              J+\rho<(2e+1/2)(w+D)-c-ev.
\]
By (7) we conclude
\[
               5ev+2J+3c<(6e+3/2)(w+D).
\]
Using \(e(H_1+D)<(e+1/2)v\) proves the middle inequality of (1). If \(D\le H_1\), then \(4(w+D)\le3(H_1+D)\) since \(2w\le H_1\). This contradicts \(3(6e+3/2)(e+1/2)\le20e^2\) for \(e\ge7\). The [price and length calculation](Dec30IXExtremeBounds.lean) checks the elimination.

One intervening power would give \(D=0\). With two intervening powers there is a single internal gap with half-width \(D\). In frame 1 its first vector has \(Y\)-order \(D\), so the nonzero value of the primitive cubic has order at least \(D\) by its scaled axial zero. Thus \(D\le H_1\), also impossible. This proves the theorem.

## Verification scope

The linked Lean modules verify finite polynomial and inequality statements under their displayed inputs. The derivation of those inputs, changes of scale and frame, scalar obstruction and assembly are on paper. This argument does not exclude more intervening powers and does not settle the centered-row or three-cube problem.
