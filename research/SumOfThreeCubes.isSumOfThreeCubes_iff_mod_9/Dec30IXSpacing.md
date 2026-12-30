# Spacing of isolated changes

**Paper theorem.** In the limiting situation of [Switch](Dec30IXSwitch.md), with any fixed bound \(D_*\) on the degrees, the closed zero set \(\mathcal Z\) is locally finite in the positive half-line. For a run from \(h\) to \(h+E\), if either change uses a cubic axial factor then
\[
                             h\le(2D_*-1)^2 E.                          \tag{1}
\]
More generally every sufficiently long string, in terms only of the degree bound, has an interior run satisfying (1). This concerns **limiting** runs. There is no bound here on the number of actual exponents at a limiting change.

As in [Axis](Dec30IXAxis.md), logarithms to base \(p\), valuations and exponents in the comparisons are taken after division by the limiting scale \(N\). Exact integer formulas use the original quantities before scaling, for instance \(p^h\) in a congruence. Distances of \(o(N)\) have no effect on the comparisons. Small integer forms have limiting logarithmic height zero.

## Three laws in one coefficient lattice

Consider consecutive laws \(Z,P,R\) of degrees \(a,b,c\), with the middle law running from \(h\) to \(h+E\). Write \(A,D,F\) for the local numerator \(\bar A\), denominator \(\bar D\), and residual. At \(h\) we have
\[
           A-\mathcal L D=p^h F,\qquad C(Z,P)=F_ZD_P-D_ZF_P .
\]
Take \(C_-=C(Z,P)\) at \(h\), and \(C_+=C(P,R)\) at \(h+E\). Both are small nonzero integer forms in their respective short bases, of degrees \(n=a+b-1,\ m=b+c-1\). We first suppose they are coprime when viewed in common physical coordinates.

Transport \(R\) back to \(h\) by the adjugate of the basis change, multiplying its numerator by \(p^{-E}\). In the local \(p\)-adic coordinates this substitutes \(p^E X,Y\) in \(D_R,F_R\). The residual congruence implies integrality of the numerator, since the only possible denominator is a power of \(p\). Divide the pair by the common power of \(p\) of order \(J(E)\) in the transported denominator and residual. In forward transport of \(Z\) multiply both numerator and denominator by \(p^E\) and use the basis change itself. In this case divide out the order \(H(E)\) of the common content after substituting \(X,p^E Y\) in \((YD_Z,F_Z)\). These are the orders of [Tent](Dec30IXTent.md). Both pair transformations preserve the congruence, using the appropriate local mark. The real changes of basis have size \(p^{E/2+o(N)}\) in either case.

At \(h\) the numerator and denominator of \(Z,P\) have logarithmic sizes at most \(3h/4,h/4\), respectively. For the transported \(R\) the same bounds hold after adding
\[
                       \mu_R=(c/2-1/4)E-J(E).
\]
Set \(d=a+b+c-2\). Multiply each law by all the monomials raising its degree to \(d\). This gives a square matrix, with \(d+1\) numerator and \(d\) denominator rows. The three blocks have \(m,a+c-1,n\) columns, respectively. It is nonsingular. In a chart with infinity off the first cross a dependence with multipliers \(u,v,w\) gives \(u C_-=w C_+\) up to nonzero scalars, using both crosses in this chart. Then \(C_-\mid w\) and \(\deg w<n\), so \(w=0\), and the first two laws are independent.

Subtract the coefficient rows of the product by \(\mathcal L\) of the denominator block from the numerator block, using integer lifts of the marked coefficients modulo \(p^h\). The determinant is divisible by \(p^{(d+1)h}\). The real logarithmic upper bound is \((d+1)3h/4+dh/4+n\mu_R\). Repeating with \(Z\) transported forward yields
\[
 \frac h4\ \le\ n\big((c/2-1/4)E-J(E)\big),\qquad
 \frac {h+E}4\ \le\ m\big((a/2+1/4)E-H(E)\big).                    \tag{2}
\]
In particular (1) follows. See the [finite independence, determinant and scale bounds](Dec30IXSpacing.lean).

## Common factors and local finiteness

A common primitive irreducible factor of the two crosses must be small in both short bases. If it has degree \(r\), transport forward by \(E\) multiplies its real norm on the logarithmic scale by adding \(rE/2\). The only content removed is at \(p\), by invertibility at other primes. Its order is at most \(E\), since a leading zero at \(Y=0\) is simple, and is zero in the absence of such a zero. By the linear-factor exclusion of Axis we must have \(r=2\). Reversing gives the corresponding zero at \(X=0\) at the other end. In the interior of the strings under consideration Switch gives a common axial factor at each change, unique at either axis. Thus **both** changes adjacent to this run must use quadratic axial factors.

If \(\mathcal Z\) had an accumulation point at a positive finite scale, the isolated-point argument of Axis would give arbitrarily long finite strings of consecutive isolated changes in an arbitrarily short open interval bounded away from zero. Choose that interval so short that (1) fails for every run it contains. By (2) every pair of successive crosses shares a factor. The preceding paragraph gives arbitrarily long strings of quadratic changes, impossible by Switch. This proves local finiteness. All runs have finite positive endpoints by Axis, so there are now no boundary issues in applying the common-factor result to any change. This proves the claims about (1).

## A refinement when the two crosses are coprime

Take \(b\ge2\). All resultants below are homogeneous. In the left frame write
\[
\begin{aligned}
 U&=\nu_p\operatorname{Res}(F_P,D_P),&
 R_0&=\log|\operatorname{Res}(A_P,D_P)|-\nu_p\operatorname{Res}(A_P,D_P),\\
 \Delta&=(b-3/4)h-\log|\operatorname{Res}(A_P,D_P)| .
\end{aligned}
\]
The underlying resultants are nonzero by coprimality of the graph components. Each of these losses is nonnegative. Since \(\nu_p\operatorname{Res}(A_P,D_P)=(b-1)h+U\),
\[
                         h/4=U+\Delta+R_0 .                          \tag{3}
\]
Along the run \(R_0,\Delta\) are constant and \(U\) increases by \(E/4\). Indeed the forward transport of \(F_P,D_P\) uses a substitution of determinant \(p^E\) and then divides by powers of respective orders \((\lambda+1)E,\lambda E\), where \(\lambda=b/2-3/4\). The net increase of \(U\) is \((b(b-1)-(b-1)(\lambda+1)-b\lambda)E\). All these changes are by units away from \(p\).

Put \(J=C_+\circ\operatorname{adj}T\) for the raw transport, where \(T\) is the basis change from left to right. Set
\[
        W=\nu_p\operatorname{Res}(C_-,J),\qquad
        L=nm E/2-\log|\operatorname{Res}(C_-,J)| .
\]
Then
\[
                       \Delta\le L,\qquad R_0\le nm E/2-L-W.       \tag{4}
\]
Here is a proof of both comparisons. In degree \(n+m-1\) use the determinant identity in the first section of [Span](Dec30IXSpan.md). If two forms of degrees \(n,m\) are polynomial combinations of a pair \(A,D\) of degrees \(b,b-1\), their resultant is a multiple of \(\operatorname{Res}(A,D)\), with the quotient a determinant in the coefficients of \(A,D\) and the multiplying forms. Indeed \(n+m\ge 2b-1\). In the block formula of Span take the columns of the Sylvester matrix directly in the indicated image, with no endpoint factors. After a bounded integral shear with \(D(0,1)\ne0\), the determinant formula for the quotient uses no division. In particular it is integral at every prime where all these inputs are integral, and bounded on bounded real inputs.

Away from \(p\), both \(C_-,J\) are combinations of \(A_P,D_P\) with integral coefficients at each such prime. This proves the second comparison. For the first use \(A_P,D_P\) divided by \(p^{3h/4},p^{h/4}\), respectively, and the same for \(Z\). For the raw transported \(R\) divide by these sizes with \((c/2-1/4)E\) added to each logarithmic bound. These normalized forms are all bounded up to logarithmic errors \(o(N)\). Their crosses by ordinary two-row determinants are \(C_-,p^{-mE/2}J\), up to scalars of logarithmic absolute value \(o(N)\). Indeed the raw reverse transport of the middle pair from the end has common extra order \((b/2-1/4)E\), and the two extra exponents add to \(mE/2\). The real quotient bound proves the first comparison.

Let \(e,f\) denote the leading orders at \(Y=0\) in \(C_-\) and \(X=0\) in \(C_+\), respectively. Let \(x,y\le E\) be the corresponding coverages in Switch. Then
\[
             W\ge e(m-f)x+(n-e)fy+ef\min(E,x+y).                  \tag{5}
\]
As in the cubic estimate in [Nine](Dec30IXNine.md), factor the first cross over an algebraic closure at \(p\), taking each root vector primitive there. Its scalar content has limiting order zero. There are \(e\) roots counted with multiplicity whose \(Y\) has order at least \(x\), by simplicity for the responsible factor. This also follows by factoring that primitive factor into linear forms and evaluating at \(Y=0\). At each such root the term of \(X\)-degree \(i\) of \(J\) has order at least
\[
      iE+(m-i)x+\max(0,f-i)y\ \ge\ (m-f)x+f\min(E,x+y).
\]
Indeed at least \(f-i\) copies of the second axial factor must use their pure \(Y\) coefficient when \(i<f\). At every other root the content of \(J\) alone gives \(fy\). This proves (5).

Combining (3)–(5) gives
\[
             h/4\le U+nmE/2-e(m-f)x-(n-e)fy-ef\min(E,x+y).
\]
With two pure cubic powers and \(x+y\ge E\), this reads
\[
                         h/4\le U+ef(7E/2-2x-2y).                 \tag{6}
\]
See the [finite root and budget comparisons](Dec30IXSpacingArch.lean).

A useful companion lower bound is \(W\ge U+n((b/2-1/4)E+J(E))\), where \(J(E)\) again denotes the reverse pair content in (2). Indeed use the determinant identity of Span at \(p\) on the pair \(F_P,D_P\). The first cross lies in its image and the second lies in that image after dividing out the indicated scalar of order \((b/2-1/4)E+J(E)\). This also recovers the first inequality of (2) from (3) and (4).

## Scope

The two new Lean modules verify the indicated finite statements. The identification and transport of the forms, resultant arguments, limiting comparisons, and assembly into the local finiteness theorem are on paper. The result still permits successions of cubic changes separated by comparable limiting runs and gives no construction of a row or a three-cube representation.
