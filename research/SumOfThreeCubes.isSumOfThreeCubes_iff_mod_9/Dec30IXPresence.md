# Both components at a cubic change

**Paper theorem.** Take a change of runs \(P\to R\) in [Switch](Dec30IXSwitch.md), away from the ends of the string. Write
\[
  C(P,R)=\text{scalar}\cdot Q^e J,\qquad
  a=\deg P=e+l,\quad b=\deg R=e+m+1,\quad
  n=\deg J=l+m-e .
\]
Assume \(Q\) is the common cubic axial factor. In particular \(0\le l,m\le e\) by the order and degree bounds of Switch. An active component means nonzero in **scaled** leading reduction, at the end of \(P\) or at the start of \(R\).

1. If \(2n<l<e\) then both components \(D_P,F_P\) are active. If \(2n<m<e\) then both components \(D_R,F_R\) are active.
2. If \(n=0\), both residuals \(F_P,F_R\) and the right denominator \(D_R\) are active. If the left denominator \(D_P\) is inactive, then \(a=2e,\ b=e+1\), the price of \(P\) is positive, that of \(R\) is zero, and
\[
               F_P\sim X^e L^e,\qquad D_R\sim Y^e
\]
where \(Q\sim XYL\) in scaled reduction, and \(L\) is linear with both coefficients nonzero. The symbol \(\sim\) permits a nonzero scalar.

No assumption is made on the number of actual changes or the intervening degrees beyond the fixed bound of the setup. For example this excludes two consecutive zero-price runs with a pure cubic change between them if the next run starts with \(X\)-index zero. Indeed the zero-price kink for \(R\) then forces the initial denominator of the next run to have positive \(X\)-order. Its backward projection through \(R\) is vertical because its \(X\)-index zero must occur in its residual. As in [Tent](Dec30IXTent.md), \(D_R\) is then a pure \(Y\)-power since it is active. But the zero-price kink for \(P\) requires positive \(X\)-order for \(D_R\).

## The cost of a single component

Suppose there is only one active component on the left or only one on the right. Work first on the left. The leading cross is a single product. Let \(j\) be the \(X\)-order of the factor contributed by \(R\). The active component of \(\Phi_P=(Y D_P,F_P)\) has least \(X\)-index \(e-j\), and its least \(Y\)-index is denoted by \(z\). On the right use the following reversed convention. Let \(j\) be the \(Y\)-order of the factor contributed by \(P\) to the cross. The active component of \(\Phi_R\) has least \(Y\)-index \(e-j\) if it is the residual, \(e-j+1\) if it is the first component. Its least \(X\)-index is \(z\).

Write \(r=l\) on the left and \(r=m\) on the right. Let \(q\) be the degree of the active component after removing the specified initial power of \(X\) on the left or \(Y\) on the right. Then
\[
     r+2j\le e,\qquad
     q=r+j \quad\text{or}\quad q=r+j+1.                           \tag{1}
\]
Indeed on the left the active \(X\)-index is at least \(a/2\), and on the right the \(Y\)-order of either factor of the pair \((D_R,F_R)\) is at least \((b-1)/2\). The second value of \(q\) occurs only for the right residual. After also removing the power of exponent \(z\) at the other axis, all remaining factors except for at most \(n\) degrees are copies of \(L\). This uses unique factorization over the scaled leading field. The leading cross is proportional to \(X^eY^eL^e\) times the degree \(n\) cofactor, which is a unit at both axes. The extra factor \(Y\) on a denominator has already been removed in this count.

Use the first actual gap on the left, or the last on the right. If the actual cross there has multiplicity \(k\) of \(Q\), let \(g=\max(0,e-k)\). Then
\[
                             g\le j,\qquad g\le z.                \tag{2}
\]
For the first inequality use the component of the alternating identity (4) of Switch which vanishes on the chosen side but has order \(j\) on the other. If \(k<e\), the two crosses with the actual neighbor have equal multiplicity and the remaining factors are units at both axes after removing that power. The other component of the identity need not vanish. For the second inequality it suffices to consider \(r<e\) since \(r=e\) implies \(j=0\). In the left case the \(Y\)-order of the facing pair \((D_R,F_R)\) is at least \((b-1)/2>e/2\), so the order of the left pair there is strictly smaller and at most \(z\). The identity with the \(Y\)-order therefore gives \(g\le z\). In the right case the \(X\)-order of the facing pair is at least \(a/2>e/2\). Use the \(X\)-order in exactly the same way. A direct change has \(g=0\).

Use the finer unscaled comparisons of [Cone](Dec30IXCone.md), modulo bounded errors. Let \(w\) be the half-width of the actual gap, \(H\) the logarithmic height of the primitive cubic in the frame across the gap from the chosen run, and \(c\) the order removed from the pair \(\Phi\) on transport across the gap. The actual cross bounds of Switch give
\[
                       c+(e-g)H < (e+r+1/2)w.                    \tag{3}
\]
On the left let \(y\) be the order of the \(XY^2\)-coefficient of the primitive cubic in the frame across the gap. On the right use the \(X^2Y\)-coefficient instead. The evaluation on the adapted rational direction gives
\[
                  H\ge\min(w+y,2w),\qquad c\ge2zw .              \tag{4}
\]
For the second inequality, coefficients inactive on the scaled level stay absent at the unscaled displacements under consideration.

If \(y\le w\), each copy of \(L\) contributes at least \(2w-y\) to the increase in content. For example, in the left case the linear factor in the new frame has its \(Y\)-coefficient of order \(y\) after normalization, and transport to that frame has increased the relative order of that coefficient by \(2w\). Thus the gain is \(2w-y\). The same calculation in reverse uses the \(X\)-coefficient on the right. These comparisons can be made inside the scaled leading field with its finer valuation as in [Relay Carry](Dec30IXRelayCarry.md). In particular we need only the factorization there. Multiplicativity gives
\[
                     c\ge 2zw+(q-z-n)(2w-y).                    \tag{5}
\]

For \(y\le w\) the lower bound from (4), (5) on the left of (3) is at least
\[
       (e-g+2(q-n))(w-y)+(2(e-g)+q-n)y .
\]
This drops a nonnegative \(zy\). If \(r+j>2n\), both coefficients are at least \(e+r+1\), by (1), (2). The same holds if \(n=0,\ q>0\). For \(y>w\), (3), (4) give \(2z+2(e-g)\le e+r\), which forces \(r=e,\ z=0\). Thus the [single-component test](Dec30IXPresence.lean) gives the alternatives
\[
         (r+j\le2n,\ n=0\Rightarrow q=0)
                    \qquad\text{or}\qquad (r=e,\ z=0).
\]
This proves the first assertion.

## The pure power

Now take \(n=0\).

* For a single left component with \(q=0\) we have \(l=j=0\), so the only possibility is \(F_P\sim X^a\). This contradicts \(u<a\) in Switch if \(P\) has zero price. Otherwise \(R\) has zero price, and \(b=2e+1\). Its initial denominator has \(Y\)-order strictly greater than \(e\), whereas the cross \(F_P D_R\) has \(Y\)-order \(e\).
* For a single left component with \(l=e,\ z=0\), only the residual can have \(Y\)-order zero. Then \(a=2e,\ b=e+1\). The factorization gives \(F_P\sim X^e L^e,\ D_R\sim Y^e\). Price zero for \(P\) is impossible since (8) of Switch would give \(e\ge3(a/2)-a+1=e+1\).
* A single right component with \(q=0\) must be the denominator with \(m=j=0\), so \(D_R\sim Y^e\). Here \(R\) cannot have zero price, which would require an active residual. But then \(P\) has zero price and \(D_R\) must have positive \(X\)-order.
* A single right component with \(m=e,\ z=0\) cannot be a residual. Indeed \(b=2e+1\) and the initial support bound gives \(Y\)-order at least \(e+1\) for that residual, more than the order of the cross. A denominator would again have zero \(X\)-order despite the zero price of \(P\).

This proves the second assertion.

## Verification scope

The linked Lean module checks the finite comparison (1)–(5) from the indicated bounds over the naturals and reals. The reduction to it, passage between the scales, and pure-power consequences remain on paper. These restrictions do not exclude general cubic changes or prove the centered-row or three-cube theorem.
