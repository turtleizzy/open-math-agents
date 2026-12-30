# Forcing the initial index to zero in pure cubic strings

**Paper theorem.** Work with any fixed bound \(D_*\) on the degrees of the laws in the limiting setup of [Switch](Dec30IXSwitch.md). Consider consecutive runs joined by isolated changes, each with cross a scalar times a power of its cubic axial factor. After discarding a bounded number of runs at each end, depending only on \(D_*\), the following hold in scaled leading reduction.

* Every initial pair \(\Phi=(Y D,F)\) has \(X\)-order zero.
* Every terminal pair has \(Y\)-order at most one. When this order is one, the terminal denominator \(D\) has \(Y\)-order zero.

In particular the price alternates on this interior string. Here \(D=\bar D\) and \(F\) is the normalized residual as in [Tent](Dec30IXTent.md). The case of terminal order zero throughout is excluded for long strings by [Hinge](Dec30IXHinge.md). Terminal order one is still an issue in this argument. We do not suppose that laws at intervening actual powers have any given degrees beyond the fixed bound in Switch.

## Common factors at an endpoint

At a change \(A\to P\), write
\[
      d=\deg A,\qquad a=\deg P,\qquad
      C(A,P)=\text{scalar}\cdot Q^f,\qquad 3f=d+a-1.
\]
In scaled leading reduction \(Q\sim XY L_0\), where \(L_0\) is a linear polynomial with both coefficients nonzero. The relation
\[
             \det(\Phi_A,\Phi_P)=\pm Y C(A,P)
\]
is taken at the terminal endpoint of \(A\) and the initial endpoint of \(P\).

We use a common notation for looking at either endpoint in this change.

* On the right, work at the start of \(P\) in the chart \(Y=1\) and put \(r=a-1-f\).
* On the left, work at the end of \(A\) in the chart \(X=1\) and put \(r=d-f\).

Write \(z,t\) for the least and greatest indices present in the chosen pair in its chart. Write \(h\) for the exponent of the common factor \(L_0\) in these two components. Thus the polynomial gcd is a scalar times the product of the chart variable to the power \(z\) and the remaining linear factor to the power \(h\). This follows from the determinant relation. We have \(0\le r\le f\) by the degree and order bounds of Switch.

Take the last actual gap at this change on the right, or the first on the left. Write \(g=\max(0,f-k)\), where \(k\) counts the copies of \(Q\) in the actual cross. We claim that if
\[
                         g\le z,\qquad r=f\Rightarrow g<z ,
\]
then
\[
                           2(z+h)\le r+g.                         \tag{1}
\]
Use the comparisons of unscaled heights and valuations modulo bounded errors, as in [Presence](Dec30IXPresence.md). If the half-width of the actual gap is \(w\), let \(H\) be the logarithmic height of the primitive cubic in the opposite frame, \(c\) the content of the transported pair, and \(y\) the order there of the \(X^2Y\)-coefficient on the right or \(XY^2\)-coefficient on the left. More precisely, in the right-endpoint calculation use \(X^2Y\) in the frame immediately before the right endpoint. In the left-endpoint calculation use \(XY^2\) in the frame immediately after the left endpoint. Then (3)–(5) of Presence give
\[
 \begin{gathered}
       c+(f-g)H < (f+r+1/2)w,\qquad H\ge\min(w+y,2w),\\
           c\ge 2zw,\qquad y\le w\ \Longrightarrow\
                       c\ge 2zw+h(2w-y).
 \end{gathered}
\]
For the last inequality we only use the repeated factors **common to both components**. Valuation of content is additive under multiplying the pair by a scalar form, including in the scaled leading field with its finer valuation. The same calculation as in Presence gives the gain \(2w-y\) for each copy of the linear factor. The pure chart variable gives \(2w\). This does not require a constant projective direction or a single active component.

If \(y>w\), the inequalities force \(2z+2(f-g)\le f+r\), impossible under our assumptions. If \(0\le y\le w\), use linear interpolation in \(y\). Unless (1) holds, the lower bound for \(c+(f-g)H\) is at least \((f+r+1)w\) at both endpoints. At \(y=0\) use \(2z+2h>r+g\), and at \(y=w\) use \(2z+h+2(f-g)\ge f+r+1\). This proves (1) by the [common factor budget](Dec30IXWidth.lean).

The largest degree of the pair after canceling the gcd in the chart is \(t-z-h\). If this pair agrees in projective direction with a pair of polynomials of degrees at most \(J\), we get
\[
                     t\le z+h+J,\qquad 2J\ge2t-r-g.             \tag{2}
\]
Indeed each member of the coprime pair divides the corresponding member of the given pair. A zero component can be handled directly. The [primitive pair estimate](Dec30IXWidthPrimitive.lean) also gives the elementary test that both entries vanishing at the origin force a constant cross to be zero.

## Directions transported through a run

Consider three successive runs \(A,P,R\), with \(b=\deg R\), \(e\) the multiplicity at \(P\to R\), and degrees \(d,a\) and multiplicity \(f\) at \(A\to P\) as above. Write
\[
        j_P=\operatorname{ord}_X\Phi_P\ \text{initially},\qquad
        h_P=\operatorname{ord}_Y\Phi_P\ \text{terminally}.
\]
Use \(k\) for the least initial \(Y\)-index of \(\Phi_P\) and \(u\) for its least terminal \(X\)-index. Thus \(2k>a,\ 2u\ge a,\ k+h_A\le f+1,\ u+j_R\le e\). The last two inequalities follow by looking at the lowest possible indices of products in the two determinants.

If \(j_P>0\), the initial pair of \(P\) agrees in projective direction with the pair of \(R\) projected backward through \(P\) and normalized. This projected pair has \(X\)-degree at most \(j_R\) in the chart \(Y=1\). Indeed displacement favors smaller \(X\)-indices. If the outgoing factor has passed its cap, the normalized determinant is zero or a pure \(Y\)-power. The latter is impossible because \(X\) divides both entries of the pair of \(P\). If the coverage persists all the way through \(P\), the determinant would have an active term of index \(e\) if nonzero. Yet the degree of the determinant is at most \(a-k+j_R<u+j_R\le e\).

Likewise, if \(Y\) divides **both** terminal components \(D_P,F_P\), the terminal pair of \(P\) agrees with the pair of \(A\) projected forward through \(P\) and normalized. This projected pair has \(Y\)-degree at most \(h_A\) in the chart \(X=1\). If the incoming factor is past its cap, a nonzero leading determinant would be a monomial of \(Y\)-order one. Both terms are divisible by \(Y^2\), since the projected first component of \(A\) retains a factor \(Y\). If the coverage persists, nonvanishing requires degree at least \(f+1\), whereas the determinant has degree at most \(a-u+h_A<k+h_A\le f+1\).

These comparisons use a determinant of pairs after removal of the **individual** pair contents. It may vanish even when the separate normalization of the determinant as a single polynomial is nonzero. In that latter normalization the asserted coefficients at the cap are obtained as in (6) of Switch.

## Propagation to the right

Suppose \(j_P>0\) and use (1) at the start of \(P\) with \(z=j_P,\ t=a-k,\ r=a-1-f\). We have \(r\ge1\) since \(f=a-1\) would force \(j_P=0\) by (5) of Switch. Let \(c_A\) be the \(Y\)-order of \((D_A,F_A)\) just before \(P\). We have \(g\le c_A\) by (4) of Switch. Indeed the \(Y\)-order of \((D_P,F_P)\) is at least \((a-1)/2>f/2\), and these two \(Y\)-orders sum to at most \(f\). Thus they are distinct. If \(r=f\), then \(d=f\), forcing \(h_A=0\) by (5) of Switch, so \(g=0<z\). If \(r<f\), the terminal \(X\)-order of \(A\) is at least \(d/2>f/2\), so taking \(X\)-orders in (4) of Switch gives \(g\le j_P=z\). Hence (1) applies in either case.

Let \(I=1\) when \(P\) has zero price and \(I=0\) otherwise. Since \(k+h_A\le f+1\) and \(h_A\ge c_A\), we have \(t\ge r+g\). At zero price, \(D_P\) has initial \(Y\)-order at least \(k\) when active, by the endpoint estimate of Switch. The determinant divided by \(Y\) therefore gives \(k+c_A\le f\). Thus in general \(t\ge r+g+I\). Using (2) with \(J=j_R\) yields
\[
                   2j_R\ge r+g+2I,\qquad j_R>0 .
\]
Combining this with \(u+j_R\le e,\ 2u\ge a\) and the cubic degree equations gives
\[
                         d+2b\ge3a+6I .                          \tag{3}
\]
So \(j_P>0\) propagates to the right and forces (3) on each subsequent step in the interior of the string.

Along any such sequence the quantity \(2a-d\) increases by at least \(6I\) at a step. No two consecutive indicators vanish, since at least one price at each change is zero. The quantity lies between \(-D_*\) and \(2D_*\). This gives at most \(D_*/2\) disjoint pairs of steps, by the [finite recurrence bound](Dec30IXWidthPath.lean). Thus outside a bounded right end all initial \(X\)-orders vanish.

## Propagation to the left

Keep this latter portion with all \(j=0\), removing the exceptional right end. Suppose \(h_P>0\) and \(Y\mid D_P\) terminally. In particular these conditions hold if \(h_P\ge2\). Now use (1) at the end of \(P\), for the change \(P\to R\), with \(z=h_P,\ t=a-u,\ r=a-e\). We have \(g=0\) by (4) of Switch since \(j_R=0\). Thus (1) applies and \(r\ge2h_P\).

We have \(t\ge r\). At zero price, (8) of Switch gives \(e\ge3u-a+1\ge u+1\), so \(t\ge r+I\). By the forward projection and (2) with \(J=h_A\),
\[
                     2h_A\ge r+2I,\qquad h_A\ge h_P .
\]
Use \(k+h_A\le f+1,\ 2k\ge a+1\) and the two cubic degree equations to get
\[
                            2d+b\ge 3a+6I .                       \tag{4}
\]
Hence \(h_P\ge2\) propagates to the left and the same [recurrence bound](Dec30IXWidthPath.lean), in reverse order, excludes it outside a bounded left end.

It remains to see what happens if \(h_P=1\) and \(Y\mid D_P\). The bound \(2h_A\ge r+2I\), with \(r\ge2\), forces \(I=0\) since \(h_A\le1\) in this interior. Then \(R\) has zero price. Write \(k_R\) for its initial \(Y\)-order. Both its residual and denominator have \(Y\)-order at least \(k_R\), so the cross satisfies \(e\ge1+k_R\). Since \(2k_R>b\) and \(b=2e-r+1\), we get \(r\ge4\), again impossible. Thus when \(h_P=1\), the terminal denominator has \(Y\)-order zero.

Finally, as in the backward projection in [Hinge](Dec30IXHinge.md), every zero-price run in the remaining string has a pure \(Y\)-power for its initial denominator. Indeed its following pair has initial \(X\)-index zero, the following denominator has strictly positive \(X\)-order by (8) of Switch, and its own initial denominator is active by Presence. This precludes two consecutive zero-price runs. The prices therefore alternate after discarding any further boundary runs needed for these tests.

## Verification scope

The linked Lean files prove the stated finite comparisons from their inputs. The choice and normalization of pairs, the width and valuation inputs from the limiting setup, and the assembly into the paper theorem are not formalized here. The remaining terminal order one, more general crosses and the construction of a row remain separate questions.
