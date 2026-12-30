# What can precede a Window change

**Paper theorem.** In the limiting setup of [Switch](Dec30IXSwitch.md), take three successive runs of laws \(A,P,R\), with a common axial factor of degree two or three at each change, as proved there away from the ends. Assume that \(P\) has zero price, that the change \(P\to R\) satisfies the hypotheses of [Window](Dec30IXWindow.md), and that the degrees
\[
        \deg A=d,\qquad \deg P=a=e+l,\qquad \deg R=b=e+m+1
\]
satisfy
\[
                4l>b,\qquad 6i\le e,\qquad l\ge2.               \tag{1}
\]
Here \(i\) is the positive slope of Window. Then the following are necessary.

* The change \(A\to P\) is cubic. Its common axial factor has multiplicity \(e_-\) satisfying \(e_-\ge a/2-3/4+l\).
* The price of \(A\) is positive and \(d\ge4l>b\).
* In the initial scaled leading reduction of \(P\), the denominator is a nonzero pure power of \(Y\), up to a scalar. In particular every distinct critical neighbor inherits the full incoming multiplicity in both crosses, in the sense of (4) of Switch.

This applies for all sufficiently large \(e\) in the hypotheses of [Upper](Dec30IXUpper.md), provided the preceding run exists as above. Indeed in its limits \(x=(m-l)/e\) satisfies \(xW\le2(W-2)\) and \(W<219/100\), so \(x<19/100\). This gives \(4l>b\) eventually since \(4l-b=(1-5x)e/2-1\) at finite degree. Likewise \(9i/e\le2(W-2)\) in the limit.

For example, through any string of changes of just this kind out of zero-price laws, occurring at alternate steps, the degrees of the positive-price laws strictly decrease. This does not exclude a single such change or other types of changes elsewhere in a string.

## Two scales at the terminal endpoint

Use \(X,Y\), the residual \(F\) and the denominator \(D=\bar D\) of Switch, and \(\Phi=(Y D,F)\). The scaled leading reductions are the ones on the limiting scale of Switch. At the outgoing midpoint we also use the finer, unscaled leading calculations of Window, with displacement \(o(N)\) in the notation of Switch. Terms vanishing to positive order on the limiting scale stay absent on the finer scale. The degree comparisons below apply to finite polynomials, before dividing degrees by \(e\).

Write \(E\) for the length of the run \(P\) on the limiting scale. Put
\[
 \lambda=a/2-3/4,\qquad L=a/2-1/4,\qquad
 u=\operatorname{ord}_X F_P\quad\text{at its terminal endpoint}.
\]
The orders in leading reduction allow infinity for a zero component. We have \(u>L,\ 3u-a+1\le e\) by (8) of Switch. In particular \(u+i<e\) by \(a\le3e/2\) and (1).

At the outgoing midpoint of Window the determinant has leading reduction proportional to
\[
                          X^eY^{e+1}(p_1X+p_2Y)^e,\qquad p_1p_2\ne0.
\]
The two products occupy disjoint ranges of \(X\)-indices. The residual of \(R\) has zero \(X\)-degree in this reduction. The product \(F_P Y D_R\) supplies the term at \(X\)-index \(a\), and its least \(X\)-index is \(a\). Thus the separately normalized components of \(P\) have the following degrees in \(Y\), on setting \(X=1\).
\[
                  \deg_Y F_P=i,\qquad \deg_Y D_P=l-1 .            \tag{2}
\]
Indeed the indices from \(e\) through \(a-1\) all occur in \(D_P\) in the original homogeneous variables. Each of these terms also occurs in the scaled terminal reduction. In this last assertion we use the fact that the order of the whole outgoing determinant used at the midpoint is \(o(N)\) before removal of the contents. This follows by the small-cross calculation of Switch and the \(o(N)\) displacements. Thus \(D_P\) is active at the terminal endpoint and has at least two terms there.

In the scaled terminal reduction, the residual of \(R\) has \(X\)-order zero and its denominator has \(X\)-order at least \(i\). The outgoing cross has \(X\)-order \(e\). The product \(F_P D_R\) has order at least \(u+i\) there, so the same holds for \(D_P F_R\). Consequently at this scale
\[
                     \deg_Y F_P=a-u\ge\deg_Y D_P+i+1.            \tag{3}
\]

## Transport of the incoming pair

Write \(h_0=\operatorname{ord}_Y\Phi_A\) at the end of \(A\), and \(h\) for the **greatest** active \(Y\)-index of this pair after projecting it forward by \(E\). Thus \(h\le h_0\), since the displacement favors smaller indices. Let \(x,y\) be the lengths of coverage of the two axial factors in (6) of Switch. Thus \(x\) comes from the incoming cross and \(y\) from the outgoing one, both capped at \(E\). By (5) there \(e_-\le a-1\). Substituting \(Y\mapsto p^E Y\) into \(\Phi_A\), its content \(c_*\) has \(c_*\ge h E\) by the active term of index \(h\), and its normalized leading pair has \(Y\)-degree \(h\). The content of \(\Phi_P\) under the same substitution is \((\lambda+1)E\). As the determinant of the two pairs includes the extra factor \(Y\), we have
\[
               e_- x\ge \lambda E+c_*\ge(\lambda+h)E.             \tag{4}
\]

At the end of the run \(P\), the leading determinant of the two normalized transported pairs is either zero or, after removing the factor \(Y\), a pure power of \(X\). Indeed if \(x<E\), the normalized incoming cross itself has this latter form by (6) of Switch. The axial factor has passed the point where its pure \(X\)-coefficient takes over, and all other factors are units at \(Y=0\) in the initial leading reduction. If \(x=E\), the normalized incoming cross still has the term of \(Y\)-index \(e_-\), since its coefficient started at order zero. But the determinant of the normalized pairs has \(Y\)-degree at most
\[
                 h+a-u < h+\lambda+1\le e_-+1.
\]
Thus in that case its leading reduction has to vanish.

Now both components of the projected \(A\) must be active. Otherwise the single surviving product has positive \(Y\)-degree after removing \(Y\), by (3) and the two terms of \(D_P\). This is impossible. Hence the highest \(Y\)-indices must match and
\[
                             \deg_Y F_A\ge\deg_Y D_A+i+1.         \tag{5}
\]
At the finer scale of the outgoing midpoint, again the leading determinant is zero or becomes a constant on setting \(X=1\) and removing \(Y\). Indeed the alternatives with strict excess of the determinant order, or with all other \(Y\)-indices of the normalized cross at positive limiting order, persist through the \(o(N)\) displacements and smaller-scale comparisons. Here we form the leading determinant comparison using the **two products** of the separately normalized components, including their orders. On this finer scale both products must have the same order, again because each on its own has positive \(Y\)-degree by (2). Hence at this midpoint we have
\[
                         \deg_Y D_A=\deg_Y F_A+l-1-i.
\]
This \(Y\)-degree of \(D_A\) is at most the corresponding one in (5). Combining the inequalities proves
\[
                               h\ge l.                            \tag{6}
\]
The [two top-degree comparisons](Dec30IXRelayTops.lean) use polynomial arithmetic over possibly different fields.

## Degree drop

At the incoming change use \(c,q\) for the \(Y,X\)-orders, respectively, of the pair \((D_A,F_A)\) in the scaled reduction. Write \(g,j\) for the \(Y,X\)-orders of \((D_P,F_P)\) at the start of \(P\). Thus \(c\le h_0,\ 2c\le d,\ 2q\ge d,\ 2j<a\) by (1) of Switch, and \(2g>a\) by its zero-price bound on the initial denominator and residual. If \(q\le j\), then \(d\le 2q\le2j<a\), so \(c<g\). The inheritance and actual-gap estimates in (2), (4) of Switch would then give
\[
                  d\ge e_-+2h_0-c\ge e_-+h\ge\lambda+2l\ge a ,
\]
a contradiction. Thus \(q>j\). Thus each actual neighbor inherits at least \(e_- -j\) powers of the incoming factor, and we obtain
\[
      d\ge e_-+2h-j,\qquad e_-+j\le a-1,\qquad
      d\ge2e_-+2l-a+1\ge4l-1/2 .
\]
So \(d\ge4l>b\). For the last actual cross on entering \(P\), its multiplicity \(k\) satisfies \(2k>a\), since \(k\ge e_- -j\ge2e_--a+1\). We also have \(j<h\). These [integer comparisons](Dec30IXRelayDegree.lean) include the room for (3).

## The incoming factor cannot be quadratic

By (4), \(x>3E/4\), using \(4l>a\). Also \(e y\ge L E\) by (7) of Switch, so \(y>E/2\).

Suppose the incoming factor is quadratic. Compare the distinct primitive factors at a balanced frame approaching distance \(t\) into the run \(P\), with \(3E/4<t<x\). Use forward transport for the quadratic and reverse transport for the cubic, removing the contents at \(p\). Put \(s=E-t<y\). The quadratic stays small since its content gain is \(t\). Its pure \(Y^2\)-coefficient now has valuation at least \(t\). The cubic has logarithmic height \(s/2\), since its content gain is \(s\) against the height cost \(3s/2\). Its pure \(Y^3\)-coefficient still has valuation at least \(y-s\). Both content computations use the simple zeros of the factors at the relevant axes, and no other primes enter the changes of coordinates.

Their resultant is a nonzero integer. Its logarithmic height is at most \(s\) by homogeneity. Its valuation is at least \(\min(t,y-s)=y-s\). Indeed the two pure coefficients are the constant terms on setting \(Y=1\), and the local change of coordinates has unit determinant at \(p\). A common divisor of both constant terms divides the fixed-size Sylvester determinant by its first row. But \(y-s>s\). This [contradiction](Dec30IXRelayMixed.lean) rules out the quadratic.

## The initial denominator

Reverse the outgoing cross through \(P\). If the initial denominator of \(P\) is active, the transported denominator has order \(L E\) and its residual the same order. The right residual has order zero and its denominator has strictly positive order, since its initial \(X\)-order in scaled leading reduction is at least \(i>0\). Thus \(e y=L E\), so \(y<E\). The cross after removing content has a pure \(Y\)-power as leading reduction, and the initial denominator of \(P\) must be a pure \(Y\)-power too.

It remains to exclude an inactive initial denominator. Assume it is inactive. At the last actual gap into \(P\), write \(v\) for the unscaled half-width, again in the convention of Window. The primitive incoming cubic has logarithmic height strictly less than \(2v\) in the frame preceding \(P\). Indeed the estimate at the last gap in Switch is
\[
                  k H<(a-1/2)v-\psi(2v),
\]
where \(\psi(r)\) is the content of \(\Phi_P\) on reversing from the first frame of \(P\) by \(r\). We have \(2k>a\). Here and in what follows, all strict comparisons using heights at actual gaps use the growing margins of Switch.

In that preceding frame the \(X^2Y\)-coefficient of the primitive cubic has order less than \(v\). Otherwise evaluating on the shared first vector with \(Y\)-order \(v\) would give order at least \(2v\), impossible. Transporting forward by \(v\) from this frame gives a unique leading \(X^2Y\) term. This is the same cubic, up to scalar, as on reversing by \(v\) from the initial frame of \(P\). The incoming \(A,P\) cross after removal of content at this displacement therefore has leading \(X\)-degree at least \(2e_-\), even allowing a cofactor.

At this weight let \(s\) be the greatest active \(X\)-index of \(F_P\). The first component of \(P\) remains negligible by the inactivity assumption, while \(D_A\) has nonzero scaled leading reduction at the incoming change by the nonzero cross. Thus \(F_P\) accounts for the pair order there. We have \(\psi(2v)\ge(s+j)v\), since \(\psi(v)\ge sv\) and all subsequent slopes are at least \(j\). The cubic height \(H\) is at least \(v\) by the same first-vector test, so
\[
                            s+j+k<a .
\]
The leading cross is entirely supplied by \(D_A F_P\), of \(X\)-degree at most \(d-h+s\) because the initial \(Y\)-order of \(D_A\) is at least \(h-1\). But \(d\le2e_-\) by the incoming \(X\)-order and \(2q\ge d\), and \(s<h\) by the degree comparisons above. This is impossible.

Thus \(D_P\) starts as a pure power of \(Y\) up to scalar. Since its \(X\)-order is zero, (8) of Switch excludes zero price for \(A\). And the \(X\)-order of \(D_A\) is positive, so the denominator version of (4) of Switch gives full inheritance for every distinct critical neighbor. This proves the theorem.

## Verification scope

The three linked Lean modules prove the indicated polynomial, divisibility and arithmetic statements given their inputs. The changes of scale, weighted comparisons, application of earlier paper results and assembly remain on paper. The remaining cubic configuration with a pure initial denominator is not excluded by this argument. Neither the centered-row question nor the original sum-of-three-cubes conjecture is solved here.
