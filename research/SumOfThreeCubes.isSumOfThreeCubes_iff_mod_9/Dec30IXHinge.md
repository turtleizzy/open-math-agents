# A bound on pure cubic strings with both outside orders zero

**Paper theorem.** In the limiting setup of [Switch](Dec30IXSwitch.md) fix any bound \(D_*\) on the degrees of the laws. Consider consecutive runs joined by isolated changes. Impose the following two hypotheses in this string.

1. Every cross of neighboring laws is a scalar times a power of its cubic axial factor.
2. In scaled leading reduction every terminal residual has the top term, and every initial pair has \(X\)-index zero. That is, the terminal \(Y\)-order and the initial \(X\)-order of \(\Phi=(YD,F)\) are zero on every run.

Then the number of runs is bounded in terms of \(D_*\). There is no bound required on the number of intervening actual powers at an isolated change. The proof works entirely at the scaled level once the order and presence results of Switch and [Presence](Dec30IXPresence.md) have been obtained.

Here \(D=\bar D\) as in [Tent](Dec30IXTent.md). Active coefficients and orders of components refer to the scaled leading reductions unless another normalization is specified. The price is the nonnegative difference of heights defined in [Axis](Dec30IXAxis.md). A zero-price run is a run with this difference zero on the limiting scale. A positive run has strictly positive price.

## The two shapes

Use runs far enough from both ends of the string for the indicated neighbors to be present. We may always discard a fixed number of runs in doing this. At least one of any two neighboring runs has zero price. They cannot both have zero price. Indeed, as in Presence, the following denominator has positive \(X\)-order by (8) of Switch, so the backward projection of that following pair at the start of the right zero-price run would be vertical. In a backward projection over any positive distance the residual with index zero gives a pure \(Y\)-power and the denominator vanishes in leading reduction. The initial denominator of the right zero-price run is active by Presence. Hence the projected outgoing cross is active at the start, and it forces this denominator to be a pure \(Y\)-power as in Tent, contradicting (8) applied to the left zero-price run.

In detail, for a zero-price law \(P\) of degree \(a=m+1\), length \(E\), write
\[
       \lambda=m/2-1/4,\qquad L=m/2+1/4.
\]
In the notation of (6) of Switch let \(f,e\) be the incoming and outgoing axial multiplicities and \(x,y\) their coverages into \(P\). The preceding law \(A\) projects forward to a pure \(X\)-power in the residual and zero in the component \(YD\). The following law \(R\) projects back as above. Both denominators of \(P\), meaning the initial and terminal ones, are active by Presence. The two projections give
\[
      f x=\lambda E,\qquad e y=L E,\qquad
             D_P\sim Y^m\text{ initially},\quad
             D_P\sim X^m\text{ terminally}.                         \tag{1}
\]
Indeed the transported determinants including their \(Y\)-factor have content gains \(fx+E\) and \(ey\). The pair of \(P\) gains \((\lambda+1)E\) forward and \(LE\) backward. In each case the projected determinant is active after those gains since the denominator of \(P\) is active. The equalities and \(f>\lambda,\ e>L\) imply strict saturation of each axial factor at the opposite end of the run. Beyond its coverage, each factor becomes a pure power of the unpenalized variable in leading reduction. This proves the shapes, and the same backward calculation alone gives the initial shape used to exclude two consecutive zero-price runs.

The terminal denominator of \(A\), if active, is also a pure \(X\)-power by the first projection applied through \(A\). Denote \(d=\deg A\) and \(b=\deg R\). By [Monomial](Dec30IXMonomial.md) and Presence there are just two types for the incoming change.
\[
\begin{array}{c|c|c|c}
  \text{type}& D_A\text{ at the end of } A & d & f\\\hline
  S &\text{active}& (a+5)/2 & (a+1)/2\\
  L &\text{inactive}&2m&m .
\end{array}                                                       \tag{2}
\]
We use \(L\) for the type only when it cannot be confused with the real slope. The degree relation on the right is \(3e=a+b-1\), and \(e\le a\) by (5) of Switch. If \(k,u\) are the initial \(Y\)-order and terminal \(X\)-order of the residual of \(P\), respectively, Switch gives
\[
        a\ge5,\quad 3k\le2a,\quad 2u\ge a,\quad e\ge3u-a+1.        \tag{3}
\]
For the degree lower bound one can also check \(k>a/2+1/4,\ 3k\le2a\) and \(3u+1\le2a\) in degrees one through four. We also have \(3u-a+1\le m\) even in the boundary case \(e=a\). In this case \(D_P F_R\) has \(X\)-order \(m\), since the initial \(F_R\) has index zero by (8) of Switch and our initial index hypothesis. Thus \(F_P D_R\) must have that same order, which is at least \(3u-a+1\). This excludes \(a=5\).

## A bound on the projected denominator

Suppose the incoming type is \(L\). Write \(Z\) for the preceding zero-price run before \(A\), and \(E_A\) for the length of \(A\). We claim that after **every strictly positive forward displacement from the end of \(A\)**, the separately normalized first component \(Y D_A\) has all its active \(Y\)-indices at most two.

At the end of \(A\) the scaled leading residual is proportional to
\[
                 X^m(cX+d_0Y)^m,\qquad c d_0\ne0,                 \tag{4}
\]
by Presence. Let \(z>0\) be the order of \(D_A\) there, with the pair normalized to order zero. Project \(Z\) forward through \(A\) without dividing by any additional content. Its residual is a pure \(X\)-power in leading reduction. Its first component has order \(E_A\), with leading monomial proportional to \(Y X^{\deg Z-1}\) after removing this order, by (1) for \(Z\).

Consider the determinant of this projected pair against \(A\), dividing by the common factor \(Y\). Its two products have orders \(z,E_A\). The determinant itself has order
\[
        f_A x_A-\lambda_A E_A,\qquad
                 \lambda_A=m-3/4,                               \tag{5}
\]
where \(f_A\) and \(x_A\le E_A\) denote the incoming multiplicity and coverage for \(A\). Indeed the determinant before removing the content of \(A\) gained \(f_A x_A+E_A\) by transport, and \(A\) gained \((\lambda_A+1)E_A\). This argument applies even if cancellation occurs between the products.

Here \(f_A>m\). Otherwise the two coverage fractions at \(A\) sum to at least \((m-3/4)/m+(m-1/4)/m>7/4\), contrary to [Nine](Dec30IXNine.md). In particular the incoming cubic is strictly past its cap whenever (5) is at most \(E_A\).

* If \(z<E_A\), the first product controls the determinant. Its separately normalized leading reduction has a nonzero pure \(X\)-coefficient, since the transported incoming cubic is at or beyond saturation. Thus the separately normalized \(D_A\) also has this coefficient.
* If the determinant has order \(E_A\), the incoming factor is **strictly** beyond saturation. Indeed \(x_A=E_A\) in (5) would give \(f_A=m+1/4\), impossible. Thus at order \(E_A\) this determinant is a pure \(X\)-power. The same description with the zero polynomial holds at this order if the actual order is greater.
* Consequently \(z>E_A\) is impossible. In the chart \(X=1\) the second product at order \(E_A\) is a nonzero multiple of \((c+d_0Y)^m\), with nonzero first coefficient, and the first product would contribute nothing. If \(z=E_A\), the first coefficient of the separately normalized \(D_A\) must be nonzero to cancel that of the second product.

In all cases the minimum \(Y\)-index of \(Y D_A\) at its own leading order is at most two. The indices at a strictly later displacement are all no larger. This proves the claim. See the [coefficient tests](Dec30IXHingeSupport.lean) and [order comparisons](Dec30IXHingeScale.lean).

## At the cap of the following cross

We will prove
\[
              \boxed{\text{type }L,\qquad e<m
                               \quad\Longrightarrow\quad a\le9.} \tag{6}
\]
Keep the assumptions of the preceding paragraph. Set \(S=y=LE/e\), and \(T=E-S\). We have
\[
                 0<T<x,\qquad (m-\lambda)T=(e-L)S .              \tag{7}
\]
This is the [split calculation](Dec30IXHingeScale.lean), using \(f=m\) in (1) and \(L+\lambda=m\).

Use local variables at displacement \(T\) into \(P\), so that the backward distance through \(P\) is \(S\). Use the pairs of \(A,R\) after the substitutions \(Y\mapsto p^T Y\) and \(X\mapsto p^S X\) from the two ends, respectively. Each retains order zero. Normalize the middle pair to order zero there as well.

The two determinants against \(P\) have orders
\[
          (m-\lambda)T-\gamma(T),\qquad (e-L)S-\gamma(T),
\]
respectively, by the transport computation of Tent. In the chart \(Y=1\) their leading reductions at this common order are proportional to
\[
                     X^{2m},\qquad (X+r)^e,\quad r\ne0.          \tag{8}
\]
Indeed the incoming cubic still has only its \(X^2Y\) term active after forward transport and content removal since \(0<T<x\). The outgoing cubic at the backward cap \(S<E\) has just its \(Y^3\) and \(XY^2\) terms active. Its untruncated coverage is exactly \(S\) because \(y=S<E\).

Now use the alternating minor identity on the residual components as in Tent. The two outer residuals have leading reductions proportional to \(X^{2m},1\) in this chart. Thus the determinant of the two outer pairs times the residual of \(P\) has, at the common order above, the polynomial
\[
                        X^{2m}(c_1+c_2(X+r)^e),\qquad c_1 c_2\ne0 .
\]
In particular this is nonzero, with order in \(X\) at most \(2m+1\). The independently normalized leading reductions of the outside determinant and of the middle residual multiply to this polynomial up to a scalar.

The outside determinant has \(X\)-order at least \(2m-2\) in leading reduction. The projected first component of \(A\) has all active \(X\)-indices at least \(2m-2\) by the preceding section. Its product with the residual of \(R\) has the same property. The other product, using the top term of the residual of \(A\), has all active \(X\)-indices at least \(2m\). There can be no leading cancellation hiding terms of lower index, since the first product has all active indices **at most** \(2m-1\). Indeed it uses a factor \(Y\) in the first component of \(A\) and a pure \(Y\)-power for the residual of \(R\).

Finally the leading residual of \(P\) has all \(X\)-indices at least \(a-k\), since no active \(Y\)-index can exceed the initial minimum \(k\) at a strictly later displacement. By (3) this gives at least four when \(a\ge10\), which contradicts the preceding two comparisons. This [polynomial obstruction](Dec30IXHingeSupport.lean) proves (6).

## Length of a string

Follow the degrees of positive runs. One step goes from \(d\) to \(b\) through \(P\). Let the type at each positive run refer to its change into the following zero-price run, so (2) describes the type at \(d\).

If \(e=m\), the type at \(b\) must be \(S\). In fact then \(b=2m\). If its outgoing type were \(L\), both multiplicities at \(b\) would be \(m\). Their forward and backward coverage fractions would sum to at least
\[
             \frac{m-3/4}{m}+\frac{m-1/4}{m}=2-1/m>7/4
\]
since \(m\ge5\). This contradicts the cubic overlap estimate of [Nine](Dec30IXNine.md). That estimate applies to cubics in any fixed degree bound. They are physically distinct across this run, since transporting either cubic costs at least half the run length in height.

If \(e=a\), then \(b=2a+1\) is odd, so the next type must be \(S\), and \(b>2m\ge d\).

For a step starting at type \(S\), (2), (3) imply \(b>d\). If the target type is \(L\), the previous paragraph gives \(e<m\). Both multiplicities are then strictly below \(m\), and the preceding terminal denominator has \(Y\)-order zero. Formula (4) of Tent gives
\[
              e=5u-2a+1\ge(a+7)/2.
\]
Thus \(e\le a-2\) gives \(a\ge11\) and \(b=3e-a+1\ge(a+23)/2\ge17\).

For a step starting at type \(L\) with \(e\le m\), one has \(b\le d\), with equality precisely at \(e=m\). A strict decrease requires \(d\le16\) by (6), and an equality must go to type \(S\).

Consequently the integer
\[
     \begin{cases}
       -d &\text{type }L,\ d\le16,\\
       2d &\text{type }L,\ d\ge17,\\
       2d+1 &\text{type }S
     \end{cases}
\]
strictly increases at each step. It lies between \(-D_*\) and \(2D_*+1\). This gives at most \(3D_*+1\) steps between positive runs once the bounded number of end runs has been discarded. The [finite path calculation](Dec30IXHingePath.lean) verifies the increase and this length bound for \(e\le m\). The additional case \(e=a\) is checked in [DelayEdge](Dec30IXDelayEdge.lean).

## Verification scope

The linked Lean modules check the indicated finite algebra, comparisons and combinatorial conclusion from their hypotheses. The limiting argument, transport and projections, and verification of the hypotheses from the laws are on paper. The theorem does not rule out cofactors, nonzero outside orders, or mixtures with quadratic changes. It does not give a centered row or prove the three-cube conjecture.
