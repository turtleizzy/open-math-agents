# A slope test using the two outside laws

**Paper theorem.** In the limiting setup of [Switch](Dec30IXSwitch.md) take three successive runs of laws \(A,P,R\) with
\[
    \deg P=a,\quad m=a-1,\quad L=a/2-1/4,\quad \lambda=a/2-3/4.
\]
Write \(e_-,e\) for the incoming and outgoing axial multiplicities at the run of \(P\), as in Switch. Assume initially that
\[
                        e_-<m,\qquad e<m.                           \tag{1}
\]
The argument does not require pure crosses, any bounds on intervening degrees besides the fixed bound of the setup, or even a choice of which laws have zero price.

In the scaled leading reduction, let \(k\) be the initial \(Y\)-order of \(\Phi_P\) and \(u\) its terminal \(X\)-order, where \(\Phi=(Y D,F)\) with \(D=\bar D\) as in Switch. Set
\[
              \alpha=k-\lambda-1>0,\qquad\beta=u-L>0.
\]
The two outside orders are the terminal \(Y\)-order of \(\Phi_A\) and the initial \(X\)-order of \(\Phi_R\). When **both outside orders are zero**, the margin of \(P\) has exactly one interior kink. Moreover
\[
 \boxed{\quad (4k-2a-1)(4e-2a+1)=(4u-2a+1)(4e_--2a+3).\quad}       \tag{2}
\]
In general there is a split into two intervals. On the first, every kink of the margin comes from a kink of the projection of the **following** law, with at least the same drop in slope. On the second the same statement holds with the **preceding** law. At the point of the split itself this restriction is not asserted. We give precise formulas below.

For a zero-price \(P\), still with both outside orders zero, the critical denominator orders
\[
        c=\operatorname{ord}_Y D_A,\qquad p_0=\operatorname{ord}_X D_R
\]
are finite and satisfy
\[
     e_-=k+c,\quad e=u+p_0,\qquad
       (4k-2a-1)p_0=(4u-2a+1)(c+1).                             \tag{3}
\]
In particular, if \(c=0\) then
\[
  2k=a+1,\quad e=5u-2a+1,\quad p_0=4n-1,\qquad n=k+u-a\ge1.       \tag{4}
\]
In that case the denominator of \(R\), projected back from the end of the run of \(P\), must have a kink of a specified size at a specified position. Its order function starts with slope \(p_0\), keeps it for distance \(E/(4n)\), and then has slope at most \(n-1\), where \(E\) is the length of the run of \(P\). This uses the leading polynomials of a binomial identity at the split.

## Projecting through a whole run

Measure distances forward from the initial frame of \(P\). Take \(0\le t\le E\), \(s=E-t\). Denote by \(H(t)\) the content order of \(\Phi_A(X,p^tY)\), and by \(J(s)\) the content order of \(\Phi_R(p^sX,Y)\). Here \(A,R\) are taken in their respective frames at the changes. As in Switch the valuations and substitutions are on the limiting scale. Both functions start at zero and are nonnegative, nondecreasing and concave, with initial slopes the two outside orders.

Use the same two transported pairs **without removing their contents**, and let \(\Theta(t)\) be the content order of their determinant. It is finite. Indeed \(A,R\) are different physical laws by [Axis](Dec30IXAxis.md), and the unnormalized cross has finite scaled logarithmic height after transport to a common balanced frame by the estimates of Switch. This also bounds its content above. Multiplication by \(Y\) does not affect the content. The function \(\Theta\) is concave. To see this, every term with \(X\)-index \(j\) in this determinant receives the same coefficient of \(t\) in its order, namely \(\deg A-j\). This holds before combining the terms of the same index. Thus the coefficient after combining still has this slope, unless it vanishes. Equivalently one can start at one common frame and apply a single substitution and a scalar. In particular the determinant is a single family of forms for this comparison.

Write \(\gamma(t)\) for the margin of \(P\), concave with zero values at both ends and positive in between, with endpoint slopes \(\alpha,-\beta\). Let \(x,y\) be the coverage lengths of (6) of Switch. Set
\[
       M_-=e_-x,\qquad M_+=ey,\qquad U=e_--\lambda,\qquad V=e-L.
\]
Then
\[
        M_-\ge\lambda E+H(E),\qquad M_+\ge L E+J(E).              \tag{5}
\]
Indeed \(\Phi_P\) gains order \((\lambda+1)t+\gamma(t)\) on moving forward and \(Ls+\gamma(t)\) on moving back from its own other endpoint. The determinant of \(A,P\) gains \(e_-\min(t,x)+t\), that of \(P,R\) gains \(e\min(s,y)\). The extra \(t\) on the left is from the factor \(Y\).

Normalize the transported middle pair to order zero. Either transport of the middle pair gives that same pair up to a unit. The alternating minor identity for \(A,P,R\) now gives
\[
\begin{aligned}
  \Theta(t)+\gamma(t)&\ \ge\ \min(B_-,B_+),\\
  B_-&=\min(Ut+J(s),\,M_--\lambda t+J(s)),\\
  B_+&=\min(Vs+H(t),\,M_+-Ls+H(t)),
\end{aligned}
\]
with equality if \(B_-\ne B_+\). This follows by writing the outside determinant times the middle pair as the sum of the two other determinants times the respective opposite pairs, with the signs chosen appropriately. For instance the first term has order \(e_-\min(t,x)+t-((\lambda+1)t+\gamma(t))+J(s)\).

For \(0<t<E\),
\[
    Ut+J(s)<M_+-Ls+H(t),\qquad Vs+H(t)<M_--\lambda t+J(s).
\]
Use (5), \(U<L,\ V<\lambda\) by (1), and monotonicity. It follows that
\[
 \boxed{\quad \Theta(t)+\gamma(t)=\min(Ut+J(s),\,Vs+H(t)).\quad}  \tag{6}
\]
For now this is proved where the two arguments on the right differ.

The two arguments are equal at exactly one point \(T\) in \((0,E)\). Indeed the initial slope of \(H\) is at most \(e_-+1-k=U-\alpha\) and the initial slope of \(J\) at most \(e-u=V-\beta\). These follow by taking the two initial orders in the determinants, including the \(Y\) factor at the incoming change. Thus \(Ut-H(t)\) and \(Vs-J(s)\) are strictly increasing in their respective variables, from zero. This proves uniqueness and existence by continuity. It also extends (6) to the split and the endpoints by continuity.

One may replace (1) by the two strict comparisons just before (6) throughout the open interval. For example the first comparison still holds when \(e_-=m\) and \(H(E)>0\), and the second when \(e=m\) and \(J(E)>0\). Both are required. A cap that agrees with the opposite linear term on an interval could otherwise hide cancellation.

## The kink restrictions

On \([0,T]\) we have \(\Theta(t)+\gamma(t)=Ut+J(E-t)\). Both terms on the left are concave, so each slope drop of \(\gamma(t)\) on this interval, away from its endpoints, is at most the corresponding slope drop of \(J(E-t)\). Likewise on \([T,E]\) use \(H(t)\). There are also explicit bounds. Put \(S=E-T\), and let \(h_1,j_1\) be the left slopes of \(H,J\) at \(E\). Then
\[
\begin{aligned}
  \alpha T + J(S)-J(E)+j_1T &\le \gamma(T)\le\alpha T,\\
  \beta S + H(T)-H(E)+h_1S &\le \gamma(T)\le\beta S .
\end{aligned}
\]
For the first lower bound use concavity of \(\Theta\), whose value at zero is \(J(E)\) and whose initial slope is \(U-\alpha-j_1\). The second follows in reverse.

If both outside orders vanish then \(H=J=0\). Thus \(\gamma\) is affine on each side of \(T\) and
\[
               UT=VS,\qquad \alpha T=\beta S.
\]
This proves (2). The [finite comparisons](Dec30IXTent.lean) include the minor identity, the cap comparison, the crossing inequality, the chord and tangent bounds and the ratio.

## The zero-price case

Suppose \(P\) has price zero and both outside orders vanish. The initial residual of \(R\) has its \(X\)-index zero term active. Indeed \(D_R\) has positive \(X\)-order by (8) of Switch. The projection of \(R\) at every strictly earlier frame therefore has zero first component and residual a pure \(Y\)-power in leading reduction. The projection of \(A\) similarly has zero first component and residual a pure \(X\)-power at every strictly later frame.

If the terminal denominator of \(P\) is active, then \(M_-=\lambda E\) by transporting the incoming determinant through \(P\). Since \(e_->\lambda\), the coverage ends before the terminal frame and the transported cross is a pure \(X\)-power in leading reduction by (6) of Switch. Thus this terminal denominator is a pure \(X\)-power. If the initial denominator is active, then \(M_+=LE,\ y<E\) by reversing the outgoing determinant. The initial denominator must then be a pure \(Y\)-power.

Use (1) again. Since the initial denominator of \(P\) is either inactive or of \(Y\)-order \(m\), the order \(e_-<m\) comes entirely from \(D_A F_P\). Likewise \(e<m\) comes entirely from \(F_P D_R\). Thus \(e_-=k+c\), \(e=u+p_0\), so (2) gives (3). If \(c=0\), (9) of Switch gives \(3k-a-1\le k\). Since \(2k>a\), we have \(2k=a+1\). Substitution into (3) proves (4). In particular \(T=p_0 S,\ E=4n S\). The [integer calculations](Dec30IXTentOrders.lean) include this specialization.

## A forced kink of the following denominator

Assume \(c=0\). Write
\[
                      q(s)=v(D_R(p^s X,Y)).
\]
Then \(q(s)\le p_0 s\). In the determinant of the outside pairs, the product of the projected \(D_A\) with the extra \(Y\) and the projected \(F_R\) has order \(t\). The other product has order \(q(s)\). But (6) and (4) give
\[
                         \Theta(t)=\min(t,p_0s).
\]
For \(t>T\) we have \(t>p_0s\), so \(q(s)=p_0s\). This holds through \(s=S\) by continuity.

Work at \(t=T,\ s=S\) with \(Y=1\), taking scaled leading reductions after removing the contents. All polynomials below are over that leading field. At this displacement neither cap is active. In fact the two linear terms agree there and each cap is strictly higher than the opposite linear term. Thus the leading determinants of the two pairs \(A,P\) and \(P,R\), each normalized by its own content, are monomials. This follows directly from the simple leading axial zeros, since \(0<T<x\) and \(0<S<y\). The two normalized outer residuals are monomials too.

The residual component of the alternating identity at \(T\) now gives a binomial on its right side. More explicitly the two terms have the same order and their monomials have different \(X\)-indices. Up to a common monomial shift those indices are
\[
      \deg A + a - 1 - e_-,\qquad \deg A + e
\]
because the incoming determinant includes \(Y\), and the residual of \(R\) is constant in this chart after projection. Their difference is \(e_-+e-m>0\).

On the left of the identity, the normalized middle residual has least \(X\)-index \(a-k\) and greatest \(X\)-index \(u\). Indeed the two adjacent slopes are those of the residual, since \(P\) has zero price. After removing \(X^{a-k}\), write it as \(f\), of degree \(n\) and with nonzero constant term. The outside determinant, after removing \(X^{\deg A-1}\), has shape
\[
                         G(X)=a_0+X D(X),\qquad a_0\ne0.
\]
Here \(D\) is the projected and separately normalized denominator of \(R\), up to a scalar. It has degree \(p_0\), since \(q\) keeps slope \(p_0\) up to \(S\). The projected \(D_A\) is a pure \(X\)-power because \(c=0\).

Consequently \(G f\) is a binomial with nonzero constant term and degree \(p_0+1+n=5n\). Its coefficient at \(n\) vanishes. If \(D\) had no coefficient at an index below \(n\), that coefficient would be \(a_0\) times the nonzero top coefficient of \(f\). Thus \(D\) has an index at most \(n-1\), proving the slope drop of \(q\) immediately after \(S\). This [coefficient argument](Dec30IXTentSupport.lean) uses no root or field extension.

## Verification scope

The three linked Lean modules verify the indicated finite steps from their inputs. The setup, valuation functions, passage to leading reductions, deductions of the inputs, and assembly are paper arguments. The slope restrictions do not eliminate all cubic changes. Neither the centered-row question nor the three-cube theorem is resolved here.
