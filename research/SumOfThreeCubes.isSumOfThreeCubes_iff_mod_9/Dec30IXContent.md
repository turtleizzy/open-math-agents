# Keeping the common content at a cubic change

**Paper theorem.** In the limiting setup of [Switch](Dec30IXSwitch.md), suppose a change from \(P\) to \(R\) has cross a scalar times \(Q^e J\) with \(Q\) the cubic axial factor, \(\deg J=n\), \(Q\nmid J\). Write
\[
    a=\deg P=e+l,\qquad b=\deg R=e+m+1,\qquad
          1\le l,m<e,\qquad l+m=e+n .
\]
Here \(J\) is a constant if \(n=0\). There is at least one intervening actual power between the last power of \(P\) and the first of \(R\). Indeed at a direct change the doubled cubic height estimate of Switch requires \(2e\le a\) or \(2e\le b-1\).

Denote the laws at the first and last intervening powers by \(S,T\). They may coincide. Take \(k=e-g\) to be the largest integer at most \(e\) such that the four crosses of \(P,R\) with \(S,T\) are divisible by \(Q^k\) in their respective frames. If
\[
                            l,m\ge 2n+g+1,
\]
then
\[
                \boxed{\deg S+\deg T\ge 6k-2n-3g.}                 \tag{1}
\]
There are stronger individual bounds below. There is no assumption on the prices or on the number of intervening powers.

For a pure power \(Q^e\) with full inheritance \(k=e\), the hypothesis on \(l,m\) holds automatically. In particular **at least one intervening degree is at least \(3e\)**. With the effective slopes \(i,j\) and widths \(\omega,\omega'\) defined below we obtain
\[
\begin{aligned}
  \deg S&\ge 3e+l-\omega-i-j, &
  \deg T&\ge 3e+m-\omega'-i-j,\\
  \max(\deg S,\deg T)&\ge 3e+|i-j|, &
  2\max(\deg S,\deg T)&\ge 7e-\omega-\omega'-2i-2j .
\end{aligned}                                                       \tag{2}
\]
This includes changes with both prices zero. The argument keeps the ordinary \(p\)-content of two polynomials that become proportional after multiplication by the outer pairs.

## Orders and heights

Use the ordered group of unscaled logarithms and orders up to bounded errors, as in [Cone](Dec30IXCone.md). The four relevant exponents are
\[
                h,\quad h+2w,\quad h+2w+2D,\quad h+2w+2D+2v .
\]
Use frames 1 and 2 at the two intervening powers, allowing \(D=0\). We have \(w,v>0\) and all displacements are \(o(N)\). Use \(X,Y\) for the local \(p\)-adic variables, and \(\Phi=(Y\bar D,F)\) as in [Block](Dec30IXBlock.md). Put
\[
 \begin{array}{ll}
 \phi(s)=\nu(\Phi_P(X,p^sY)),&\psi(s)=\nu(\Phi_R(p^sX,Y)),\\
 c_0=\phi(w),\quad c=\phi(2w), &d_0=\psi(v),\quad d=\psi(2v),\\
 c_j=\phi(2w+2D+jv)-\phi(2w+2D),&
 d_j=\psi(2v+2D+jw)-\psi(2v+2D)\qquad(j=1,2).
 \end{array}
\]
The functions start at the respective original frames of the outer laws. Here take \(i,j\) to be the **largest** active slopes at \(2w,2v\) respectively. In this note the definition uses the complete displacements, even when \(y_1\) or \(t_2\) below is positive. Write \(i_0,i+\omega\) for the least and greatest active slopes at \(w\) and \(j_0,j+\omega'\) for the corresponding slopes at \(v\). Thus \(i\le i_0\le i+\omega\), and likewise on the right.

All these slopes are at least \(g\). In fact the left \(X\)-order in the leading reduction of Switch is at least \(a/2>e/2\), and the right \(Y\)-order at least \((b-1)/2>e/2\). At either axis the two orders of the pairs \((\bar D,F)\) sum to at most \(e\). Hence (4) of Switch for the neighbor giving the smallest multiplicity implies that \(g\) is at most the right \(X\)-order and the left \(Y\)-order. The assertion follows by the \(o(N)\) displacements, including for the other intervening law. In particular \(2g<e\) if \(g>0\).

By concavity and the active slopes,
\[
\begin{aligned}
 c_0&\ge(i+\omega)w,& iw\le c-c_0&\le i_0 w,&c_1&\le iv,& c_2-c_1&\ge gv,\\
 d_0&\ge(j+\omega')v,& jv\le d-d_0&\le j_0 v,&d_1&\le jw,& d_2-d_1&\ge gw.
\end{aligned}                                                       \tag{3}
\]

In frame 1 transport the two outer laws to \(\widehat P,\widehat R\), removing both contents of \(\Phi\) as usual. Define
\[
 U=C(S,\widehat R)/Q_1^k,\qquad V=C(\widehat P,S)/Q_1^k,\qquad
 W=C(\widehat P,\widehat R)/Q_1^k,\qquad M=\nu(W).
\]
These are nonzero integral forms with
\[
                      U\widehat\Phi_P+V\widehat\Phi_R=W\Phi_S .       \tag{4}
\]
Here \(Q_1\) is the primitive cubic of logarithmic height \(H_1\). Let \(H_2\) be the corresponding height in frame 2. The outer gap estimates for the first and last actual crosses give
\[
             \log\|V\|< A=(a+1/2)w-c-kH_1,\qquad
             0<B=(b-1/2)v-d-kH_2 .
\]
In the second inequality \(B\) bounds the logarithmic height of the quotient from \(T\) and \(R\) in frame 2. Since \(c\ge2gw,\ d\ge2gv\), these estimates give \(H_1<2w,\ H_2<2v\), and thus
\[
  w+y_1\le H_1,\quad v+t_2\le H_2,\qquad
                   2i+\omega\le l+g,\quad 2j+\omega'\le m+g.       \tag{5}
\]
Here \(y_1,t_2\) are the orders of \(XY^2\) in \(Q_1\) and \(X^2Y\) in \(Q_2\), respectively. We used evaluation at the adapted rational directions as in Cone. Put
\[
    G=\begin{cases}g&y_1>0\\0&y_1=0,\end{cases}
    \qquad
    G'=\begin{cases}g&t_2>0\\0&t_2=0.\end{cases}
\]
Then \(G+G'\le g\) by the first relation in (20) of Block.

Take primitive representatives \(J_1,J_2\) of the cofactor in frames 1 and 2. Write \(r,s\) for the least active \(X\)-index of \(J_1\) and the least active \(Y\)-index of \(J_2\), after removing contents. Thus \(r+s\le n\). Indeed the forward substitution from frame 1 favors larger \(X\)-indices. For a constant cofactor both are zero.

## One side of the change

We prove the individual estimate
\[
 \boxed{\quad \deg S\ge 3k+l-2r-G-\omega-i-j\quad}
                      \qquad\text{if }L:=l-2r-G\ge1.                \tag{6}
\]
First, reverse the outer determinant by \(2w\) from frame 1. The pair \(\widehat\Phi_P\) gains \(2aw-c\), and \(\widehat\Phi_R\) gains \(d_2\). The factor \(Y\) in the determinant is unchanged. In the cross \(Q_1\) gains \(2w+y_1\), since \(y_1<w\) and the two pure coefficients have orders \(\gg N\). The cofactor gains at most \(2rw\) by the choice of \(r\). As \(Q_1\) is primitive, \(M\) is the original content order of the entire cross in this frame. It follows that
\[
 M\ge 2(l-r)w+d_2-c-ey_1,\qquad
             M-A-d_1\ge (L-1/2)w>0 .
\]
For the second estimate use \(d_2-d_1\ge gw,\ H_1\ge w+y_1\) and \(gy_1\le Gw\).

Thus the ordinary orders of \(U,V\) are equal. Indeed \(\nu(V)<A<M\), and each outer pair in (4) has order zero. Put
\[
                     z=\nu(U)=\nu(V).
\]
Take the substitution at \(E_1\) used in Cone, with weight \(w\) and a bounded complementary vector with unit \(X\)-coordinate. Let \(\xi\) denote the order of \(U\) under this substitution and \(\gamma\) the degree of its leading polynomial. Then
\[
                               \xi\ge z+\gamma w.                  \tag{7}
\]
The weighted order of the left outer pair is \(I=aw-x\) with \(x=c-c_0\). Its leading pair has maximum degree \(a-i_0\), with both entries divisible by the power \(a-i-\omega\) of a linear factor with nonzero root. The right pair has weighted order \(d_1\).

The weighted order of \(V\) is at least \(I+\xi-d_1\) by the coefficient comparison preceding (7) of Cone. To recall the comparison, take a top active coefficient of the weighted product \(V\widehat\Phi_R\). Its index is at least the top active index of \(V\), so before weighting it has order less than \(A+d_1<M\). It must be accounted for by \(U\widehat\Phi_P\) in (4). On the other hand at least one coefficient of \(V\) has order \(z\) before weighting, because this basis change is invertible at \(p\). The weighted order is therefore at most
\[
                       z+\deg(V)w = z+(a+K)w,\qquad
                           K=\deg S-3k-1 .
\]
Consequently
\[
                           Kw\ge \xi-z-x-d_1 .                     \tag{8}
\]

The leading polynomial of \(U\widehat\Phi_P\) in its component of top degree has degree \(a-i_0+\gamma\), and the nonzero root mentioned above has multiplicity at least \(a-i-\omega\). As in Cone, it has no coefficients at indices \(u\) with
\[
                      I+\xi-M<uw\le I+\xi-d_1-A .                 \tag{9}
\]
Indeed every coefficient of \(V\) at or below the upper endpoint of this interval vanishes by its height and weighted order, and the term on the right of (4) has ordinary order at least \(M\). Write \(o=i+\omega-i_0\). The upper endpoint is at least \((o+\gamma)w\), by \(c_0\ge(i_0+o)w\), (7), \(k+i_0\ge e\) and \(d_1\le jw\le(e-1)w\) using (5) and \(m<e,\ g<e\).

* If the top index lies above the left endpoint in (9), the [sparse polynomial lemma](Dec30IXConeSparse.lean) gives \(M-A-d_1<(o+\gamma+1)w\). Hence \(\gamma\ge L-o-1\). Substituting (7) in (8) and using (3) gives
\[
                         K\ge \gamma-i_0-j\ge L-\omega-i-j-1 .
\]
* Otherwise \((a-i_0+\gamma)w\le I+\xi-M\), so \(\xi\ge M+x-i_0w+\gamma w\). By (8) this gives \(Kw>(L-1/2-i_0)w\) since \(z<A\). This is sufficient as well.

This proves (6). The finite [degree argument](Dec30IXContentMain.lean) uses the characteristic-zero support test and includes both alternatives. It does not require any fixed relation between \(w\) and the displacement \(2D\).

## Combining the two sides

Use the same proof from frame 2 at the second rational direction, now using the actual last neighbor \(T\). In the determinant calculation the factor \(Y\) costs \(2v\) under forward transport, so \(b-1\) replaces \(a\) in that content calculation. The weighted order of the right pair is \(bv-(d-d_0)\), and the degree of the quotient of \(C(T,\widehat R)\) by \(Q_2^k\) is \(b+(\deg T-3k-1)\). In the right endpoint estimate of (9) the height uses \(b-1/2\) in place of \(a+1/2\), improving the inequality. Thus
\[
       \deg T\ge 3k+m-2s-G'-\omega'-i-j\qquad
                            \text{if }m-2s-G'\ge1 .
\]
When both individual estimates apply, summing and using \(r+s\le n,\ G+G'\le g\) gives
\[
               \deg S+\deg T\ge6k+e-n-g-\omega-\omega'-2i-2j.
\]
By (5) this implies (1). For \(n=g=0\), the individual bounds and (5) also imply (2). The [content and arithmetic checks](Dec30IXContentBase.lean) include these combinations.

## Verification scope

The lifting, transports, comparison of orders, extraction of leading polynomials and assembly of the statement remain on paper. The linked Lean modules cover the finite order arithmetic and sparse polynomial steps. The estimates impose costs on the intervening degrees. They do not exclude arbitrarily high degrees or prove the centered-row theorem.
