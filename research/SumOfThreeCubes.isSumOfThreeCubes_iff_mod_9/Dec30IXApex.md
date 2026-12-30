# One exceptional prime up to exponent 1.390

This paper proof improves [the quadratic graph comparison](Dec30IXJetGap.md) to \(\eta_0<39/100\). It uses the full precision of the shared lift at the midpoint of a gap. The assumption remains that \(E\) is a power of the denominator prime \(p\). The argument neither reaches \(7/5\) nor constructs centered rows.

## Ingredients retained from the previous proof

Use the hypotheses and symbols of the earlier proof through the definition of the integer cross polynomial \(\mathcal E\), changing \(\eta\) to \(39/100\), \(a\) to \(61/100\). The parameters are now
\[
\begin{aligned}
 L&=11/39,& \sigma&=17/78,& \tau&=28/39,& c&=39/61,\\
 U&=421/2379,& W&=421/4579,& \kappa&=4579/2379,&
 \Delta&=250/2379,\\
 \rho_*&=57/793,& Z_*&=19/338,& Z_+&=417/6266 .
\end{aligned}
\]
The earlier display (2) is replaced below. For interpolation use the nine columns \(G_i i^j\) for \(0\le j\le4\) and \(K_i i^j\) for \(0\le j<4\). The divisibility is now by \(B^4\) and \(5\sigma+4\tau<4\), giving degree at most four before the resultant argument and at most four discarded indices. The coefficient bounds (8) are unchanged in form. Since \(3U<2L\), the same resultant argument again gives degree at most two. The other preliminary estimates need \(1/2+L+2L/4<1,\ W<1/4,\ \sigma+\tau<1\), all of which hold.

As before, work along a sequence of edges with a quadratic right endpoint, with all exponents taken to be limits on a subsequence. Write
\[
   z=Z,\quad z'=Z',\quad s=\nu(D_0),\quad s'=\nu(D'_0),\qquad
   w=\lim \log_B Q,\qquad \nu=v_p/\log_p B.
\]
Thus \(0\le w\le W,\ 0\le z'\le Z_+\), and \(0\le z\le\sigma\). All primed quantities still use the left scale. The bounds (11) and (12) hold. The constant coefficient of \(\mathcal E\) vanishes by the shared value \(M=K/G\) at \(BQ\). The valuation of the first coefficient is at least \(1+d w-\max(z,z')\) by (13) and (14). For the comparison with the first product use \(2UW+(1-c)Z_+<\Delta\), and with the second product use \((2\tau-1)W<L-\sigma\). Thus the first coefficient also vanishes and the derivatives satisfy the exact identity \(N'=lM+QN\) of (15). When \(w=0\) the same comparison already kills all coefficients, so assume \(w>0\). In particular the shear \(l\) is a unit at \(p\) eventually, since \(Pu,l u+Qv\) cannot both have coordinates divisible by \(p\).

## The midpoint bound

Let \(S,T\) and \(S'=PS,T'=lS+QT\) be the marks of the two bases, and write
\[
       m=\nu(M-S)-1,\qquad n_1=\nu(N-T)-1,\qquad n'_1=\nu(N'-T')-1.
\]
These errors are nonzero at finite levels. Indeed, a rational scalar \(s_*\) in the fixed mark \(z(x,y)=s_*x\) gives a constant multiplier on a short balanced vector and violates (1) of the earlier proof. All four basis vectors have nonzero first coordinate. For the limiting comparisons one may truncate the three orders at a fixed large number as explained at the end.

In (5) at \(BQ\) let \(\gamma=\nu(G)\). After removing \(p^{v_p(G)}\) from \(G,K\) and from the modulus \(BQ\), the cost is at most \(O(B^\tau Q^{-2L}p^{-v_p(G)})\). Use the entire prime-to-\(p\) part \(G_*\) as coprime divisor in the scalar test. It follows that
\[
       0\le\log_B G_*\le U-\kappa w-c\gamma,\qquad
       m\ge w-\gamma\ge w-\Gamma(w),\qquad
       \Gamma(w)=\frac{U-\kappa w}{c}.                              \tag{1}
\]
The bound for \(m\) uses \(G(M-S)\equiv0\bmod BQ\). This term matters even when \(\gamma\) is positive.

Put
\[
  h_0=\max\big((1+2U)w-z-cz'-\Delta,\
       \min(2\tau w-cz-z'-\Delta,\ 2\tau w-z-z'-(L-\sigma))\big).
\]
By (11) and (12), any nonzero coefficient of \(\mathcal E\) has normalized valuation at most \(1+(d-1)w+h_0\). We use
\[
\begin{aligned}
  h_0&<w-z,\qquad h_0<w-z',\qquad h_0<(w-z-z')/2,\\
  h_0&<(\max(-z,m)-z)/2,\qquad h_0<(\max(-z',m)-z')/2,\\
   w\le\rho_*-2cz &\quad\Longrightarrow\quad h_0<-z.
\end{aligned}                                                       \tag{2}
\]
In particular \(h_0<\max(-z,m)\) and \(h_0<\max(-z',m)\).

These are strict linear comparisons. For the middle pair take \(x=z\) or \(z'\). Since \(1+2U<2\tau\), \(h_0\le2\tau w-cx-\Delta\). With \(\alpha=1+\kappa/c\), \(C=\max(2\tau/\alpha,1-c)<1/2\) and \(CU/c<\Delta\), we have
\[
 2\tau w+(1-c)x-\Delta
 \le C(\alpha w+x)-\Delta
 < \tfrac12\max(0,\alpha w+x-U/c)
 \le \tfrac12\max(0,m+x)
\]
using (1). For the last implication use \(2\tau\rho_*<\Delta\) and \(1-c<4\tau c\). For the first line use the first-coefficient comparisons and \((2\tau-1/2)W<\Delta\). [The Lean arithmetic](Dec30IXApexScale.lean) checks the rational identities, margins and (2).

## Residual orders

For a quadratic graph put \(C=R/D_0^3,\ v_2=\nu(C)-1\), with \(R\) the quadratic resultant. In the decomposition (17) the residual \(F=A-(SX+TY)D\) has coefficients
\[
   D_0(M-S),\quad D_1(M-S)+D_0(N-T),\quad D_1(N-T)+D_0 C .
\]
Each has valuation at least \(1-z\). More generally, write \((r,m,n_1,s,v_2)\) for the orders, with \(r=-z\) on the left. Then
\[
 \begin{aligned}
     &s\ge0,\quad m+s\ge r,\quad n_1+s\ge\min(r,m),\quad
                       v_2+s\ge\min(r,n_1),\\
     &m<r \Longrightarrow n_1+s=m,\qquad
       n_1<r \Longrightarrow v_2+s=n_1 .                            \tag{3}
 \end{aligned}
\]
For either strict comparison we must have \(s>0\), hence \(D_1\) is a unit at \(p\) by primitivity and (7) of the earlier proof. The lower-order term must cancel, giving the equality. We obtain
\[
 v_2+2s\ge\min(r,m),\qquad
 m<r\Longrightarrow v_2+2s=m.                                     \tag{4}
\]
The same facts hold with
\[
        (r,m,n_1,s,v_2)\longmapsto(2w-z',m+w,n'_1,s',v'_2)
\]
on the right. If \(d=1\) on the left, \(s=0\) and \(m,n_1\ge-z\). In all cases the exact derivative equality gives
\[
 n'_1\ge\min(m,w+n_1),\qquad
 n'_1=\min(m,w+n_1)\quad\text{if }m\ne w+n_1                      \tag{5}
\]
because \(l\) is a unit. For a quadratic left endpoint the resultant bound (9) reads
\[
                        v_2+3s+z\le\rho_*-2cz .                    \tag{6}
\]

## Comparing the second coefficient

If \(d=1\), the nonzero second coefficient is \(-D_0D'_0 C'\). Subtracting 1 from its valuation gives
\[
       v'_2+s'\ge\min(2w-z',n'_1)\ge\min(2w-z',m,w-z)>h_0.
\]
Here \(m\ge-z\) so \(m=\max(-z,m)\). This contradiction eliminates linear-to-quadratic edges.

Let \(d=2\). The second coefficient is as in (18). If \(s'\ge w\), use the residuals in the original cross product. Subtracting 1 from its valuation gives at least
\[
       \min(m+s+s',\ w-z+s',\ 2w-z,\ w+m+s,\ 2w-z').
\]
For example the term \(l^2 F_0 D'_0\) gives \(m+s+s'\), and \(P l F_0 D'_1\) gives \(w+m+s\). All entries exceed \(w+h_0\) by (2), since \(m+s\ge\max(-z,m)\).

Suppose \(s'\le w\). The two terms in (18), after subtracting 1 from their valuations, have respective orders
\[
                2w+v_2+s+s',\qquad w+s+v'_2+s' .
\]
The first exceeds \(w+h_0\). Indeed \(v_2+s\ge\min(-z,n_1)\), so we need only \(w+n_1+s'>h_0\). When \(w+n_1\ge m\), use \(m+s'\ge w-z'\) from the right value. Otherwise \(n'_1=w+n_1\) by (5), and
\[
        w+n_1+s'=n'_1+s'\ge\min(2w-z',m+w)\ge w-z'
\]
since \(m\ge w-z'-s'\ge-z'\). For the second term, \(v'_2+s'\ge\min(2w-z',n'_1)\), and
\[
        n'_1+s\ge\min(m+s,w+n_1+s)\ge\min(\max(-z,m),w-z,w+m)>h_0 .
\]
This proves exact vanishing of the second coefficient. The [Lean comparisons](Dec30IXApexOrder.lean) use (2), (3) and (5).

## Comparing the last coefficient

The curvature identity (24) now gives \(v'_2=w+v_2\). From the residual expansion and the determinant formula for the last coefficient in the earlier proof, its valuation minus 1 is at least both
\[
  \min(m+s,w-z,2w-z'),\qquad
  w+v_2+\min(w+s,s+s',w+s').                                       \tag{7}
\]
It suffices to show that at least one of the bounds exceeds \(w+h_0\).

Suppose \(s\ge w\). If \(m\ge-z\), then \(v_2+2s\ge-z\) by (4), so \(w\le s\le\rho_*-2cz\) by (6). Thus \(h_0<-z\) by (2) and the first bound works. If \(m<-z\), again \(h_0<-z\) by (2). When \(m\ge w-z'\), the first bound works immediately. Otherwise \(m<w-z'\), so both strict cases of (4) apply, giving
\[
                  v_2+2s=m=v_2+2s'.
\]
Thus \(s=s'\) and \(m+s-w\ge\max(-z',m)>h_0\), by the right value inequality and \(s\ge w\). The first bound still works.

Now \(s<w\). If \(s'\le w\), the second bound after subtracting \(w\) is \(v_2+s+s'\). When \(m\ge-z\), twice this expression is at least
\[
                     -z+\min(w-z',m)>2h_0
\]
by (4) at both ends and (2). When \(m<-z\) but \(m\ge w-z'\), it is at least \(m+w-z'\ge2(w-z')>2h_0\). The remaining case \(m<\min(-z,w-z')\) would force \(s=s'\) by (4), \(n_1=m-s,\ n'_1=m+w-s'\) by (3). Then \(m<w+n_1\) since \(s<w\). This forces \(n'_1=m\) by (5), a contradiction.

Finally suppose \(s<w\le s'\). The second bound after subtracting \(w\) is \(v_2+w+s\). If \(m<-z\) then \(m\ge w-z'\), since otherwise (4) forces \(s=s'\). Hence \(v_2+w+s=m+w-s>w-z'>h_0\). If \(m\ge-z,\ n_1\ge-z\), (3) gives \(v_2+w+s\ge w-z>h_0\). For \(m\ge-z,\ n_1<-z\), we have \(v_2+s=n_1\). Were \(w+n_1\le h_0\), it would be strictly below both \(m\) and \(2w-z'\), so (5) and the right strict derivative case of (3) would give
\[
                      w+v_2+s'=n'_1=w+n_1=w+v_2+s,
\]
contradicting \(s'>s\). Thus the second bound works in every remaining case.

The [Lean proof of this comparison](Dec30IXApexFinish.lean) treats the finite real inequalities. The curvature and determinant identities used for (7) are in [the algebraic identities file](Dec30IXJetIdentity.lean). All limiting comparison arguments remain valid if one or more of \(m,n_1,n'_1\) tend to \(+\infty\). Replace the infinite orders by the same sufficiently large real number after passing to limits. This preserves (1) through (6). In (5) when both summand orders are infinite, the resulting derivative order is the common replacement and \(w>0\). If only the output order was infinite, the two finite input orders were equal. Lower bounds for coefficient orders involving infinities can only weaken under this replacement.

All coefficients therefore vanish at sufficiently large edges with a quadratic right endpoint. The stabilization and height argument in [the preceding proof](Dec30IXJetGap.md) applies verbatim with at most four discarded indices. It gives eventual linearity and the contradiction from [the linear bridge](Dec30IXBridge.md). The full row argument and its asymptotic steps are on paper.
