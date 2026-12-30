# A cubic change through a single intervening power

This is a paper estimate in the [limiting setup of Switch](Dec30IXSwitch.md). It works independently of the (fixed) degree bound on the intervening law. It addresses a subset of the cubic changes left by [Nine](Dec30IXNine.md).

**Claim.** At a limiting change from \(P\) to \(R\) of degrees \(a,b\), suppose that

* the price of \(P\) is zero and the price of \(R\) is positive,
* the cross is a scalar times \(Q^e\), with \(Q\) the common cubic axial factor,
* \(e<a<2e\) and \(e<b-1<2e\).

It is impossible to have exactly **one** actual balanced power between the last power carrying \(P\) and the first carrying \(R\), with both actual changes involving at least \(e\) copies of \(Q\) in their crosses.

The statement makes no assumption on the shape of the intervening law beyond those of the setup. To illustrate, the configuration \(a=6,\ b=7,\ e=4\) when the left price is zero and the right one positive automatically satisfies the condition on the copies of \(Q\), by (8) and (4) of Switch. The one intervening power in this example is excluded here even if its degree is eleven or higher.

## Two actual gaps

Use \(S\) for the law at the intervening power. Write
\[
       a=e+l,\qquad b=e+m+1,\qquad l+m=e.
\]
Here \(l,m\ge1\). By the zero-price bound (8) of Switch, \(a\le2e-2\), \(l\le e-2\) and \(e\ge4\). Indeed if \(u\) is the terminal \(X\)-order of the residual of \(P\), then \(2u\ge a\) and \(e\ge3u-a+1\), with \(a\ge5\). The initial denominator of \(R\) has \(X\)-order at least \(2u-a+1\ge1\) in the leading reduction of Switch. We will use that its \(X^0\) coefficient has order \(\gg N\) in the original rows.

Write \(h,h+2w,h+2w+2v\) for the three actual exponents. Both \(w,v\) tend to infinity and are \(o(N)\). Throughout the proof **do not divide logarithms or valuations by \(N\)**. Write \(\nu\) for the valuation with \(\nu(p)=1\), and use base \(p\) logarithms. We compare these quantities up to bounded errors, as follows.

Work along the ultrafilter in the setup. Take the ordered group of real sequences modulo sequences bounded on a set in the ultrafilter. A strict inequality means that the difference tends to infinity along the ultrafilter. All comparisons below have this convention. A leading reduction normalizes the least coefficient valuation to zero and keeps terms at bounded distance from that minimum. Formally the residue field is the ring of sequences of \(p\)-adic numbers with valuations bounded below modulo its ideal of sequences whose valuations tend to infinity. It has characteristic zero since every fixed nonzero rational has bounded valuation. Products of leading reductions are leading reductions of products up to a nonzero scalar. Integer powers of \(p\) in substitutions or normalization can be rounded by bounded amounts in the exponents. For the calculations one can always use the actual integer valuations or the integer exponents of the adapted bases. All leading polynomial equalities are up to the resulting unit factors as appropriate.

Constants from bounded degrees and adapted bases cost bounded logarithms. For instance, the bases and their inverse estimates in the [linear argument](Dec30IXBridge.md) only require factors polynomial in \(p\) times absolute constants. The original positive margins \(\gamma_P,\gamma_S,\gamma_R\) can be taken to tend to infinity, by the choice of scales in Switch. Thus omitting any one of them gives a strict upper bound in this convention.

Use the original notation \(\Phi=(Y\bar D,F)\) and local \(p\)-adic coordinates \(X,Y\) from Switch. Work in the frame at \(S\), and write \(Q\) there for the primitive integral cubic in coefficient variables. Let \(H=\log\|Q\|\). Its pure coefficients in \(X,Y\) have valuations \(\gg N\). Write \(t,y\) for the respective valuations of the \(X^2Y,XY^2\) coefficients, so \(\min(t,y)=0\). Their valuations are \(o(N)\), since both middle terms occur in the leading reduction of Switch. They need not both occur in the finer leading reduction used here.

Let \(E_1\) be the first adapted basis vector for the first gap, in the basis on the right of that gap, and \(E_2\) the first such vector for the second gap, in the basis on its left. Both are written in the coefficient frame at \(S\) and have bounded logarithmic height. In the local \(p\)-adic coordinates their valuations are
\[
               E_1:(w,0),\qquad E_2:(0,v).
\]
Indeed the primitive physical vector gains the first multiplier of the adapted basis on the right, and the precise order of its horizontal approximation on the left is given by the second multiplier, as in the linear argument. The powers on either side of a gap of length \(2w\) have logarithms \(w+O(1)\), and similarly for \(v\). In particular the two vectors give a change of variables invertible over \(\mathbb Z_p\).

Use
\[
 \begin{aligned}
 \phi(s)&=\nu(\Phi_P(X,p^sY)),&
 \psi(s)&=\nu(\Phi_R(p^sX,Y)),\\
 c_0&=\phi(w),\quad c=\phi(2w),&
 d_0&=\psi(v),\quad d=\psi(2v),\\
 c_1&=\phi(2w+v)-c,&d_1&=\psi(2v+w)-d,\\
 c_2&=\phi(2w+2v)-c,&d_2&=\psi(2v+2w)-d.
 \end{aligned}
\]
Here the two pairs are taken in their own initial frames of the calculation. Thus \(\phi,\psi\) are minima of lines with nonnegative integral slopes and have value zero at zero. The slope notation will be specified after the height comparisons.

Transport \(P,R\) to the frame at \(S\) as in Switch. On the pairs \(\Phi\) this gives
\[
   \widehat\Phi_P=p^{-c}\Phi_P(X,p^{2w}Y),\qquad
   \widehat\Phi_R=p^{-d}\Phi_R(p^{2v}X,Y).
\]
The scalars here remove the actual \(p\)-contents. Write \(C\) for the cross, or determinant up to sign divided by \(Y\). Define
\[
 U=C(S,\widehat R)/Q^e,\quad V=C(\widehat P,S)/Q^e,\quad
 T=C(\widehat P,\widehat R)/Q^e,\qquad M=\nu(T).
\]
These are nonzero integral forms in coefficient variables, with \(T\) a constant. This follows from the integral transports in Switch, the hypothesis on the powers of \(Q\), and Gauss's lemma. We have
\[
                 U\widehat\Phi_P+V\widehat\Phi_R=T\Phi_S.          \tag{2}
\]
Put
\[
 A=(a+1/2)w-c-eH,\qquad B=(b-1/2)v-d-eH.
\]
The two actual cross estimates in Switch give
\[
                          \log\|V\|< A,\qquad \log\|U\|< B .       \tag{3}
\]
In particular \(H<2w,2v\). The valuations at \(E_1,E_2\) give \(H\ge\min(w+y,2w+t)\) and \(H\ge\min(v+t,2v+y)\), since neither value is zero by irreducibility. Thus \(y<w,\ t<v\) and
\[
                         H\ge w+y,\qquad H\ge v+t .              \tag{4}
\]
These also give the exact valuations of the two values, \(w+y,\ v+t\).

Let \(i_0,i+\omega\) be the least and greatest active slopes of \(\phi\) at \(w\), and take \(i\) to be the **greatest** active slope at \(2w-y\). Similarly \(j_0,j+\omega'\) are the extreme active slopes of \(\psi\) at \(v\), and \(j\) is the greatest active slope at \(2v-t\). Thus \(i\le i_0\le i+\omega\) and \(j\le j_0\le j+\omega'\). These definitions allow the slopes to decrease after \(w,v\). Concavity gives
\[
 \begin{aligned}
 c_0&\ge(i+\omega)w,&c&\ge c_0+i(w-y),& c_1&\le i v,\\
 d_0&\ge(j+\omega')v,&d&\ge d_0+j(v-t),& d_1&\le j w .
 \end{aligned}                                                    \tag{1}
\]
Indeed the slopes from \(w\) to \(2w-y\) are at least \(i\), and the subsequent slopes are nonnegative and at most \(i\). We have \(i+\omega\le l,\ j+\omega'\le m\) by \(A,B>0\), since \(c\ge c_0,\ d\ge d_0\). In fact
\[
            2i+\omega\le l,\qquad 2j+\omega'\le m.
\]
For the first bound, \(c+e(H-w)\ge(2i+\omega)w+(e-i)y\) and \(e>l\ge i\). Use the same calculation for the second.

The coefficients of the determinant \(Y T Q^e\) at \(X\)-indices \(e,2e\) have orders \(M+ey,M+et\). In the raw pairs before removing contents a term at index \(e\) uses a \(Y\)-index \(l+n\) on the left and an \(X\)-index \(n\) on the right. This costs at least \(2lw+\psi(2w+2v)\). The other extreme is symmetric. Hence
\[
             M\ge 2lw+d_2-c-ey,\qquad
             M\ge 2mv+c_2-d-et .                                \tag{5}
\]
In particular \(M>A,B\), by (4) and \(l,m\ge1\).

## The gap in the coefficients

Consider the substitution \(E_1+p^w Z E_2\) in coefficient variables. Here use the actual integral exponent at the first vector on the right of the first gap, differing from \(w\) by \(O(1)\). Write \(\xi\) for the order of \(U\) under this substitution and \(g\) for the degree of its leading reduction. Then
\[
                        gw\le\xi\le\log\|U\|.
\]
The left inequality holds by integrality and the right one by taking any nonzero coefficient before weighting. Indeed the coefficient change by \(E_1,E_2\) costs bounded logarithms and is invertible. Under this substitution the local \(X\) has order \(w\) with leading part a linear polynomial \(L(Z)\) of degree one and nonzero constant term. The local \(Y\) has order zero with constant leading part. Therefore
* \(\widehat\Phi_P\) has order \(I=aw+c_0-c\). Its leading pair has maximum degree \(a-i_0\) and both components are divisible by \(L^{a-i-\omega}\).
* \(\widehat\Phi_R\) has order \(d_1\).

For example in the first calculation a term of \(Y\)-index \(k\) contributes the power \(L^{a-k}\) and has the additional order \(kw\). Distinct active indices cannot cancel as these powers have distinct degrees.

We prove the following alternative. Either
\[
  M<A+d_1+(\omega+g+1)w,\qquad\text{or}\qquad
  M\le \xi+(i_0-i)w+iy.                                           \tag{6}
\]
Write \(\xi_V\) for the order of \(V\) under the substitution. We may assume \(M>A+d_1\). The order of the product \(V\widehat\Phi_R\) is \(\xi_V+d_1\), and its leading reduction has a nonzero coefficient at an index \(k\) at least as large as the degree of the leading reduction of \(V\). The valuation of this coefficient before weighting by \(p^{kw}\) is at most \(\log\|V\|+d_1\), since a nonzero unweighted coefficient of \(V\) has valuation at most its logarithmic height up to bounded errors. Thus this coefficient has smaller order than any nonzero coefficient of \(T\Phi_S\) before weighting. Comparing it in (2) gives
\[
                           \xi_V+d_1\ge I+\xi .
\]
In particular every unweighted coefficient of \(V(E_1+Z E_2)\) at an index \(k\) with \(kw\le I+\xi-d_1-A\) is zero, since its valuation would exceed its available height by (3). The same low coefficients of \(V\widehat\Phi_R\) vanish. Therefore the leading reduction of \(U\widehat\Phi_P\) has no terms at indices in the interval
\[
                    I+\xi-M <kw\le I+\xi-d_1-A .                 \tag{7}
\]

Choose the component of degree \(n=a-i_0+g\) of this last leading pair. Its nonzero root from \(L\) has multiplicity at least \(n-\omega-g\). Over characteristic zero a polynomial of degree \(n\) with such a root must have at least \(n-\omega-g+1\) terms. One proof applies \(Z\,d/dZ\) minus an active exponent, killing just one term and reducing the multiplicity by at most one, then uses induction.

Suppose the second alternative of (6) fails. The top index satisfies \(nw>I+\xi-M\), since \(I\le(a-i)w+iy\) by (1). Also \((\omega+g)w<I+\xi-d_1-A\). Indeed \(d_1\le jw<(e-1/2)w\) and \(c_0\ge\omega w\). Thus the endpoints required for the support count are available. If the right side of (7) reaches the top index it gives an immediate contradiction. Otherwise, if the interval has length at least \((\omega+g+1)w\) in weighted units, take the largest integer index with \(kw\) below or equal to its right endpoint, and the preceding \(\omega+g\) indices. They are all in the interval, contradicting the support count. This proves (6). The [sparse polynomial lemma](Dec30IXConeSparse.lean) verifies the support argument.

By (5), \(M-A-d_1\ge(l-1/2)w\). In the first alternative of (6) we obtain \(g>l-\omega-3/2\), hence \(\xi\ge(l-\omega-1)w\) by integrality of \(g\). In the other alternative we have \(\xi>(l-\omega-1/2)w-iy\). Repeating the same argument at \(E_2\) interchanges \(P,R\) and uses \(b-1=e+m\) in the corresponding height bound. The weighted pair there has content \(bv+d_0-d\). The right endpoint of the forbidden interval only increases relative to the comparison above because the offset in the height bound is now \(-1/2\) in place of \(+1/2\).

Write
\[
   L_0=l-\omega,\quad R_0=m-\omega',\quad
   c'=c-\omega w,\quad d'=d-\omega' v.
\]
Both \(L_0,R_0\) are nonnegative by (1), (3), (4). We have obtained
\[
 \begin{aligned}
 (L_0-1)w-iy &< B=(R_0+1/2)v-d'-e(H-v),\\
 (R_0-1)v-jt &< A=(L_0+1/2)w-c'-e(H-w).
 \end{aligned}                                                    \tag{8}
\]
Adding and using \(c'\ge2iw-iy,\ d'\ge2jv-jt\) gives
\[
                 2i(w-y)+2j(v-t)+e(2H-w-v)<3(w+v)/2 .
\]
This forces \(i+j\le1\). Otherwise one can lower the two integers to have sum two. For \(i=j=1\) use \(y+t\le2H-w-v\) and \(e\ge4\). For \(i=2\) one has \(e\ge6\) since \(4\le l\le e-2\). Thus \(4w+2(2H-w-v)<3(w+v)/2\), impossible since \(2H-w-v\ge|w-v|\). For \(j=2\) one has \(e\ge5\), so even \(4v+2H-w-v<3(w+v)/2\) is impossible using \(w\le H<2v\). When \(i+j=1\) we get \(B<L_0w\). Indeed substitute the second line of (8) into the expression for \(B\), giving
\[
 B<(L_0+1/2-2i)w+(3/2-2j)v+iy+2jt-e(2H-w-v).
\]
Use \(iy+2jt\le2(2H-w-v)\) and \(2H-w-v\ge|w-v|\). Also (6) in either alternative gives \(M<A+d_1+(\omega+1)w+\xi\), since \(i\le1,\ y<w\). The [coefficient calculation](Dec30IXConeBounds.lean) and [slope-drop tests](Dec30IXDrop.lean) give finite checks.

## The middle coefficient

Put \(\delta=t-y\). In a calculation only with valuations move the frame at \(S\) forward by \(\delta\), allowing either sign. That is, increase the forward displacement for \(P\) to \(2w+\delta\) and the reverse displacement for \(R\) to \(2v-\delta\). Both are strictly greater than \(w,v\) respectively. Normalize the two pairs by the resulting orders
\[
              c_\theta=\phi(2w+\delta),\qquad
              d_\theta=\psi(2v-\delta).
\]
No actual balanced power is needed at this frame. The leading determinant after removing its content is proportional to
\[
                         X^eY^{e+1}(u X+u'Y)^e,\qquad uu'\ne0 .   \tag{9}
\]
Indeed the substitution on \(Q\) gives its two middle coefficients equal orders. Its pure coefficients are still of order \(\gg N\). In particular every \(X\)-index from \(e\) to \(2e\) is active, by characteristic zero. The order of this determinant before removing its own content but after normalizing both pairs is
\[
            M_\theta=M+c+d+ey+l\delta-c_\theta-d_\theta.           \tag{10}
\]
To see this use the coefficient at index \(e\), which gains \(l\delta\) from the change of the displacements. Each contribution there has left \(Y\)-index larger than right \(X\)-index by \(l\).

At this frame the active \(Y\)-indices on the left are at most \(i\) and the active \(X\)-indices on the right are at most \(j\), by monotonicity of active slopes. Thus the determinant of the leading pairs vanishes. Otherwise (9) would have width at most \(i+j\le1\). At least one of \(i,j\) is zero. On that side the first component of the leading pair vanishes, because the first component is \(Y\bar D\) on the left and the right denominator has no \(X^0\) term at these orders. By proportionality the first component vanishes on the other side too.

Now consider the two products in the determinant separately. The left residual times the right first component has leading \(X\)-indices at least \(a-i+1\), and the left first component times the right residual has leading \(X\)-indices at most \(a-1+j\). These ranges are disjoint. Here a component of order \(\gg N\) could simply be omitted, since \(M_\theta=o(N)\) by the cross height bounds and (10). Both products must be present at order \(M_\theta\) since (9) has indices on both sides of \(a\). Consequently each first component has order \(M_\theta\) while each residual has order zero. Also \(i+j=1\), since otherwise the index \(a\) would be missing. In particular \(B<L_0w\).

Return to the substitution \(E_1+p^w Z E_2\) in the frame at \(S\). The determinant has order \(M+e(w+y)\), with nonzero constant term in leading reduction. The first product has order at least
\[
   aw+c_0-c\ +\ d_\theta-d+M_\theta+(w+\delta).
\]
Indeed the right first component is transported from the middle by increasing its reverse displacement by \(w+\delta\), and has \(X\)-order at least one. The displayed bound strictly exceeds \(M+e(w+y)\) by (10), since \(c_\theta-c_0\le i_0(w+\delta)\) and \(i_0\le l\). In detail the difference is at least \((l+1-i_0)(w+\delta)>0\). Moreover the right residual has order \(d_1\) here. Its increase beyond the middle is at most \(j(w+\delta)\), so it still attains the minimum of the right pair.

Thus at the substitution the second product accounts for the entire leading determinant. Both its factors must have their constant terms active. Let \(z,f\) be the valuations of \(\bar D_P,F_P\) at the first adapted vector of the left frame, before transport. The left first component evaluated at \(E_1\) after transport and normalization has order \((a+1)w+z-c\), by homogeneity and the factor \(Y\) in this component. It follows that
\[
  (a+1)w+z-c+d_1=M+e(w+y),\qquad
  z=M+c+ey-(l+1)w-d_1\ge(l-1)w.                                  \tag{11}
\]
The last inequality uses (5). We also have \(f\ge c_0\) by evaluation in the left frame. Consequently
\[
                   \mu=\min(f,w+z)\ge(\omega+i)w,                \tag{12}
\]
since \(i+\omega\le l\) by (1), (3), (4). The [middle coefficient and order tests](Dec30IXConeMiddle.lean) verify the polynomial and arithmetic comparisons here.

## Paying for the first direction

At the first actual gap use the rational value \(k/D\) in lowest terms, \(D>0\), shared with \(S\) in the [midpoint comparison](Dec30IXAxis.md). The value here is taken on the left physical first vector, so the value on the right first vector includes the extra multiplier of logarithm \(w\). The denominator \(D\) is prime to \(p\). Indeed the midpoint lift \(K/G\) is \(p\)-integral, since \(K\equiv G\mathcal L\bmod p^{h+w+O(1)}\) for the mark \(\mathcal L\) of the left vector and \(G\ll_p p^{h/4-w/2}\).

Write \(D_*=\log D\) and \(r=\log\max(1,|k/D|p^{-h/2})\). The loss of precision of the reduced value at the midpoint is
\[
             Z=\max(0,w+z-f)=w+z-\mu ,
\]
because \(k/D-\mathcal L\) has order \(h+f-z\). Thus the scalar test of the linear argument applied at precision \(h+w-Z\), multiplier and divisor both \(D\), gives
\[
                  \frac35(h+w-Z+D_*)\le h/2+D_*+r .              \tag{13}
\]
Indeed the left physical first vector lies in the midpoint horizontal lattice. We have \(p^Z D\le G\) up to bounded logarithms, giving a strict power saving in the last size test. The assumption on the support of the progression step is used here. The midpoint comparison also guarantees nonzero denominator values.

Let \(z'\) be the order of \(\bar D_S(E_1)\) and \(J=\nu(U(E_1))\). The latter is finite, since \(V(E_1)=0\) and (2) holds with \(T\ne0\). The denominator and numerator bounds on \(S\), and (2) evaluated on its first component, give
\[
 z'+D_*+r<(h+2w)/4,\qquad z'=z+(a+1)w+J-c-M .
\]
For the first inequality, the denominator value is an integer multiple of \(D\), with that multiplier of order \(z'\), since the value of the rational law at \(E_1\) has denominator \(D\). Together with (13) this gives
\[
             (a+1/2)w+J-c-M < 3r/2+z/2-3\mu/2 .                 \tag{14}
\]

There is a second use of the same \(r\). In the archimedean upper bound for \(U(E_1)\) the term involving the denominator of \(S\) gains \(r\), by the rational value there. The other term gains the price of \(R\), which is \(\gg N\). Since the entire upper bound before these gains has logarithm \(o(N)\), the smaller gain must be \(r\) by integrality and nonvanishing. The nonzero integer \(Q(E_1)\) has logarithm at least \(w+y\). Hence
\[
             (L_0-1)w-iy\le \xi\le J,\qquad
             J+r<B+e(H-w-y).                                    \tag{15}
\]

Substitute (11), (12), (6) and (15) in (14). Using \(A=(a+1/2)w-c-eH,\ a=e+l\) gives
\[
                  (2e-5/2+3i)w+2J-2d_1+2ey < 3B .
\]
By (1), (15), \(e\ge i\) and \(B<L_0w\) we obtain
\[
                         2e-9/2+3i-2j < L_0 .
\]
Since \(i+j=1,\ L_0\le l\le e-2,\ e\ge4\), this leaves only \(e=4,\ l=L_0=2,\ i=0,\ j=1\). But \(m=2,\ R_0\le2,\ d'\ge2v-t,\ e(H-v)\ge t\) would give \(w<B\le v/2\) by (8), whereas \(v\le H<2w\). The [scalar comparisons and final integer step](Dec30IXConeScalar.lean) verify this contradiction.

## Verification scope

The linked Lean modules prove the stated finite polynomial and inequality tests. They do not formalize the two levels of reduction, the transport of the interpolation laws, the derivation of the finite inputs, or the assembly of the claim. This argument still requires the stated price, order, and single-intervening-power hypotheses. It does not conclude the centered-row theorem or the existence of integer solutions.
