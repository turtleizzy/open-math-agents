# Review of the fixed-level analytic arguments, 26 December

I read the eleven Dec26Analytic papers and the nine accompanying Lean files listed below. I found a sign correction, several qualifications about scope, and no counterexample to their main counting assertions under the named hypotheses. Sections 1–3 give new bounds and criteria for the exact integer square test. Section 4 improves the classical bound with one coordinate restricted. None proves that every admissible level contains a square row.

## 1. A smaller exact list with a sharp counting bound

Take a fixed noncube integer \(n\). Retain all the ordinary integer rows
\[
 d\ne0,\quad v\ge0,\qquad
 3dv=4(n-x^3)-d^3,\qquad v\equiv d^2\pmod4
\]
subject to one extra condition
\[
                    x^2\le v \quad\text{or}\quad |x|^3\le |n|.                 \tag{1}
\]
Replace a retained zero by 1 after applying the tests. Write \(a\) for the resulting positive value, counted once per row \((x,d)\), and \(h(a)\) for its positive squarefree kernel. Screening by (1) uses only integer arithmetic. It does not involve \(h(a)\).

A represented level has a square on this list. Order the three coordinates as \(y\le x\le z\) and put \(d=y+z,\ v=(y-z)^2\). When the extreme coordinates have opposite signs, \(|x|\le z-y\). When all have the same weak sign, \(|x|^3\le|n|\). The converse is the ordinary integer reconstruction, with the original \(v=0\) used for a replaced zero. Cubes can be handled separately by the axis rule \(n=x^3\). The equivalence including the axis case is proved in [Dec26ARPrunedList.lean, detected_iff](Dec26ARPrunedList.lean).

For this multiset we have the sharp order of magnitude
\[
                M_n(T)=\#\{\text{rows with }a\le T\}\asymp_n \sqrt T.         \tag{2}
\]
Indeed, (1) gives \(|x|\ll_n\sqrt T\). Since \(d^2+3v\ge d^2\), the equation gives \(|d|\ll_n\sqrt T\), then \(|x|\ll_n(T|d|)^{1/3}\). The row congruence forces \(x^3\equiv n\bmod |d|\). To see this even at two, \(d^2+3v\equiv0\bmod4\), so one can divide the *other factor* by four. Put \(\rho(D)=\#\{r\bmod D:r^3\equiv n\bmod D\}\). At fixed signed \(d\) there are at most
\[
            O_n\big(\rho(|d|)(1+T^{1/3}|d|^{-2/3})\big)
\]
rows since \(v\) is determined by \(x,d\).

Here \(\sum_{D\le U}\rho(D)\ll_n U\), including nonsquarefree \(D\). Outside \(3n\), \(\rho(p^e)=\rho(p)\) for \(e\ge1\), bounded by the number of ideals of norm \(p^e\) in \(\mathbb Q(\sqrt[3]n)\) by taking powers of degree-one primes. Multiply and use the ordinary fixed-field linear ideal count. For \(p\mid3n\) the root count is bounded uniformly in \(e\) by the elementary lifting calculation at [IntegralCoordinateScarcity, line 53](Dec26AnalyticIntegralCoordinateScarcity.md#L53). Thus summing the bad-prime part costs the finite product \(\prod_{p\mid3n}\sum_{e\ge0}\rho(p^e)p^{-e}\). Partial summation gives the upper bound in (2).

For the reverse bound use the squarefree \(H/50\le d\le H/40\) and \(-H/4\le x\le-H/8\) of [SignedMargin, lines 39–41](Dec26AnalyticSignedMargin.md#L39-L41). The degree-one ideal argument there gives \(\gg_n H\) rows. Uniformly for large \(H\),
\[
  H^2/16 < v \le 4H^2
\]
since the lower coefficient \((4/8^3-1/40^3)/(3/40)\) exceeds \(1/16\). All rows pass (1). Take \(H=\lfloor\sqrt T/2\rfloor\). This establishes (2) for every sufficiently large \(T\). It concerns rows with multiplicity. The same upper bound holds on deleting duplicates.

In particular \(\sum_{a>U}1/a\ll_n U^{-1/2}\) by dyadic summation over these rows. Without a growth relation between the prime and integer cutoffs, the statistic
\[
                     S_T(p)=\sum_{a\le T}\frac{(a/p)}a
\]
therefore has the independent-sign limit of [PrimeSigns](Dec26AnalyticPrimeSigns.md), with the new multiplicities. This holds for every \(T,P\to\infty\) independently, on primes \(P/2<p\le P\) in any fixed Frobenius class of a compositum \(K\) of splitting fields of integral pure cubics. Truncate at fixed \(U\), use Chebotarev on the finitely many signs, then use the uniform tail. The intersection of \(K\) with any positive multiquadratic field is trivial since \(K(\omega)/\mathbb Q(\omega)\) has odd degree. Absolute convergence even gives convergence of every fixed moment. The same proof works for the original height cutoffs after adding (1), since every fixed finite collection of rows is eventually included.

## 2. An unconditional signed test using universal nonnegative prime weights

Write \(\mathbb E_P\) for the uniform probability on the preceding dyadic primes, either unrestricted or in one of those fixed classes. Choose an integer \(J\to\infty\) with \(J\le(\log P)^{1/4}\). Independently of the target and of the rows set
\[
                w_J(p)=1-\frac1J\sum_{j=1}^J(j/p)\in[0,2].
\]
Define the two nonnegative masses
\[
       A_T=\sum_{\substack{a\le T\\ a\text{ square}}}a^{-1},\qquad
       B_T=\sum_{a\le T}\frac1{a\sqrt{h(a)}} .
\]
Then uniformly in the row cutoff \(T\),
\[
           \mathbb E_P[w_J(p)S_T(p)]
                     =A_T-J^{-1/2} B_T+O_{n,K}(J^{-1}).                     \tag{3}
\]
Only the left side needs to be evaluated. In particular no squareclass computation enters the statistic. This differs from the literal unweighted list in [SignedMargin](Dec26AnalyticSignedMargin.md). Formula (3) uses (1), reciprocal weights, and no Riemann hypothesis.

For a positive integer \(b\le J^5\), the prime average of \((b/p)\) equals \(1_{b\text{ square}}+O_K(J^{-2})\). For a nonsquare apply [Lagarias–Odlyzko, Theorems 1.3 and 1.4, equations (1.6)–(1.8)](https://aareyanmanzoor.github.io/assets/articles/lagarias-odlyzko.pdf#page=5) to \(L=K(\sqrt b)\) at \(P/2,P\). The Galois group is a direct product and the two sign classes have equal main terms. If \(m=[K:\mathbb Q]\) then \([L:\mathbb Q]=2m\) and the discriminant satisfies
\[
            |\Delta_L|\le|\Delta_K|^2(4b)^m
\]
by the order generated by the two integral bases. The range in (1.6) holds. Stark's bound in (1.8) gives \(1-\beta_0\gg_K J^{-5/2}\) for a possible exceptional zero, hence \((1-\beta_0)\log P\gg_K (\log P)^{3/8}\). Both errors after normalization are smaller than every fixed inverse power of \(\log P\). For squares all the tested primes exceed \(b\). On unrestricted primes alone, [Siegel–Walfisz](https://www.ms.uky.edu/~xsh228/MA761_FA18/riemann-zeta.pdf#page=34) alternatively permits \(J=\lfloor\log P\rfloor\) with an ineffective constant.

Truncate at \(a\le J^4\). All products \(ja\) lie in the range just proved. The number of \(j\le J\) for which \(ja\) is square is exactly \(\lfloor\sqrt{J/h(a)}\rfloor\), whose rounding costs at most \(1/J\) in the prime mean. Multiply by \(1/a\) and sum. By (2) the sum of these weights is bounded and the discarded tail costs \(O_n(J^{-2})\). This proves (3).

For large \(T\), \(B_T\gg(1+|n|)^{-1}\) with an absolute implied constant. By simultaneous negation take \(n>0\). Use \(d=1\) and the largest \(x\equiv n-1\bmod3\) strictly below \(\sqrt[3]n\). Then \(a=(4(n-x^3)-1)/3\) is positive, \(1\bmod4\), and \(O((1+n)^{2/3})\). If \(x\ge0\) the second branch of (1) holds, and for \(x<0\) we have \(a\ge x^2\). This row contributes at least \(a^{-3/2}\).

Thus, along **every** sequence \(T,P,J\to\infty\) as above, the rescaled mean \(\sqrt J\,\mathbb E_P[w_JS_T]\) tends to \(-B_\infty<0\) if \(n\) has no integral representation, and to \(+\infty\) if it has one. A lower estimate \(-o(J^{-1/2})\) for the original mean along even one such sequence suffices. Proving that estimate for every admissible target remains the substantive missing step.

## 3. Uniform multiplicity bounds and a signed test on the original rows

The [literal list](Dec26AnalyticUnweightedPrimeTest.md#L17-L25) at height \(H\) has \(\asymp_n H\) rows including all repetitions, before imposing (1) or identifying squareclasses. The lower bound was already proved in [SignedMargin](Dec26AnalyticSignedMargin.md). For the upper bound use the proof of (2) with \(T=4H^2\), since \(|x|\le H\) is already given.

Let \(m_h\) count its rows with kernel \(h\), including the replaced zeros in \(m_1\). For every positive squarefree \(h\le4H^2\),
\[
 m_h\ll_{n,\epsilon} H^\epsilon
             \left(H^{9/10}h^{-1/5}+H^{4/5}h^{-2/15}\right).                 \tag{4}
\]
I supply the uniformity argument because applying a fixed-form theorem with an \(h\)-dependent implicit constant would not establish (4).

### The conic covering

Except for a replaced zero, write \(v=hu^2,\ u>0\). For a replaced zero take \(h=1,\ u=0\). A necessary equation is
\[
             F_h(x,d,u)=4x^3+d^3+3hdu^2=4n .
\]
On a dyadic shell \(B/2<\max(|x|,|d|,\sqrt h|u|)\le B\) we have \(h\le B^2\) for \(B\ge1\). Work with the fixed smooth real cubic \(F_1\) on \((x,d,\sqrt h\,u)\). Use [Heath-Brown, §§2–3, especially the determinant bound just before Proposition 2](https://arxiv.org/pdf/0806.4330#page=7). The real part of that proof only needs bounded normalized coordinates in a patch. In the chart dividing by a largest coordinate, \(O_n(M)\) patches of side \(O(1/M)\) suffice. In any such patch the determinant of the six quadratic monomials on six rows has absolute value
\[
                    \ll_n B^{12}M^{-15}+B^9M^{-10}.
\]
Indeed the transverse variable is \(O_n(B^{-3})\) and the tangential variable is \(O(M^{-1})\). When \(M^{-3}\gg_n B^{-3}\) with sufficiently large implied constant, the six largest Taylor monomial sizes are \(1,M^{-1},M^{-2},M^{-3},M^{-4}\) and the larger of \(M^{-5},O_n(B^{-3})\), in some order. This is the real determinant estimate with its row denominators restored.

The determinant belongs to \(h^2\mathbb Z\), because the columns containing \(u\) are rescaled by \(\sqrt h,\sqrt h,h\). Take \(M\) rounded up from
\[
       C_n\left(B^{9/10}h^{-1/5}+B^{4/5}h^{-2/15}\right)
\]
with \(C_n\) sufficiently large. For large \(B\) the range conditions hold uniformly and the determinant is smaller than \(h^2\). Thus the original integer vectors of the patch lie on a nonzero integral projective conic with coefficients \(O(B^{12})\) by minors. Bounded initial shells cost \(O_n(1)\). Sum the geometric bounds over shells after the following per-conic estimate.

### Why each conic costs only \(O_{n,\epsilon}(B^\epsilon)\)

First rule out the exceptional intersections. The smooth plane cubic \(F_h=0\) has a rational flex \(O=[0:0:1]\) with tangent \(d=0\). On \(d=1\) its equation is \(3hu^2=-4x^3-1\), so it has no rational point of order two for origin \(O\). The involution \(u\mapsto-u\) is negation and \(-1/4\) has no rational cube root. If a geometrically irreducible rational conic met this cubic at only one geometric point, the divisor of intersection would be \(6P\) with \(P\) rational. Since the hyperplane class is \(3O\), we would have \(6(P-O)=0\) on the elliptic curve, hence \(3(P-O)=0\). Then \(P\) is a flex, and twice its tangent cuts out the same divisor. The two quadratic forms must be proportional because their ratio on the projective cubic is constant and no nonzero quadratic vanishes on it. This contradicts irreducibility.

A rational line meeting the cubic at only one point must be a flex tangent. The Hessian determinant is a nonzero scalar times \(hx(d^2-hu^2)\). For nonsquare \(h\) the only rational flex is \(O\), whose tangent forces \(4n=4x^3\). For \(h=1\) the change to \(x,(d+u)/2,(d-u)/2\) gives the ordinary diagonal cubic. Its rational flex tangents cancel two summands. Each case would make \(n\) a rational cube, impossible. A reducible conic is treated line by line. Two conjugate nonrational lines have rational points only at their intersection, one projective point and hence at most one scaling on this level.

For clarity the remaining uniform estimate can be obtained without a bound for rational points on varying elliptic curves. A line or smooth conic with points in the patch admits a parametrization by homogeneous integral forms \(f_i(s,t)\) of degree one or two with no common projective zero and coefficients bounded by \(B^{O(1)}\). A rational line with at least two relevant directions is spanned by their small integral representatives. For a smooth conic \(Q\), project from one of the counted vectors \(P\). Take a complementary coordinate plane and a variable vector \(V\) in it with two coordinates \(s,t\). Use
\[
                    Q(V)P-\big(Q(P+V)-Q(P)-Q(V)\big)V .
\]
A common zero would put a whole line on \(Q\). Apart from \(P\), each counted direction corresponds to primitive \(s,t\) of size \(O(B^2)\) by taking minors with \(P\).

Write an integral vector as \((\lambda/\nu)f(s,t)\) in lowest terms. The denominator \(\nu\) divides a single nonzero integer of size \(B^{O(1)}\) by the binary resultant of two coprime linear combinations of the \(f_i\). Choose one nonzero form and a second combination avoiding its at most two root hyperplanes, using coefficients in \(\{0,1,2\}\). The resultant divisibility follows by applying the homogeneous Bézout identities and \(\gcd(s,t)=1\). Also \(\lambda^3\mid4n\). There are \(O_{n,\epsilon}(B^\epsilon)\) choices, with arbitrarily small exponent.

For each choice the binary form \(G=F_h(f_1,f_2,f_3)\) takes a fixed nonzero integer value of polynomial size. It has at least two distinct geometric roots by the preceding exclusions. In its splitting field of degree at most \(6!\), factor \(cG\) into integral linear forms for a nonzero integer \(c\), with \(c\) and all conjugate coefficients bounded by \(B^{O(1)}\). This follows by dehomogenizing and multiplying each root by the leading coefficient, treating a root at infinity separately. The values of two nonproportional factors determine \((s,t)\). Their principal ideals divide the ideal of \(cG(s,t)\), giving \(B^{o(1)}\) choices by the divisor bound in bounded degree. For a given ideal the possible values differ by units of logarithmic height \(O(\log B)\), using the integral norm for lower bounds on conjugate magnitudes. Their number is \((1+\log B)^{O(1)}\) uniformly, by packing the logarithmic embeddings. Non-torsion units of bounded degree have height bounded away from zero by Northcott, and the number of roots of unity in bounded degree is bounded. This proves the estimate. This elementary ideal argument is also used in [Global63Uniform, genus zero with at least two poles](Dec26Global63Uniform.md#genus-zero-with-at-least-two-poles). No December conjecture input is needed for it.

### Consequences

For \(U=H^{1/8}\), (4) gives
\[
 \sum_h m_h^2\ll_{n,\epsilon}H^{15/8+\epsilon},
 \qquad \sum_h m_h/\sqrt h\ll_{n,\epsilon} H^{15/16+\epsilon}.              \tag{5}
\]
For \(h\le U\), sum the squares of (4), respectively (4) divided by \(\sqrt h\). The leading terms are \(H^{9/5}U^{3/5}\) and \(H^{9/10}U^{3/10}\) apart from arbitrarily small powers. For \(h>U\) the maximum multiplicity is \(O_{n,\epsilon}(H^{7/8+\epsilon})\) and the total multiplicity is \(O_n(H)\). In particular there are \(\gg_{n,\epsilon}H^{1/8-\epsilon}\) distinct nonsquare kernels by Cauchy–Schwarz and \(m_1=o_n(H)\).

Put \(T=4H^2\), \(R_H=m_1\), and \(S_H^{\rm all}(p)=\sum_{\rm rows}(a/p)\), with the original multiplicities and no reciprocal weights. Use \(w_T\) from §2. Then
\[
 \mathbb E_P[w_T S_H^{\rm all}]
    =R_H-e_H+o_n(1/H),\qquad
 e_H=\frac1T\sum_{h\le T}m_h\left\lfloor\sqrt{T/h}\right\rfloor ,
 \quad H^{-1}\ll_n e_H\ll_{n,\epsilon}H^{-1/16+\epsilon}.                   \tag{6}
\]
The lower bound uses that every floor is at least one and there are \(\gg_n H\) rows. The upper bound follows from (5). The prime average has the following variants.

* On the uniform dyadic primes of §2, \(\log P\ge T^4\) suffices unconditionally by the same product estimate with arbitrarily large logarithmic saving. The error constant may depend on \(K\).
* On those uniform primes, finite-order Hecke GRH suffices for \(P=H^{4+\delta}\), any fixed \(\delta>0\), for the completely split class in the cubic splitting field or for unrestricted primes. Use the character estimate in [FullRowFluctuations, line 38](Dec26AnalyticFullRowFluctuations.md#L38). The error is \(O_{n,\delta}(HP^{-1/2}\log^C H)=o(1/H)\) since the inner \(j\)-sum is normalized.
* Under the positive probability weights of [PrimeCalibration](Dec26AnalyticPrimeCalibration.md), applied with \(N=T^2\), equality in (6) holds **with zero error** on the prescribed polynomial-size inert primes. Every product \(ja\) is at most \(T^2\).

Thus a lower estimate \(-o(1/H)\) along any unbounded sequence suffices on the original integer list with these prime weights. On represented levels the mean differs from the literal square count by a quantity tending to zero. The weighting creates the negative term explicitly. It gives no proof of the required lower estimate.

## 4. The one-coordinate estimate with no December inputs

For every fixed noncube \(n\) the \(18/19+\epsilon\) in [IntegralCoordinateScarcity, lines 3–8](Dec26AnalyticIntegralCoordinateScarcity.md#L3-L8) may be replaced by \(9/10+\epsilon\). In particular
\[
 \#\{(x,y,z)\in\mathbb Z^3:x^3+y^3+z^3=n,\ |z|\le Y\}
                         \ll_{n,\epsilon}Y^{9/10+\epsilon}.
\]
This uses classical results only. The much stronger exponents in [Global63Mahler](Dec26Global63Mahler.md) use additional external hypotheses.

Since \(x+y\ne0\), we have \(x^2,y^2\le2|n-z^3|\), so the full height is at most \(O_n(Y^{3/2})\). Up to height \(8Y\) apply [Heath-Brown, Theorem 1](https://arxiv.org/pdf/0806.4330#page=2) directly. For a larger dyadic shell \(B/2<\max(|x|,|y|,|z|)\le B\), assume after exchanging companions that \(|x|\) realizes the maximum. Write \(s=y/x,\ t=z/x\). Then
\[
               |t|\le2Y/B<1/4,\qquad 1+s^3+t^3=n/x^3.
\]
For large \(Y\), \(s\) stays bounded away from zero. The admissible region is within \(O_n(B^{-3})\) of a graph \(s=-(1+t^3)^{1/3}\) of bounded slope. With \(M=C_nB^{9/10}\), only \(O_n(1+YM/B)\) of the patches of side comparable to \(1/M\) in [Heath-Brown, §§2–3](https://arxiv.org/pdf/0806.4330#page=7) can occur. Each gives the same conic as there. Each conic costs \(O_{n,\epsilon}(B^\epsilon)\) by §3 above at \(h=1\), since \(x,y+z,y-z\) is an invertible rational linear change of variables with bounded coefficients. Thus the sum over these shells is
\[
                \ll_{n,\epsilon}\sum_B B^\epsilon(1+YB^{-1/10})
                  \ll_{n,\epsilon}Y^{9/10+\epsilon}
\]
on taking the intermediate exponent less than \(1/10\). No large-companion sieve is required. The original larger-sieve argument also gives its stated exponent. Its choices give \(Y^{1/2}(Y^{17/19})^{1/2}=Y^{18/19}\) before arbitrarily small losses.

## 5. Paper-by-paper checks and corrections

Line references are for the versions reviewed on 26 December. The external scope statements for [family 384](https://github.com/openai/math/blob/main/lean/docs/384.md) and [family 386](https://github.com/openai/math/blob/main/lean/docs/386.md) include the finite-order Hecke zero statement and the elliptic rank, elliptic RH and finiteness assertions used here. I checked the stated scope, without independently replaying those developments. All uses in these notes are external.

* [NormAlmostPrimeCoordinates, lines 3 and 65](Dec26AnalyticNormAlmostPrimeCoordinates.md#L65) needs a sign correction if “residual” means \(n-z^3\). Write \(m=sn\) as an integer selected by its residue, and \(M'=Z^3+m=|n-z^3|\). It is \(M'\) and its **positive** cube-free part that are \(7\bmod9\) for \(9\nmid n\). For instance \(n=3\) forces \(s=-1\), \(m=-3\), \(Z\equiv1\bmod3\), hence \(n-z^3\equiv2\bmod9\). The rank argument survives because simultaneous negation identifies the two signed curves. I recomputed the seven rows at lines 41–47. In order of \(m=0,\dots,6\bmod7\), the pairs \((M,Z^3+m)\bmod7\) are \((1,1),(2,0),(2,1),(2,2),(5,5),(5,6),(5,0)\). The zero cases lift smoothly as claimed. The [quadratic almost-prime paper, Theorem 1 and §§2.1–2.3](https://lemkeoliver.github.io/papers/04-Quadratic.pdf) uses squarefree \(P_2\). The quantitative lower bound uses the weighted proof as stated in the note.
* [EveryNormAlmostPrime, lines 46–56](Dec26AnalyticEveryNormAlmostPrime.md#L46-L56) is consistent about the size of \(p_0\). Complete splitting in the field containing \(\omega\) and \(p_0>7\) force \(p_0\ge13\), as needed in line 52. The exponent \(a\) in \(p_0^a\) should be distinguished from the seed coefficient. The displayed real seed relation follows on writing \(4C_h=(2h+r)^2+3r^2\). The choice with \(F(T)<0\) gives the real root needed for conjugation. At the denominator prime the valuations \((-3t,-6t)\) of the two polynomial values cancel the cubed denominator valuations exactly. At the selected inert prime the rational and nonrational residues prevent further cancellation. At line 78 the sign is correct for the **absolute** residual by [Kezuka, Proposition 4.1](https://arxiv.org/pdf/2110.05521#page=13) and [isogeny parity, Theorems 1.3–1.4](https://arxiv.org/pdf/1207.0431#page=2). Neither this nor the preceding construction shows even one required integral abscissa.
* [DyadicNormObstruction, lines 3, 45, 55–71](Dec26AnalyticDyadicNormObstruction.md) uses the correct direction of [Gauss's criterion, Berndt–Evans after (3.3)](https://math.ucsd.edu/~revans/GaussJacobi1979.pdf#page=10). For distinct prime parameters \(e_1<e_2\) test valuations modulo three after removing \(U^3\). The polynomial-prime argument works for a non-Galois cubic extension too, since a monic degree-one factor over the residue field yields residue degree one upstairs and its monic generator has norm the given monic polynomial. For line 61 specify that \(X\) bounds the original integer parameter. If it bounds the *index* on a progression the implied constant can depend on the progression, as the sieve omits its prime divisors. Line 65 uses the hard classes \(n\equiv3,6\bmod9\), giving \(v_3(n)=1\). Density \(2/18\) and three roots yield sieve dimension \(1/3\), with one additional dimension for prime inputs. Pole assertions alone allow empty rational slices.
* [EllipticBias, lines 25–36](Dec26AnalyticEllipticBias.md#L25-L36) gives \(S_p=-a_p\), so the positive coefficient has the correct sign by [Corollary 4.4](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/euler-products-at-the-centre-and-applications-to-chebyshevs-bias/1DA1AFD9BE7EBCF9D5B49FE792E55E81). The exceptional set has finite logarithmic measure in the **real cutoff**, not a bound on the number of exceptional primes. Line 36 should explicitly restrict the linked statistic to \(d=1\). The unrestricted list at the example \(n=-79806\) has positive limiting mean since the displayed triple exists. On the plane only, \(v\asymp |t|^3\) for large negative \(t\), so reciprocal weights are summable and the zero mean also follows directly by truncation.
* [PrimeCalibration, lines 18–34](Dec26AnalyticPrimeCalibration.md#L18-L34) and [UnweightedPrimeTest, lines 29–45](Dec26AnalyticUnweightedPrimeTest.md#L29-L45) use the correct whole-sum exceptional factor following [Montgomery–Vaughan (4.2)](https://matwbn.icm.edu.pl/ksiazki/aa/aa27/aa27126.pdf#page=3). Translating characters by any fixed character is injective after passing to primitive associates. In the first argument the two exceptional cells have mass \(\gg X\Delta\), so the correction is justified. The latter test is unweighted **in distinct squareclasses** and log-weighted in primes. The limsup handles possible exceptional scales, and its favorable subsequence is independent of \(n\). Neither argument estimates the needed lower bound at one prescribed level.
* [PrimeSigns, line 32](Dec26AnalyticPrimeSigns.md#L32) can avoid ambiguity by saying “the sum of absolute **log-weighted** means is bounded” at the first occurrence. Comparison of the nonnegative square with the log-weighted square is valid. For the unweighted absolute means separately, use the maximum over subintervals in Montgomery–Vaughan (4.2) and partial summation. For intermediate \(K\), [the quadratic large sieve in its odd squarefree form](https://arxiv.org/pdf/2505.09637#page=3) applies after separating the factor 2. The large-\(K\) step is the [multiplicative large sieve, §16.2](https://kskedlaya.org/ant/chap-largesieve2.html). At line 50 a direct improvement is \(\mathbb E|W|\ge|\mathbb E(W\epsilon_{h(v_0)})|\ge1/v_0\) by orthogonality, including \(h(v_0)=1\). Since the mean is nonnegative, the positive part has expectation at least \(1/(2v_0)\), and so does the negative part in the unrepresented case. Removing values at most \(1/(4v_0)\) and using the absolute second-moment bound gives sign threshold \(\gg(1+|n|)^{-2/3}\) and proportion \(\gg(1+|n|)^{-4/3}\) under the paper's original assumptions. At line 52 the [Lean formula](SplitPrimeFourierCounts.lean#L10-L12) **assumes** the spectral identity. The cubic Gauss sum relation and its size come for example from [Berndt–Evans, Theorems 3.4 and 3.6](https://math.ucsd.edu/~revans/GaussJacobi1979.pdf#page=10), applied also after multiplying the additive frequency by a unit, which permutes the three periods.
* [SignedMargin, lines 15–35 and 58–68](Dec26AnalyticSignedMargin.md) has the correct factor of two in the explicit formula for a real character, as in [Cohen, Theorem 7.8](https://journees-louis-antoine.univ-rennes1.fr/Documents/NotesCohen.pdf#page=54). The doubled prime-square term contributes \(L/2+o(L)\). Over the splitting field the terms of norm \(p^2\) contribute proportion \((1+3)/6\) after division by the degree, so the coefficient after undoubling is \(1/6\). At line 58 “survives on precisely the primes” should mean restriction to this set. No exclusion of other sets follows. The signs of the individual nonsquares depend on the indicated GRH input.
* [FullRowFluctuations, lines 20–44](Dec26AnalyticFullRowFluctuations.md#L20-L44) is consistent. The worst coefficient for the upper bound on \(v/H^2\) in the mod-five construction is at most \(1000/(3\cdot216)<4\) up to \(o(1)\). The fourth-moment absolute error \(H^{4+o(1)}P^{-1/2}=o(H^2)\) suffices since the independent second moment is \(\gg_n H\). The two events concern separate prime sets. The fixed-\(H\) argument takes the cutoff to infinity first. Its natural density alone supplies no height-uniform rate.
* [SmoothConductor, lines 33–79](Dec26AnalyticSmoothConductor.md#L33-L79) bounds complete blocks after summing all numerators within each block. The periodic shifts, averaged collision hyperplanes and CRT completion are compatible with \(2^k\le(\log\log B)^{1/20}\). At line 62 a nonconstant term selects disjoint simple roots at good parameters, so [the quadratic Weil estimate, Theorem A.39](https://page.mi.fu-berlin.de/szabo/PDF/notes.pdf#page=178) applies. Equivalently use Hasse–Weil for the smooth projective model of the corresponding squarefree hyperelliptic curve, allowing at most two points at infinity. The combinatorial cost in line 77 is smaller than the saving in line 71. The Boolean obstruction applies to nonnegative masks on the full independent cube. This gives no bound on the outstanding large-conductor signed sum.
* [IntegralCoordinateScarcity](Dec26AnalyticIntegralCoordinateScarcity.md) is discussed in §4. Its density conclusion on the prime families follows from either exponent, since \(Y^{9/10+\epsilon}=o(Y/\log Y)\) for small enough \(\epsilon\).

## 6. What the Lean files certify

I reviewed the following theorem statements and proof dependencies. I rebuilt the unrestricted list and the new pruning proof locally. The other original modules had already been compiled by the project.

| File | Exact scope |
|---|---|
| [FullList](Dec26AnalyticFullList.lean#L10-L35) | Integer reconstruction and its converse for any integer \(d\), given the square congruence and equation. |
| [SquareReturn](Dec26AnalyticSquareReturn.lean#L13-L39) | The scaled discriminant square suffices for odd \(d\) with \(3d\) squarefree. The extra hypotheses matter. |
| [MaskBarrier](Dec26AnalyticMaskBarrier.lean#L47-L65) | Origin inversion and the support bound for rational nonnegative Walsh masks on a finite Boolean cube. |
| [NormCoordinateLocal](Dec26AnalyticNormCoordinateLocal.lean#L9-L46) | Existence modulo seven, dyadic identities, the elementary square on a progression and companion size inequalities. The analytic prime counts and CRT constructions are paper proofs. |
| [VariableNormSeed](Dec26AnalyticVariableNormSeed.lean#L12-L40) | The generalized polynomial identity, real zero mark under the two displayed relations and the selector value. No Chebotarev or sieve theorem is invoked in this file. |
| [DyadicThirty](Dec26AnalyticDyadicThirty.lean#L9-L74) | Polynomial identity, residues, Bézout exclusion and even reduced denominators for any rational companions on the level-30 family. |
| [EisensteinObstruction](Dec26AnalyticEisensteinObstruction.lean#L14-L83) | Trace identities, rotated-cube exclusion for arbitrary denominators, and an integral slice identity. |
| [InertSlice](Dec26AnalyticInertSlice.lean#L99-L127) | Integer exclusion on the specified plane and the unrestricted example at \(-79806\). Extension to all rational points integral at two uses the fractional-ideal paper argument. |
| [CyclicAudit](Dec26AnalyticCyclicAudit.lean#L24-L67) | Cleared identities versus rational functions, the equivalence under lifted irreducibility and a cubed leading coefficient, and rational specializations. The single denominator valid at every rational argument comes from [normalize_section](Dec26CyclicSpecialization.lean#L23-L42). |
| [ARPrunedList](Dec26ARPrunedList.lean) | The new integer-only restriction (1) preserves existence of a square witness, with a separate axis case. |

For the new file the pinned Lean 4.33.1 run printed only `propext`, `Classical.choice`, `Quot.sound` for both `middle_small` and `detected_iff`. To reproduce, run `bash check_research_corpus.sh Dec26ARPrunedList` from this directory in the project environment. This command passed and audited 15 declarations across the two modules. The analytic estimates (2)–(6), the conic argument, and the one-coordinate improvement remain paper deductions. The all-admissible sufficiency direction of the three-cubes conjecture remains unproved.
