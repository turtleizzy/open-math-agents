# A superlinear denominator bound and a review of the local image arguments

For every fixed \(0<\epsilon\le 1/100\) put
\[
 \sigma=\epsilon/10,\qquad \delta=2/27-\epsilon .
\]
Among cubefree integers \(X\le D\le 2X\) prime to 3 with a prime factor \(p\ge X^{1-\sigma}\), at most
\[
                    O_\epsilon(X^{1-\sigma/2})                         \tag{1}
\]
admit a rational pair \(x^3+y^3=D\) of common denominator \(d\le X^{1+\delta}\). The estimate concerns all pairs and uses no rank input. In particular the prime need not be in any specified progression. The same proof works if **each positive divisor** of \(D\) is either \(\le 2X^\sigma\) or \(\ge X^{1-\sigma}\).

Consequently in [PowerSaving](Dec26PowerSaving.md), with its original simultaneous prime restrictions, the same lower count of coordinates up to a constant factor, and a possibly smaller positive saving on the exceptional levels, one can insist that **every** pair on each retained slice satisfies
\[
                            d>X^{29/27-\epsilon}.                       \tag{2}
\]
This also strengthens the second row of (4) of [LeastHeight](Dec26Image63LeastHeight.md), keeping the stronger logarithmic count there. Existence of rational pairs in these conclusions inherits exactly the original rank inputs. The lower bound rules out integral pairs on the chosen slices. It says nothing about other coordinates and supplies no proof of sufficiency for the integer conjecture.

The proof of (1) on paper follows. The referee notes check the three source notes, improve one of the two-place constants and give an obstruction to extending that argument just by combining more of the same averages.

## Separating the denominator

Choose \(x=a/d,\ y=b/d\) in lowest terms. Equality of the reduced denominators follows from \(x^3=D-y^3\), and cubefreeness gives \((a,b)=1\). Put \(v=a-b\) and \(Q=a^2-ab+b^2\). Use the following two normalizations, with \(\omega^2+\omega+1=0\) and \(C\) an Eisenstein integer. Write \(L\) for a linear functional on its two coefficients in the basis \(1,\omega\).

| Condition | \(s\) | \(M\) | \(t\) | \(C\) | \(L(r,l)\) | \(c\) |
|---|---|---|---|---|---|---|
| \(3\nmid a+b\) | \(a+b\) | \(Q\) | \(d\) | \(a+b\omega\) | \(r+l\) | 1 |
| \(3\mid a+b\) | \((a+b)/9\) | \(Q/3\) | \(d/3\) | \(a-3s+3s\omega\) | \(l\) | 3 |

Indeed in the second case \(v_3(Q)=1\), so \(3\mid d\) and \(9\mid a+b\). In both rows \(s,M\) are coprime positive integers, \(3\nmid M,\ sM=Dt^3,\ N(C)=M,\ L(C)=cs\). Coprimality follows from \(Q=(a+b)^2-3ab\). Thus for some positive integers \(j,k,u,w\),
\[
       D=jk,\qquad s=ju^3,\qquad M=kw^3,\qquad t=uw .
\]
Every prime of \(D\) occurs on just one side. Also \((s,w)=1,\ (v,s)\le2\), and
\[
       c_1v^2+c_2s^2=4kw^3,\qquad (c_1,c_2)=(3,1)\text{ or }(1,27).       \tag{3}
\]
Group \(j,u,w\) in dyadic blocks of lower endpoints \(J,U,W\). Then
\[
 UW\le X^{1+\delta},\qquad U\ll X^{1/6}W^{1/2}J^{-1/2},\qquad
 |v|\ll (X/J)^{1/2} W^{3/2}.                                             \tag{4}
\]
All parameters are polynomially bounded. We allow a factor \(X^\nu\) in estimates below for any fixed \(\nu>0\), with a constant depending on it. We choose \(\nu\) sufficiently small at the end.

We will also use the factorization \(C=A B^3\) with \(N(A)=k,\ N(B)=w\). In fact \(C\) is primitive in both rows since a common prime divisor in its coefficients would divide both \(a,b\). Hence \(C,\bar C\) are coprime as Eisenstein integers, using \(3\nmid M\). Every rational prime dividing \(M\) splits, only one factor over each occurs in \(C\), and unique factorization gives the assertion, putting the unit into \(A\). The coefficient vectors of \(A,B,B^3\) are primitive. Their lengths for \(A,B\) are comparable to \(\sqrt{X/J},\sqrt W\), respectively.

## Large \(j\)

If \(j\ge X^{1-\sigma}\) then \(A\) has \(O(X^\sigma)\) possibilities. For fixed \(A\), the primitive directions of \(B\) are separated on the circle by \(\gg 1/W\) unless identical, by the determinant of the two vectors. Each direction determines at most one primitive vector. The allowed arcs have total length
\[
                \ll \min(1,X U^3/W^{3/2}).
\]
Indeed in complex polar coordinates \(L(A B^3)\) is a fixed nonzero constant times \(|A|\,|B|^3\) times a cosine of triple angle plus a phase. The linear change from coefficient vectors to the complex plane distorts angles by bounded factors. There are \(O(1)\) arcs. Given \(A,B\), there are at most \(O_\nu(X^\nu)\) possibilities for \(u\) from \(u^3\mid L(C)\ne0\), and \(j\) is then fixed. The block therefore contributes
\[
             \ll_\nu X^{\sigma+\nu}(1+X U^3/\sqrt W).
\]
By (4), \(U\ll X^{-1/3+\sigma/2}\sqrt W\) and \(U^3\ll X^{1/3+\delta+\sigma}\). The exponent of the second term is at most
\[
                 8/9+2\delta/3+13\sigma/6+\nu<1-\sigma+\nu .
\]

## Two counts for small \(j\)

Assume \(j\le 2X^\sigma\). For any \(w\) there are \(O_\nu(X^\nu)\) roots \(\rho\) of \(c_1\rho^2+c_2=0\bmod w^3\), by CRT since \(3\nmid w\) and the coefficients are 2-adic units. For one of them
\[
 v=\rho s-mw^3,\qquad |(\rho/w^3)s-m|\le \lambda=C_0\sqrt{X/J}\,W^{-3/2},
 \qquad (m,s)\le2.
\]
Here \(C_0\) is absolute and \(m\) is integral. The tuple \(w,\rho,s,m\) determines \(D\) once \(u\) is chosen among the cube divisors of \(s\).

* Fix \(j,w,\rho\). The [cubic counting estimate (3)](Dec26Image63Archimedean.md) with \(\alpha=\rho j/w^3\) gives \(O_\nu(X^\nu(U^{3/4}+\lambda U))\) possibilities for \(u,m\). When \(\lambda>1/4\) the direct bound \(O(\lambda U)\) suffices. Summing gives
\[
              \ll_\nu X^\nu(J W U^{3/4}+ X^{2/3}) .                      \tag{5}
\]
Here and below divisor exponents may be decreased before combining estimates. The term \(\sqrt{XJ}\, U/\sqrt W\) was bounded using (4).
* Fix only \(w,\rho\). All \(m/s\) lie within \(\lambda/(J U^3)\) of \(\rho/w^3\). Distinct fractions differ by \(\gg (J U^3)^{-2}\), and each occurs for at most two \((m,s)\) since \((m,s)\le2\). Accounting for \(u^3\mid s\) and summing gives
\[
              \ll_\nu X^\nu(W+\sqrt{XJ/W}\,U^3) .                         \tag{6}
\]

Unless \(J W U^{3/4}>X^{1-\sigma}\), (5) suffices. In the complementary range
\[
 U^{1/4}\ll X^{\delta+2\sigma},\qquad
 \sqrt{XJ/W}\,U^3 \ll X^{3\sigma/2}U^{27/8}
             \ll X^{3\sigma/2+(27/2)(\delta+2\sigma)} \le X^{1-\sigma}.
\]
Thus (6) suffices unless also \(W>X^{1-\sigma}\). Only this case of small \(u\) and large \(w\) remains.

## Counting the almost cancelling pairs by a determinant

The elementary determinant here follows the general idea of counting rational points near a curve as in [Heath-Brown, *Square-free values of* \(n^2+1\)](https://arxiv.org/abs/1010.6217). We give the entire estimate since the degree, right side and height ranges matter.

In the remaining blocks
\[
 W>X^{1-\sigma},\quad U\le X^{\delta+\sigma},\quad
 E=\frac{J^{3/2}U^3}{\sqrt X\,W^{3/2}}\ll X^{-2+3\delta+6\sigma}
       \le X^{-7/4}.
\]
Use projective slope coordinates \(x_0\) on \(B\) and \(y_0\) on \(A\), dividing by the larger coefficient in absolute value in each case. There are four choices of charts and the slopes have modulus at most one. In a chart
\[
                     |P(x_0)+y_0 Q_0(x_0)|\ll E                         \tag{7}
\]
for fixed polynomials of degree at most three, by dividing \(L(A B^3)=cju^3\) by the chosen coefficient of \(A\) and the cube of that of \(B\). They have no simultaneous real zero, as multiplication by the nonzero complex number \(B^3\) is invertible and \(L\ne0\). Hence at solutions \(|Q_0(x_0)|\gg1\), by compactness and (7). On any interval of length \(h=X^{-7/8}\) containing a solution, \(f=-P/Q_0\) has bounded derivatives through order three and \(y_0=f(x_0)+O(E)\).

For any four solutions there, the determinant of rows \((1,x_0,y_0,x_0y_0)\) has size
\[
                          O(h^6+h^3 E+h^2 E^2).
\]
Translate \(x_0\) by the interval endpoint, writing \(z\) for the difference. Subtract the constant and linear Taylor terms from the third column and subtract \(f(0)z\) from the translated product column, using \(f(0)\) in translated coordinates. Besides \(1,z\), the two columns have leading terms proportional to \(z^2\), with respective remainders \(O(h^3+E)\) and \(O(h^3+hE)\). Their leading terms are dependent. This gives the bound by multilinearity. A nonzero determinant would have size at least a constant times
\[
                 (X W)^{-2}\ge X^{-4-2\delta}
\]
by clearing the two slope denominators in each row. This contradicts the upper bound \(O(X^{-35/8})\). Thus on each occupied interval all solutions satisfy one nonzero bilinear equation on the two coefficient vectors \(A,B\), of integer coefficients \(X^{O(1)}\). Use a maximal independent set of at most three cleared rows and minors to obtain it, including when fewer than four solutions occur.

We record a uniform elementary fact. For an integral homogeneous binary form of bounded degree with at least two distinct projective roots over \(\mathbb C\), the equation \(F(r,l)=n_0\ne0\) has \(O_\nu(X^\nu)\) solutions of polynomially bounded size if the coefficients and \(n_0\) are likewise polynomially bounded. The implied constant may depend on the fixed bounds for the degree and exponents. Factor over \(\mathbb Q\) into primitive integral factors and a content. The factors have polynomially bounded coefficients by the elementary root bound and leading coefficient divisibility, after separating any factor \(l\). Their nonzero values divide \(n_0\). Two distinct linear factors suffice by fixing their values. Otherwise take an irreducible factor \(F_1\) of degree \(m\ge2\), leading coefficient \(a_0\) in the first variable. For a root \(\theta\) of \(F_1(T,1)\), \(a_0\theta\) is integral and
\[
 N_{\mathbb Q(\theta)/\mathbb Q}(a_0r-a_0\theta l)
                        =a_0^{m-1}F_1(r,l).
\]
For each fixed norm the principal ideal divides the ideal of the norm, giving \(O_\nu(X^\nu)\) possibilities by unique factorization of ideals and the ordinary divisor bound in bounded degree. In each ideal all generators in question have every conjugate of absolute value between \(X^{-O(1)}\) and \(X^{O(1)}\), using the norm for the lower bound. Group their conjugate sizes into dyadic boxes. A ratio within one box is a unit with all conjugates of absolute value at most two, so there are boundedly many such ratios by the coefficient bounds on their monic minimal polynomials. There are \(O((\log X)^m)\) boxes. The map \((r,l)\mapsto a_0r-a_0\theta l\) is injective, which proves the fact after decreasing the divisor exponent.

Fix \(j,u\) as well as the interval. We claim \(O_\nu(X^\nu)\) possibilities for \(A,B\).

* If the bilinear equation has rank one it fixes one projective direction or the other. By primitivity this fixes one vector up to sign. For fixed \(A\), \(L(A B^3)=cju^3\) is a binary cubic equation in \(B\) with three distinct roots, since in independent complex linear coordinates \(B,\bar B\) both cube coefficients are nonzero. For fixed \(B\), the equation is linear in \(A\). If \(B^3=r+l\omega\) its coefficients are either \((r+l,r-2l)\) or \((l,r-l)\). They have gcd at most three and length \(\gg W^{3/2}\). Distinct solutions are therefore separated by \(\gg W^{3/2}\), larger than the diameter \(O(\sqrt X)\) for \(A\).
* In rank two the equation gives \(A=\pm T B/g\) for an invertible integral matrix \(T\) of polynomially bounded entries, with \(g\) the positive gcd of the entries of \(T B\). The adjugate and primitivity imply \(g\mid\det T\). Fix \(g\) and the sign. Now \(L((T B) B^3)=\pm g cju^3\). In independent coordinates \(z=B,\ z'=\bar B\) the quartic on the left has the form
\[
                 z^3(a_1 z+b_1 z')+(z')^3(c_3 z+d_3 z'),
\]
with invertible coefficient matrix since \(T\) is invertible and both complex coefficients of \(L\) are nonzero. It has at least two distinct projective roots. A fourth power with vanishing central coefficient would be a multiple of \(z^4\) or \((z')^4\), incompatible with invertibility. The uniform fact for binary forms and the divisor bound for \(g\) prove the claim.

Thus the remaining blocks cost \(O_\nu(X^{7/8+\delta+2\sigma+\nu})\) each, below \(X^{1-\sigma+\nu}\). Taking \(\nu<\sigma/4\) and absorbing \(O((\log X)^3)\) blocks proves (1).

For (2), use (1) with \(\epsilon/2\) on the bounded number of dyadic intervals covering the residuals. In both branches \(D=|n-z^3|\asymp X\) is cubefree and prime to three and \(D/p\ll(\log X)^2\). Each exceptional \(D\) accounts for \(O(X^{1/3})\) incidences \((n,z)\) in the window, including both signs. Losing half of \(X^{1/3-o(1)}\) coordinates therefore happens at only \(O_\epsilon(X^{1-\epsilon/80})\) further levels, with room to absorb constants. The same argument applies to the fixed-test count in LeastHeight.


## Referee notes

### Two places

The quantifier in [TwoPlaces, lines 3–7](Dec26Image63TwoPlaces.md#L3-L7) should read “for each counted \(z\) there exists a pair integral at both specified primes.” A pair fixed across different \(z\)'s is impossible, since \(z^3=n-x^3-y^3\). The proof uses the former meaning.

The [Hensel calculation](Dec26Image63Half.lean) and [denominator statements](Dec26Image63TwoLocal.lean) match lines 29–42. In particular the dyadic conclusion from nonvanishing in the **full** quotient only forces \(4\nmid d\). The second quotient in lines 44–49 is a separate paper argument. In the scaled Weierstrass equation \(X_0=3(x^2-xy+y^2)\). When \(v_2(D)\in\{1,2\}\) both entries of a dyadically integral pair must be odd, since two even entries force \(8\mid D\). At a pole \(v_2(X_0)=-2j\) implies \(v_2(Y_0)=-3j\), so the reduction is infinity. Modulo two the finite singularity has \(X_0=0\), and at \(X_0=1\) the derivative in \(X_0\) is a unit. This proves the claimed surjective reduction to the smooth group of order two. The use of reduction as a homomorphism is the standard nonsingular reduction theorem for an integral Weierstrass equation. All local \(2\)-torsion off the origin on the Fermat model has \(x=y\). Cubing units modulo 9 and modulo 7 gives the indicated local counts, and the index for doubling is the torsion size times \(|2|_p^{-1}\).

For [lines 53–69](Dec26Image63TwoPlaces.md#L53-L69) apply [Alpöge–Bhargava–Shnidman, §§4–5](https://arxiv.org/pdf/2210.10730#page=36) to \(E_1\) with the symmetric degree-two line bundle of \(2[O]\). Its polarization is doubling and \(\mu_3\) has isolated fixed points. Theorem 5.4 itself states just the one-place zero-image variant. The two-place deduction uses their (5.2) with the product of the two additional local restrictions. Every summand in the local Kummer group has the same weight. Changing a parameter by a sufficiently small unit sixth power preserves its local twist and the kernel, including the dyadic reduction map. Equivalently, scalar multiplication and the six-dimensional orbit have full tangent rank on the seven-dimensional nonsingular locus since the invariant has degree six and the stabilizer is finite in characteristic zero. The restrictions thus remain local congruence weights. The family must be fixed before taking the average. The congruence conditions and squarefree tails used here satisfy Definition 5.2. The [positive-parameter restriction](cube_shift_rank_density.md) retains just the selected real orbit at height one, halving both the parameter volume and the archimedean integral. The excluded \(D=2t^3\) give a single isomorphism class with bounded Selmer size.

For the sign and parity step, [Kezuka, Proposition 4.1](https://arxiv.org/pdf/2110.05521#page=13) applies to the positive cube-free part. The subgroup at \(X=0\) and \(O\) defines a rational 3-isogeny, so [Česnavičius, Theorem 1.4 and Corollary 1.5](https://arxiv.org/pdf/1207.0431#page=2) apply with the [external finiteness statement for elliptic curves over \(\mathbb Q\)](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaFiniteness/Comparator.lean#L113). I checked the statements used, without independently verifying their proofs. The passage to odd dimension of the 2-Selmer group also uses the alternating nondegenerate Cassels–Tate pairing on the finite Tate–Shafarevich group, so its 2-torsion has even dimension. Global rational 2-torsion has been removed. Thus dimension one forces rank one by the Kummer sequence, and the nonzero class comes from a point of infinite order. All odd multiples have the same two images.

In [lines 73–106](Dec26Image63TwoPlaces.md#L73-L106), a fixed valuation \(e=2,3\) at an inert prime contributes exactly one parity correction after cubes are removed. For \(v_2(D)=0,1\), \(D=7,8\bmod9\) give respectively even and odd inert count, with Kezuka's \(t=0,1\). For \(v_2(D)=2\) the extra correction converts \(D=2,1\bmod9\) into the same two parities. In the CRT argument the fraction lost to \(p^4\mid H\) at \(v_p(sn)=3\) is at most \(3/p^2\) since \(v=pw\) and at most three \(w\bmod p\) work. Primes with \(p^4\mid sn\) cost \(1/p^2\). For \(p\ge5\) the conditional flip probability is below one half, so imposing even parity costs at most a factor two. This verifies the uniform lower bound with \(Q=(K!)^4\), including levels with many square factors. The Fourier argument only requires \(Q\) fixed in the inner limit and divisible by every integer through \(K\). Its indicator must enforce the local points, Selmer and image conditions and be independent of the auxiliary cutoff. It need not enforce squarefreeness outside \(Q\), which is used solely for a lower bound on progressions.

### Improving the local count and identifying its limit

For two order-four quotients the lower fraction \(1/8\) in [line 69](Dec26Image63TwoPlaces.md#L69) improves to **\(1/6\)**. With \(m,a,b,G\) as there,
\[
                       6G\ge16+m-6(a+b).
\]
For \(m=2\) check the two possible kernel sizes. For \(m\ge8\), \(a+b\ge m/2\) makes the right side nonpositive. The mean is \(16+3-6(3/2+3/2)=1\). [Dec26IHRMass.lean](Dec26IHRMass.lean) verifies this pointwise and after summation. The order-four and order-two lower bound \(1/12\) in the original argument also checks directly using [the original mass inequality](Dec26Image63Mass.lean).

The \(1/6\) is sharp using these first moments even with the common kernel. Take 24 spaces, 20 of dimension one and 4 of dimension three over \(\mathbb F_2\). On the first 20, both kernels vanish four times, just the first vanishes eight times and just the second vanishes eight times. In dimension three take two kernel lines, equal three times and distinct once. The totals for the space, first kernel, second kernel and intersection are \(72,36,36,27\), as required.

For the three simultaneous quotient orders \(4,4,2\) even all intersection moments permit **no** successful one-dimensional space. Let \(V=\mathbb F_2^3\) with basis \(x,y,z\), use \(X_1=\langle x\rangle,\ Y_1=\langle y\rangle,\ Z_1=\langle z\rangle,\ P=\langle x,y\rangle\). The three columns of kernels specify valid linear maps to targets of dimensions \(2,2,1\) by embedding each quotient.

| Multiplicity | Space | First | Second | Third |
|---|---|---|---|---|
| 5 | \(X_1\) | \(X_1\) | 0 | 0 |
| 9 | \(X_1\) | 0 | \(X_1\) | 0 |
| 2 | \(X_1\) | \(X_1\) | \(X_1\) | 0 |
| 21 | \(X_1\) | 0 | 0 | \(X_1\) |
| 3 | \(X_1\) | \(X_1\) | \(X_1\) | \(X_1\) |
| 1 | \(V\) | \(V\) | \(Z_1\) | \(P\) |
| 6 | \(V\) | \(X_1\) | \(Y_1\) | \(P\) |
| 1 | \(V\) | \(Z_1\) | \(P\) | \(P\) |

The respective totals in 48 samples are \(144\) for the space, \(72,72,96\) for single kernels, \(54,60,60\) for pairwise intersections and \(51\) for the triple intersection. These are precisely \(48(1+2/\prod_i A_i)\) for each subset of quotient orders. [The Lean computation](Dec26IHRMass.lean) encodes each subspace by its coordinate mask. Independently randomizing the target bases also gives equal expected counts for every specific nonzero image tuple with the same zero pattern. This construction concerns abstract vector spaces. It shows that the first moments alone cannot ensure simultaneous nonvanishing on a one-dimensional space.

There is a useful extension of [lines 108–110](Dec26Image63TwoPlaces.md#L108-L110). A marked split prime \(q\ge13\) need not be prime to \(n\) if **2 is a cube modulo \(q\)**. When \(q\mid n\), take \(v\) a unit, so \(H\equiv v^3\equiv2u^3\bmod q\) with \(u\ne0\). Otherwise the Hasse argument applies. This works for both 31 and 43 since \(2^{10}=1\bmod31,\ 2^{14}=1\bmod43\). Thus outside \(o(X)\) exceptions among *all* admissible levels, there are \(\gg X^{1/3}\) coordinates with simultaneous integrality at \(2,31\), and separately that many at \(31,43\). In the latter family both marked quotients have order four. The sign table, unmarked test at seven, and residual lower bound of [LeastHeight, line 183](Dec26Image63LeastHeight.md#L183) persist. This uses the same external finiteness input.

### Least denominators and prime transfer

* In [LeastHeight, lines 48–65](Dec26Image63LeastHeight.md#L48-L65), primitivity, \((s,M)=1\), and coprimality with the conjugate are all needed. The descent at three applies to minimizing pairs. The Lean statements [inert_form and inert_lower](Dec26Image63Inert.lean) make the quantifier change explicit by passing through a minimizing pair for the unrestricted lower bound. [inert_restrictions](Dec26Image63InertLocal.lean) concerns a minimizing pair. The exclusion at a split prime requires the cube hypothesis.
* In [lines 69–101](Dec26Image63LeastHeight.md#L69-L101), \(27\mid s\) in the pole case follows directly from \(sM=pd^3,\ 3\nmid M\). [nine_active](Dec26Image63NineThree.lean) only needs and states \(9\mid s\). In the unit case \(w^3=1\bmod9\) follows from \(M\equiv s^2\bmod3\) and \(K\equiv1\bmod3\). The [normalization](Dec26Image63NineMark.lean) and [ramified congruences](Dec26Image63NineClass.lean) select \(K=1\) when \(p\equiv1\bmod9\) and 3 is a noncube. The [test at \(q\)](Dec26Image63NinePrime.lean) excludes \(q=3,p\) in its hypotheses. Three is handled separately and \(p\equiv1\bmod9\) automatically satisfies the resulting residue restriction. The [lower bound for all pairs](Dec26Image63NineHeight.lean) again follows by minimization. For \(p\equiv7\bmod9\) the [prime theorem](Dec26Image63Prime.lean) gives \(9\nmid d\) under the noncube test at 3. It permits \(3\mid d\).
* In [lines 105–154](Dec26Image63LeastHeight.md#L105-L154), the two substitutions give \(F(1-y,1)=-(y^3-3y+1)\) and \(G(3/(1+y)-1,1)=9(y^3-3y+1)/(1+y)^3\). The exceptional value \(y=-1\) causes no loss away from 3. The character majorants have the stated nonnegative local coefficients. Hyperbola splitting bounds the first convolution by \(O(\sqrt Y)\) in partial sums. For the second, sum the divisor function against bounded character partial sums. For an annulus \(R_0\) the angular length bound divided by the separation is \(\ll X/R_0\), and \(R_0\gg X^{1/3}u\). For \(u>X^{3/4}\) the repeated squaring bound after normalization bounds the count per class uniformly in \(X\). Summing gives the stated (1) and (3) there. The removal of cube factors uses the argument for primitive numerators, since the residual after division by \(g^3\) can still have cube factors. If a cutoff falls below one the counted set is empty.
* For prime existence the [Burungale–Tian preprint](https://arxiv.org/abs/2609.14893) covers \(p\equiv8\bmod9\). [Dasgupta–Voight](https://arxiv.org/pdf/1707.05874#page=1) covers \(p\equiv4,7\bmod9\) with 3 a noncube. The \(9p\) case with \(p\equiv1\bmod9\) has no inert factors and \(v_3=2\), so the cited parity argument gives positive rank with the external finiteness input.
* In [lines 158–178](Dec26Image63LeastHeight.md#L158-L178) the choice modulo 81 for \(h=9\) gives \(p\equiv1\bmod9\), including when \(v_3(n)=2\). Every auxiliary prime is fixed. The progression for \(v\) must be chosen before summing over shifts. The ensuing modulus for the prime estimates is polylogarithmic, within [Kai, Theorems 2.3.1–2.3.2](https://arxiv.org/pdf/2209.11816#page=9) even at the lower endpoint \(\sqrt X\). A nontrivial Kummer character inverts under conjugation while norm twists are invariant, precluding real twists. For \(p\equiv8\bmod9\) use the unrestricted prime weight without any such tests. A possible real Dirichlet zero contributes \(\ll X\exp(-c(\log X)^{3/4})\) by the given Siegel exponent. The minor arc fourth-root estimate has a logarithmic loss \((\log X)^{3/8}\) against \(R_0^{-1/16}\), absorbed in \(R_0^{-1/20}\) at \(R_0=(\log X)^{1000}\). At the thresholds in (4), the bad-prime count \(O(X/(\log X(\log\log X)^3))\) divided by the proportion of surviving primes costs \(O(X/\log\log X)\) levels after incidence counting. These deductions use the [frequency argument](Dec26Image63Frequency.md) with fixed tests. The separate growing-test conclusion in (2) above takes [PowerSaving](Dec26PowerSaving.md) as input.

### Archimedean estimate and verification scope

For [Archimedean, lines 24–81](Dec26Image63Archimedean.md#L24-L81), the large-\(q\) estimate after dividing the two differences by \(LU^4\) uses
\[
 \frac{(1+LU^2/q)(U+q\log(2q))}{LU^3}
       \ll \log(2q)(U^{-1}+q^{-1}+q/(LU^3)).
\]
The small-\(q\) case needs the coprimality in (3) to exclude \(r=0\). For \(r\ne0\), the number of points per residue class is \(O(1+\lambda U/|r|)\). Summing with the gcd weight gives the claimed \(O_\nu(X^\nu(R+\lambda U))\) by partial summation. These estimates are uniform in \(\alpha\), as required in (5) above.

In [lines 83–139](Dec26Image63Archimedean.md#L83-L139) the second possibility is excluded for *all* pairs by the nonzero linear factor divisible by \(p\), giving \(w\gg p^2\). This argument uses primarity in the \(3\nmid a+b\) case and does not use minimality. The remaining formulas agree with (3) here at \(j=1\). The inequality \(W U^{3/4}\ll X^{1/8}W^{11/8}\) combines with \(W\ll(B^2/X)^{1/3}\) to give exactly \(X^{-1/3}B^{11/12}\). For \(d\le X^{1+\eta/8}\), \(u\ge X^\eta\) instead gives \(WU^{3/4}\ll X^{1-\eta/8}\). Removing \(d<X^{1-\eta/8}\) by the old general bound then leaves \(x+y\le 9X^{-1+25\eta/8}\), sufficient for both strict inequalities with the stated slack. The new result (1) makes that moderate-denominator range empty outside a power-saving exception for the split prime branch.

[Dec26IHRChecks.lean](Dec26IHRChecks.lean) verifies the obstruction to a quartic fourth power and the rational linear inequalities for the dyadic exponents, treating the logarithms of \(J,U,W\) to base \(X\) as variables and dropping fixed multiplicative constants. Such constants are absorbed by \(X^\nu\) in (1). The determinant, analytic estimates and external inputs remain paper steps. To reproduce the new finite checks, with the project's pinned Lean 4.33.1 and the directory containing the compiled source modules prepended to the pinned mathlib search path, run from this directory

```sh
lean -j1 Dec26IHRMass.lean
lean -j1 Dec26IHRChecks.lean
```


A separate import of both compiled modules and `#print axioms` on all six new theorems reported just `propext` for `three_moments` and `propext`, `Classical.choice`, `Quot.sound` for each of the other five.
