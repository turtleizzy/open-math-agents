# Referee report on the prescribed-multiple argument

This report concerns [Uniform](Dec26Global63Uniform.md), [Mahler](Dec26Global63Mahler.md), [Modular](Dec26Global63Modular.md), [Grid](Dec26Global63Grid.md), [Slopes](Dec26Global63Slopes.md) and [Rough](Dec26Global63Rough.md). All logarithmic heights below are absolute. The reviewed proof is on paper. No Lean compilation or verification of the external proof developments is asserted here.

## Verdict and scope of the inputs

Conditional on the cited external theorems, the main estimate and both refinements in Rough survive review. In particular, for each fixed \(\delta,\varepsilon>0\) and integer \(M\ge1\), each \(N\ge1\) admissible modulo nine, and sufficiently large \(K\ge N^{1/2+\delta}\), there are
\[
 \gg_{\delta,M,\varepsilon} (K^2/N)^{1/3}K^{-\varepsilon}
\]
distinct squarefree \(t\in[K,2K]\), prime to \(6N\) and congruent to \(1\bmod M\), with prime factors \(>K^\kappa\), for which \(Nt\) has a positive primitive three-cube representation with a common ratio of the first two coordinates. One may retain a power of \(K\) pairwise coprime \(t\)'s. Allowing the ratio to vary gives \(\gg_{\delta,M}(K^2/N)^{1/3}K^{c_\delta}\) distinct \(t\)'s. The thresholds on \(K\) matter. No conclusion about \(t=1\) follows. The [final section](#why-coprime-cofactors-do-not-force-cofactor-one) exhibits an everywhere locally soluble plane at 114 whose associated cubic order contains no element of norm 114. It proves a matching square-root lower bound along an unbounded sequence for every fixed noncanceling ratio. The [genus-one argument](#an-alternative-genus-one-proof-from-vojta-alone) and [one-coordinate improvement](#low-degrees-and-a-stronger-one-coordinate-estimate) are independent refinements.

I checked the statements at commit `25d68c071b4859f800ddbe07a3d51f37830104d2`. This is a check of hypotheses and deductions. It does not independently establish the December results.

* [Theorem A and its conventions](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L211-L280) allow a smooth proper integral \(X/K_0\), reduced geometric normal crossings boundary \(D\) including the empty divisor, big \(A\), bounded point degree \(r\), and arbitrary positive rational tolerance \(\eta\). Off a fixed proper closed subset the upper bound for \(h_{K_X+D}\) is \(d(F)+N^{(1)}(D)+\eta h_A+O(1)\), where \(F=K_0(P)\) and \(d(F)=\log|\operatorname{Disc}F|/[F:\mathbb Q]\). For rational points over \(\mathbb Q\) the discriminant term is zero. At a crossing one still counts a prime once. Models and presentations may be fixed before applying the bound. This allows fixed log resolutions and does not require one resolution for each value of \(N\).
* The [three-marked line](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L281-L310) gives integer \(abc\). With \(D=0\), \(A=K_X\) big and tolerance \(1/2\), the same theorem gives weak Lang. Indeed a multiple of the big class is ample plus effective, so bounded canonical height off the effective support forces bounded ample height and hence finiteness in a fixed number field. [Caporaso–Harris–Mazur](https://doi.org/10.1090/S0894-0347-97-00195-1), also stated as [Theorem 1.6.1 here](https://www.claymath.org/wp-content/uploads/2022/03/cmip08c.pdf#page=354), then bounds the rational points on a smooth projective genus \(g\ge2\) curve uniformly for fixed \(g,\mathbb Q\). The stronger uniformity over changing fields is unnecessary.
* The [finite order Hecke corollary](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L96-L118) includes primitive Dirichlet GRH. [Family 384](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/384.md) confirms that scope. Imprimitive characters enter by elementary inclusion-exclusion.
* [Family 386](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/386.md#L8-L13) states the arithmetic and analytic rank equality over \(\mathbb Q\) and the requisite zero statement, also explicit in [elliptic RH, Theorem 1.1](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex#L184-L192). No leading coefficient formula is needed. Below I give a second proof avoiding family 386 entirely, using Theorem A at degree at most 24.

## The uniform theorem

### The common level and exceptional tuples

Working with rows in a *single* projective space is essential. The affine cone over the equal-value variety is a flat product over the affine line with geometrically integral generic fibre. After algebraic closure its coordinate ring embeds in the generic fibre ring by flatness, so is a domain. Dimension is \(2k+1\), and the displayed \(k-1\) equations give a complete intersection. Two zero rows leave dimension \(2(k-2)\), giving codimension five. Away from that locus the gradients have full rank. The complete intersection is normal by Serre's criterion.

Projection to the zero rows near a nonvertex point is smooth after requiring every remaining row to be nonzero. This proves the induction on punctured cones and their projectivizations since a punctured cone is locally a trivial multiplicative group bundle. At the vertex the blowup is the total tautological line bundle over the projectivization. Its discrepancy is \(3k-1-3(k-1)=2\), and pulling back its effective exceptional divisor adds no negative term. This proves canonicity. The diagonal in the projectivization lies in the smooth locus and has codimension \(2k-2\). Its blowup contributes \(2k-3\), and the rest of the resolution has effective discrepancy. The pullback of the hyperplane class is big. All terms in the claimed inequality \((2k-3)h_E\le4h_H+O(1)\) therefore have the right signs.

For integral rows the two projective heights in the difference formula subtract the log gcd of all entries and of all differences respectively. The latter gcd is a multiple of the former. Thus the lower bound from a small real cube survives removal of projective content, uniformly including highly imprimitive rows. The proper closed subset in projective space is fixed. For every \(n\ne0\) the map from \(U_n^k\) is dominant after algebraic closure by a *common* scaling. Hence tensoring evaluation of degree-bounded functions really gives a nonzero auxiliary equation on \(U_n\). An auxiliary equation may change with the cube. Only its degree matters. Bézout bounds the components, and singular points can equivalently be bounded by the arithmetic genus defect of an integral projective curve and the plane genus bound.

### Uniformity for varying curves

Here are details making precise which coefficients can vary. Use \(d^2+1\) smooth marked points of height \(O(\log B)\), or stop if fewer are available. Distinct integral curves of degree \(d\) cannot share that many points. One direct justification of this version of Bézout is to project generically to the plane, preserving degree, separating the finite marked set and keeping the two images distinct. For the last condition choose one point off the other curve and avoid the cone joining it to that curve. The same projection argument bounds intersections with a distinct conjugate.

An explicit way to implement the finite-type argument is to use reduced integral subschemes in the projective Hilbert schemes with Hilbert polynomials \(dT+1-p_a\). There are only finitely many \(p_a\), since \(0\le p_a\le(d-1)(d-2)/2\) by finite birational plane projection and the inclusion of structure sheaves. Mark distinct smooth points on the geometrically integral locus. On the reduced incidence space the map to tuples is injective on geometric points. Over the generic point of any irreducible piece of the constructible image, the unique geometric point descends to the function field by characteristic zero. Shrinking gives a section. Normalize the generic curve and use its first smooth mark to obtain a projective line or a Weierstrass model in genera zero and one. Spread these models and the inverse maps on nonempty opens out over the base. The conditions that the composition identities hold and the opens are nonempty are constructible. They hold after shrinking. Iterate by Noetherian induction on the reduced complement. This gives finitely many rational formulas, with boundedly many excluded points per fibre by Bézout applied to the nonidentically vanishing denominators and equations of the deleted opens. The same reasoning applies to plane curves in Modular.

The usual height inequalities for evaluation of fixed rational functions now give \(O_d(\log B)\) logarithmic heights for coefficients and images where defined. This works for rational input of bounded projective height, even without integrality. For a rational curve with two or more poles, integrality is needed at the next step. In the binary presentation, a linear combination of the numerator forms avoids all roots of the denominator. The product of at most \(d\) nonzero linear conditions cannot vanish throughout the grid \(\{0,\ldots,d\}^3\). Hence the fixed resultant has absolute value \(B^{O_d(1)}\), and divisibility of its specializations follows from the two homogeneous resultant identities and the primitive parameter.

Repeated factors of the denominator cause no problem. Choose two nonproportional integral linear factors after clearing the splitting coefficients, all conjugates of polynomial size. Each nonzero value generates an ideal dividing one fixed integer ideal of norm \(B^{O_d(1)}\) in bounded degree. The number of such divisors is \(B^{o_d(1)}\), since over any prime the exponents and the number of prime ideals are bounded by the field degree times the rational exponent and by the field degree respectively. At a fixed principal ideal the log absolute values of generators in the height box differ by vectors from units. Distinct vectors have a uniform positive separation by Northcott in bounded degree, since a unit with all conjugates of modulus one is torsion. Torsion has uniformly bounded size by the same finiteness. Packing in the logarithmic box costs a power of \(1+\log B\), independently of the field. The two linear values determine the parameter. This also verifies the number-field multiplicity argument in Rough.

For genus one the original proof works. [Silverman VIII.9.9–10](https://www.pdmi.ras.ru/~lowdimma/BSD/Silverman-Arithmetic_of_EC.pdf#page=268) gives the needed Hindry–Silverman bound under \(abc\). If the displayed version has no additive 1 in the height lower bound, bounded minimal discriminant is harmless by finiteness of curves with bounded conductor and positivity on the free lattice of each. For \(R=1+\log|\Delta_{\min}|\), [Heath-Brown (2.1), (2.4)](https://arxiv.org/pdf/math/0305114#page=4) give, taking \(X=\max(2,R)\),
\[
 r\ll\frac{\log N_E+\sqrt X\log X+\log X+1}{\log X}
 \ll \frac{R}{\log(2+R)} .
\]
Here \(N_E\) is the conductor, \(N_E\mid|\Delta_{\min}|\), and Hasse suffices for the first prime sum. Only the individual estimate is used. Duplication on the \(X\)-line gives the asserted upper bound for canonical heights even for varying integral models. Modulo torsion the separation is \(\gg\sqrt R\) in the canonical norm. The ball of radius \(O_d(\sqrt{\log B})\) therefore contains at most \((1+C_d\sqrt{\log B/R})^r\) classes. The stated split at \(\sqrt{\log B}\) gives \(B^{o_d(1)}\), with torsion bounded.

The final polynomial step in Uniform is valid. Differentiating the family on the scaled level one, as in [the coefficient argument](fixed_target_polynomials/README.md#finiteness-of-target-cube-classes-at-every-fixed-degree), forces the cross product of the two tangent vectors to vanish by degree. Hence the image of each coefficient component supporting a nonconstant map has dimension one. A scalar cube root of unity other than one acts without fixed points on the affine surface, but an order-three automorphism of the normalized affine line has a fixed point. Taking a common field of definition for the finitely many images therefore places every required cube root of a rational level in that field. Valuations restrict its cubefree part to the finite set of ramified primes. For \(n=c u^3\), a parameter denominator \(b\) satisfies \(b^d\mid |a_d|^d|u|\) by primitivity and the cleared leading coefficient \(a_d\). All denominators divide a single integer of size \(O(|u|^{1/d})\). The resulting lattice count is uniform in \(u\) for each level. The phrase “including when \(u\) varies” must be read in this uniform sense. Summing over \(u\) would be false already on the line \((t,-t,1)\).

## An alternative genus-one proof from Vojta alone

This is an independent replacement for the rank, elliptic RH and canonical-height argument. It uses the bounded-degree version of Theorem A. No numerical bound for its exceptional set is required.

Let \(E:y^2=x^3+ax+b\) be nonsingular, \(a,b\in\mathbb Z\) of size at most \(B^C\), \(B\ge2\). Consider rational points with affine heights \(h(x),h(y)\le C\log B\). For every \(\epsilon>0\) their number is \(O_{C,\epsilon}(B^\epsilon)\), uniformly in the model.

**One auxiliary field.** Let \(e_1,e_2,e_3\) be the roots and \(F\) the splitting field enlarged by square roots of \(e_2-e_1,e_3-e_1\). Then \([F:\mathbb Q]\le D=24\). The roots and both square roots are algebraic integers with all conjugates \(\ll B^{O_C(1)}\). There is an integral primitive element of \(F\) with the same bound. Indeed a linear combination of the five generators fails to separate two embeddings only on a proper hyperplane, so a grid of side \(\binom{D}{2}+1\) supplies one separating all embeddings. The polynomial discriminant of this element gives \(d(F)\le C_1\log B\) with \(C_1\) depending only on \(C\). The same bound holds in any subfield by discriminant transitivity. With \(s^2=e_2-e_1\), put \(t=\sqrt{e_3-e_1}/s\). The transformation \(X=(x-e_1)/s^2,\ Y=y/s^3\) puts all the points in one fibre of
\[
  Y^2=X(X-1)(X-t^2)
\]
with \(t\notin\{0,1,-1,\infty\}\), all three coordinate heights \(O_C(\log B)\), and all coordinates in the same field \(F\).

**A fixed fibre power.** Compactify the plane cubic family over \(\mathbb P^1_t\) by the two projective plane charts glued by \(X'=X/t^2,\ Y'=Y/t^3,\ t'=1/t\) in affine notation. The second equation has the same form in \(t'\). This is projective as a hypersurface in a projective bundle. Let \(W_k\) be its \(k\)-fold fibre power, \(k\ge3\). The family is flat with geometrically integral fibres, including the nodal cubics at \(0,\infty,\pm1\). Thus the total power is integral of dimension \(k+1\). Over \(U=\mathbb P^1\setminus\{0,\infty,\pm1\}\) it is smooth. Blow up the closure of the full diagonal and take a projective resolution \(Y_k\to W_k\) preserving this ordinary smooth blowup over \(U\). Write \(E_k\) for the closure of its exceptional divisor over \(U\). On \(Y_k\) there is a canonical divisor of the form
\[
                    (k-2)E_k+J,\qquad J\ge0.
\]
Here is a direct check of extension over the bad fibres. On the smooth family use the rational top form
\[
                  dt\wedge\bigwedge_{i=1}^k dX_i/Y_i .
\]
The relative differential is a generator at smooth fibre points, including infinity. At \(t=\infty\) the chart switch introduces the regular factor \(\pm(t')^{k-2}\). At a node, after an étale extension extracting a square root of the unit third factor in the cubic, local coordinates satisfy \(uv=s_0^e\), where \(s_0\) is a base uniformizer and \(e=4\) at \(0,\infty\), \(e=2\) at \(\pm1\). In fact for colliding roots \(\alpha,\beta\) and the rescaled ordinate \(Y_0\), take \(X-(\alpha+\beta)/2\pm Y_0\) as the two coordinates and absorb a base unit. Their product before absorption is \((\alpha-\beta)^2/4\). Modulo \(ds_0\), \(dX/Y\) is a unit times \(du/u\) by differentiation. At any prime divisor of a smooth modification over the bad fibre the pulled-back form is thus a regular factor times
\[
 s_0\, (ds_0/s_0)\wedge\bigwedge_{\text{nodal rows}}(du_i/u_i)
       \wedge(\text{regular forms}).
\]
A wedge of logarithmic differentials has at worst a simple pole at a divisor. In a local uniformizer only one copy of its logarithmic differential can appear. The factor \(s_0\) cancels this pole. This check is étale local also after base change to the resolution. Over \(U\) the original form has no zeros or poles and the smooth diagonal has codimension \(k-1\), giving exactly the claimed \(k-2\).

**Repulsion in one residue class.** Take \(\lambda>0\) with \(2\lambda<\epsilon\), then \(k\) with \((k-2)\lambda/D>C_1+2\). The pullback \(A\) of a fixed very ample class of \(W_k\) is big, and \(h_A\le C_2(k,C)\log B\) at the lifted tuples. Indeed on the finite \(t\)-chart one can compute the embedding coordinates by fixed rational formulas in \(t\) and the plane coordinates, using finitely many charts. Take rational tolerance \(\eta>0\) with \(\eta C_2<1\). Apply Theorem A with \(r=D\) and empty boundary. Adjoin the support of \(J\), the excluded fibres and the diagonal to the image of its exceptional set, giving a fixed proper closed \(Z\subset W_k\). Outside \(Z\) the estimate is
\[
                  (k-2)h_{E_k}\le (C_1+1)\log B+O(1).
\]
For a good rational prime \(p\) outside a fixed finite set, with \(p\nmid\operatorname{Disc}(x^3+ax+b)\), every reduction of \(t\) above \(p\) lies in \(U\). Such a \(p\ll_{C,k,\epsilon}\log(2B)\) exists by the primorial bound since the polynomial discriminant is a nonzero integer of polynomial size. For one prime \(\mathfrak p\mid p\) of \(F\) put \(Q=\operatorname{Norm}\mathfrak p\), \(l=\lceil\lambda\log B/\log Q\rceil\). A tuple whose plane coordinates all agree projectively modulo \(\mathfrak p^l\) has
\[
                 h_{E_k}\ \ge\ l\log Q/[F:\mathbb Q]-O(1)
                             \ \ge\ \lambda\log B/D-O(1)
\]
off the diagonal. Indeed over \(U\) the blowup pulls the diagonal ideal back to \(\mathcal O(-E_k)\), and its generators in a common unit chart vanish modulo \(\mathfrak p^l\). This formula holds in the spread-out model outside finitely many rational primes. The other local heights have a uniform lower bound after summation, by effectivity and the local degree formula. The one chosen prime suffices. Thus for large \(B\) every such tuple lies in \(Z\).

Only finitely many smooth geometric fibres can be wholly contained in \(Z\). A proper closed subset has dimension at most \(k\), and any full smooth fibre in it would be a component. For each such \(t_0\) apply the same argument over \(\mathbb Q(t_0)\) to the blowup of the fixed smooth \(E_{t_0}^k\) along its diagonal. Its canonical divisor is \((k-2)E_k\) by the nowhere vanishing product differential. The same field \(F\) contains \(t_0\) when this case arises. The degree and absolute discriminant bounds still hold. One may shrink the tolerance again and omit the union of the finitely many bad prime sets before choosing \(p\). This gives a proper exceptional set on each of those fibres as well.

On each smooth fibre now under consideration, at least one equation of bounded degree of the relevant exceptional set is nonzero on the fibre power. Over the affine \(t\)-chart use a finite collection of multihomogeneous equations in the \(k\) plane coordinates. In each residue class this equation vanishes on every ordered tuple, repetitions included. More than \(3d_0\) distinct points in that class would make evaluation injective on forms of degree at most \(d_0\) on the plane cubic, by Bézout, where \(d_0\) bounds every individual plane degree. Tensoring contradicts the nonzero restriction. Thus there are \(O_{C,\epsilon}(1)\) points per class. At most \(3Q^{2l}\ll B^{2\lambda}(\log(2B))^{2D}\) classes occur by the three unit charts of the projective plane. This proves the alternative estimate. Combined with the marked model construction above it suffices for both Uniform and Modular.

## Low degrees and a stronger one-coordinate estimate

The low-degree argument in Mahler applies to signed levels after a simultaneous sign change. The constant nonzero pair sum gives a smooth genus-one curve unless \(4n=f^3\), in which case \(n=2m^3\) and \(z^3=-3mg^2/2\). In particular no positive triple for \(m>0\) arises there. In the nonconstant case at a noncube, the residue field at every irreducible factor of \(f\) contains a cube root of \(n\), so \(3\mid c\) and then \(3\mid d\) in \(c+2d=3e\). For \(d=4\), the only possible \(c\) is 1, forcing a cube. The quartic elimination and the two orientations give the six ordered Mahler curves. Their intersections cost a bounded count by Bézout. Integrality of the first entry alone is \(b^4\mid9m\), sufficient for the other two. The positive interval is exactly \(0<t<9^{-1/3}\), and \(M(9u^4)=3u\) yields the claimed limiting constant.

I independently expanded the two systems in [the fixed-target argument](fixed_target_polynomials/README.md), using SymPy over \(\mathbb Q\) and Singular for the characteristic-zero ideal reductions. For clarity on the geometric step, the Galois action for every rational noncube, including twice cubes, cycles the three choices of \(\sqrt[3]n\) while fixing \(\zeta_3\), and complex conjugation exchanges the two nontrivial \(\zeta_3\) factors. Each of the three sets of nine lines therefore splits into orbits of three and six, summing to \(H,2H\). The [line computation](ramified_total_sum.md#the-rational-section-obstruction) gives \(\operatorname{Pic}(\overline V)^{G_{\mathbb Q}}=\mathbb ZH\) by generation, torsion freeness and intersection with a line. In either profile \((d,e,c)=(6,5,3),(9,7,3)\), coprimality of \(e,c\) gives birationality. The image is cut by a form of degree \(d/3\). Its highest homogeneous piece must agree up to scalar with \(f^{d/3}\) on the cubic at infinity by equality of the zero divisors, both \(dP\). For the cubic piece one may subtract the surface equation. Comparing distinct pole orders of the remaining terms gives precisely the expressions for \(g\) below.

The two checks can be reproduced without the lexicographic change of order in [the supplied script](fixed_target_polynomials/verify_sextic.py). Take \(f=t^3+pt+q,\ z=-3t^e+\sum_{i<e}z_it^i\), and
\[
  g=6f^2+Lz+mf+h\quad(e=5),\qquad
  g=6f^3+Lz+mf^2+hf+b\quad(e=7).
\]
In descending order solve coefficient \(2e+i\) of \(f^3+3fg^2+4z^3\) for \(z_i\) by dividing the negated constant part by 108. Use coefficients 1 through \(2e-1\) of the result as the ideal. For each stored eliminant \(H(T)\) my check was Horner reduction of \(H(q^a)\) against a degree reverse lexicographic standard basis, with \(q\) last.

| \(e\) | \(a\) | quotient dimension | remainder | leading residue | values of \(H(q^a)\) modulo 7 or of \(H(T)\) modulo 2 |
|---|---|---|---|---|---|
| 5 | 2 | 136 | 0 | 3 modulo 7 | \(6,2,5,6,6,5,2\) |
| 7 | 4 | 28 | 0 | 1 modulo 2 | \(1,1\) |

The sextic coefficients are [here](fixed_target_polynomials/sextic_eliminant.json). The nonic coefficients are in the [degree-nine section](fixed_target_polynomials/README.md#one-of-the-two-degree-nine-profiles). In the first row \(q\in\mathbb Q\). In the second, translating the rational cubic \(f\) before scaling gives \(q=q_0/\rho^3\) with \(q_0,\rho^2\in\mathbb Q\), so \(q^4\in\mathbb Q\). In each case a rational root of the tested polynomial would reduce at the indicated prime since the leading coefficient is a unit. This excludes both profiles. The computation is external to Lean and unnecessary for Rough.

**Strengthening.** For \(n\) neither a cube nor twice a cube and \(Y\ge2\),
\[
 \#\{(x,y,z)\in\mathbb Z^3:F=n,\ \min(|x|,|y|,|z|)\le Y\}
 \ll_\epsilon Y^{1/8}+(|n|+Y^3)^\epsilon .
\]
In particular the fixed-\(n\) exponent \(1/7\) in Mahler can be replaced by \(1/8\). Indeed the only remaining degree-nine profile has \(e=8\), and if \(d\ge12\) then \(e\ge9\). For the exceptional images take one coordinate \(P(t)\) of degree \(s\ge8\), with leading coefficient \(a\). The sublevel set \(|P(t)|\le Y/|u|\) lies in at most \(s\) real intervals of length \(2(Y/(|au|))^{1/s}\) by factoring over \(\mathbb C\) and projecting the corresponding discs onto the real line. The parameter lattice already proved in Uniform has spacing \(\gg |u|^{-1/d}\), so this costs
\[
 O(1+|u|^{1/d-1/s}Y^{1/s})=O(Y^{1/8})
\]
uniformly over the scaling factor. Sum over the three choices of coordinate and the fixed list. All other points are in the box \(B\ll (|n|+Y^3)^{1/2}\) by factoring the sum of the two companion cubes, which cannot be zero at a noncube. Apply Uniform to this box. The exact denominator conclusion in Mahler also follows as written, since a good prime dividing a cubefree denominator has exponent at most two but a pole of a maximal-degree coordinate costs at least three at a noncube.

## Modular and its uniform resultant

The affine cubic \(1+3T^2+4S^3=0\) has smooth plane projective closure, since at its unique point at infinity the derivative in the homogenizing variable is nonzero. Resolution in the product compactification can be confined to infinity. On blowing up the product of the strict transforms, the coefficient of the exceptional divisor is \(k-1\). The other effective discrepancies and the pullback of \(\mathcal O(1,1)\) have the claimed signs. On the integral affine polydisc, a local generator system of the blowup ideal is exactly the \(k\) cubic equations. For integral arguments at \(p\mid q\) the minimum valuation is at least \(v_p(q)\). Equality of the model height and this local expression at all but finitely many primes, and bounded differences on the remaining compact discs, give \(h_B\ge\log q-O(1)\). This argument allows repeated prime powers including at 2 and 3. The tolerance can be chosen rational after \(k\). The contradiction and tensor argument therefore supply a plane curve of degree depending only on the fixed saving in the product of heights.

The resultant-content argument is valid, including for reducible limits. For additional detail, assume a geometric limit contains the fixed smooth cubic as a component. Lift the limit to the projective closure of the incidence of the equation and its basepoint-free degree-\(d'\) binary parametrization. A curve through the lift meeting the dense incidence open, followed by normalization at a branch, gives a discrete valuation ring in characteristic zero. Generically the image has degree \(d'\), so the parametrization has degree one onto its image. In the primitive integral equation over this ring the total hypersurface is integral, and the generic point of the proposed cubic component has a divisorial valuation above it by normalization. Its residue field contains \(\overline{\mathbb Q}(E)\).

After extension to \(\overline K(t)\) the residue of the constants is still \(\overline{\mathbb Q}\). A rational function of valuation zero with nonconstant residue factors into powers of \(t-a_i\) times a constant. Choose \(a\) maximizing \(\gamma=v(t-a_i)\). All factors with smaller valuation are constant times a unit of residue one. If \(\gamma\) is outside the divisible value group of the constants, the sum of exponents at the maximum is zero, and \((t-a_i)/(t-a)\) for each maximal factor has residue one. This contradicts nonconstant residue. Otherwise rescale \(u=(t-a)/b\) with \(v(b)=\gamma\). An algebraic residue of \(u\) would belong to the constant residue field, forcing every maximal factor divided by \(b\) to have constant nonzero residue and giving the same contradiction. For transcendental residue the valuation on polynomials in \(u\) is the Gauss valuation by reduction, so the full residue field is \(\overline{\mathbb Q}(\bar u)\). Lüroth rules out the embedded genus-one field. This proves the required geometric exclusion.

There is no additional common zero from padding the resultant. The leading coefficient 4 of the fixed polynomial in \(S\) is constant and nonzero, so padding multiplies by a fixed power of 4. On the projective closure just checked the coefficients of the resultant have no simultaneous zero. The homogeneous Nullstellensatz gives, modulo its rational ideal, a power of each coefficient variable in the ideal of those coefficients. Clearing finitely many denominators and using one \(p\)-adic unit variable for each prime bounds the content by divisibility by one integer \(L_d\). This is stronger than bounding its radical and is needed for arbitrary powers in \(N\).

For the primitive quotient the Gauss norm argument puts roots modulo \(p^e\) in at most \(D_0\) classes modulo \(p^{\lceil e/D_0\rceil}\). If \(m\ge2D_0\) distinct first coordinates occur, the number of coincident unordered pairs in these classes is at least \((m^2/D_0-m)/2\ge m^2/(4D_0)\) at each prime. The determinant lower bound follows prime by prime even though the matching pairs vary. The upper bound and \(\nu<1/(8D_0^2)\) contradict this for large \(q\) since \(\log q'\ge\log q-\log L_d\). A vertical component needs only one coordinate. The positive-genus components use the rational-height version proved above.

## The grid argument

**Discrepancy.** For the universal cubic the bad locus \(B\) really is sufficient. A nonzero input pair makes the derivative in some coefficient direction nonzero, even projectively on the hypersurface. Off \(B\) at most one smooth cell divisor occurs. A log resolution preserving that open has all discrepancy supported over \(B\). Let \(P\) and \(J\) be the positive and negative parts of the log discrepancy. The lower bound for \(h_P\) off the support gives
\[
 h_{K_X+D}\ \le\ h_{K_Y+D'}+h_J+O(1).
\]
The support upstairs maps into \(D\) for the truncated count after spreading out. Thus the count is at most \(\sum_{il}\log\operatorname{rad}(g_{il})+O(1)\). Using \(\log|g_{il}|\le h_1+3h_2+\log4\) gives the asserted upper bound with **plus** \(h_J\). No equality of the counts at a common prime is required.

At infinity \(J\le b_m\pi^*D\) and the large-value cutoff bound its local height by \(O_m(1+\rho\log R)\). At finite places let \(\mathcal I\) be the product of the zero-pair and pairwise-intersection ideals. On the resolution every prime divisor of \(J\) has positive order on \(\mathcal I\mathcal O_Y\). Hence for one fixed \(b\),
\[
                (\mathcal I\mathcal O_Y)^b\ \subseteq\ \mathcal O_Y(-J).
\]
This inclusion has the needed direction. It bounds the local order of \(J\) from above by \(b\) times the sum of minimum valuations in the factors. On primitive projective coordinates these are precisely the pair and value gcd terms. A finite set of bad model primes contributes bounded additive errors in the comparisons, even when the values have large valuations there. The cutoff exponent \(\rho\) is chosen after the resolution and comparison constants, so no circularity arises.

**Uniform exceptional set.** For a nonzero bihomogeneous equation vanishing on the projected exceptional set, identically zero restriction in the grid variables is a closed condition on the coefficients. Include the extreme-coefficient hyperplanes. The orbit of a separable cubic is the squarefree open over the algebraic closure, since \(\mathrm{PGL}_2\) moves ordered distinct triples transitively and scalar matrices do not affect the projective form. The two elementary unipotent subgroups prove Zariski density of integral \(\mathrm{SL}_2\). Consequently translates of the good open cover the squarefree open, and quasi-compactness gives finitely many integral changes. Primitivity of a form is preserved because the inverse substitution is integral too. The enlarged exponents \(C+1,\gamma/2\) can be fixed before constructing the open, and any resulting finite distortion then absorbed for large \(R\).

**Counting.** The small-value strip argument works equally for complex factors by projecting the disc onto the real line. For \(G(j,k)=\sum a_i j^{d-i}k^i\), at a fixed \(k\ne0\) the content in \(j\) divides \(a_0\) and \(k^d\). Indeed for each prime at least one \(a_i\) is a unit. Thus a cutoff \(\gcd(a_0,k)\le R^{\rho/(2d)}\) bounds that content by \(R^{\rho/2}\). After deleting grids with a zero cell, the first cell value \(g\) is fixed and nonzero while varying a variable unique to the second cell. If the value gcd exceeds \(R^\rho\), removing the content leaves a common divisor exceeding \(R^{\rho/2}\). For each such divisor \(b\mid g\), the primitive polynomial root bound costs at most
\[
 d^{\omega(b)}(2R b^{-1/d}+1)
\]
choices. The sum over \(b\) costs \(R^{o(1)}\) times the largest such bound. This gives a power saving, including when two cells share one input. The other exceptional grids (small values, preliminary gcd failures and the fixed nonzero polynomial) each cost a power saving. In a bipartite graph of edge density \(\alpha\) the density of ordered complete \(m\)-by-\(m\) grids with repetitions is at least \(\alpha^{m^2}\) by Jensen twice, so the order of choices \(m,\rho,c\) works.

The optional extension to higher degrees also works with one clarification. On a geometrically integral stable coefficient component meeting the squarefree locus, the generic form has neither extreme coefficient zero, since integral changes can move any finite set of roots off the axes. Distinct generic cell divisors have no common component because over an algebraic closure their factors are nonzero-slope lines on different input pairs. No vertical divisor occurs because the specialized form is always nonzero. This proves reducedness of the sum on the total product even if a special fibre has repeated factors. Outside the zero pairs, intersections and simultaneous vanishing of the two cell partials, the boundary is already smooth or empty. For primitive input the local minimum of the partial valuations is bounded both by \(v_p(dG)\) and by \(v_p(\operatorname{Res}(G_j,G_k))\), by Euler and the homogeneous resultant identities. The resultant is the discriminant times a nonzero integer depending only on \(d\), up to sign. The extra finite height is therefore bounded by the indicated gcd, and excluding large gcd uses the preceding argument with the fixed nonzero discriminant as first value. The pulled-back coefficient class is big on the coefficient resolution. Adding a sufficiently large multiple to the canonical class gives a nonzero section. Its zero set may be removed before saturating the good open. The lower-dimensional stable complement can be treated with fresh constants at each stage. No step in Rough needs this higher-degree extension.

## Slopes

The analytic estimate only needs character cancellation in intervals up to \(10L\) for polynomial-size moduli. Under the stated Dirichlet GRH the logarithm on the open half-plane \(\Re s>1/2\) exists for nonprincipal primitive characters by nonvanishing there, also using classical nonvanishing at one. Partial summation by periods gives a polynomial bound uniformly on the larger discs. Borel–Carathéodory and three-circles then give \(\log|L(s,\psi)|=O_\alpha((\log L)^{1-c_\alpha})\) for \(\Re s\ge1/2+\alpha\) and \(|\Im s|\le L^3\), taking the trivial Euler bound farther right. Truncated Perron at a half-integer with height \(L^3\) has the asserted error by splitting at half and twice the endpoint and bounding the middle by a harmonic sum. The horizontal integrals are negligible, and the vertical integral is \(\ll Y^{1/2+\alpha}L^{o(1)}\). Taking arbitrarily small fixed \(\alpha\) gives the required \(Y^{1/2}L^{o(1)}\). Removing Euler factors costs \(L^{o(1)}\).

For the additive twist, the decomposition \(n=gm,\ Q=q/g\) gives units \(m\bmod Q\). The Fourier coefficients on this unit group have sum of absolute values at most \(\sqrt{\varphi(Q)}\). Restoring the approximate frequency costs \(O(1+X^{1/3}/q)\) by partial summation. For \(1\le q\ll X^{2/3}\), both \(\sqrt{qX}\) and \(\sqrt{qX}\,X^{1/3}/q\) are \(O(X^{5/6})\). A principal product requires \(c\mid Q\). Its unique coefficient has numerator bounded by \(\sqrt c\). To see this, open the coprimality conditions at primes outside \(c\) in the induced Gauss sum. For a divisor \(h\) from this expansion the remaining complete sum has period \(Q/h\) divisible by \(c\). Splitting into classes modulo \(c\) gives zero unless \(Q/h=c\), since the additive numerator is a unit. The remaining primitive Gauss sum has modulus \(\sqrt c\). The principal contribution is therefore \(\ll L^{1+o(1)}/\sqrt c\). The estimate includes \(c=1\). This checks the non-negligible principal term in (2) of Slopes.

Convolution and Parseval cost \(O(L)\) beyond this twist bound because \(x-y\in[1,10L]\) and the two separate weights have \(\ell^2\) norm \(O(\sqrt L)\). There are \(L^{o(1)}\) characters being averaged. For \(c\le L^\kappa\), expanding unit restrictions over \(d\mid P/c\) through \(d\le L^{2\kappa}\) gives aggregate error
\[
 L^{o(1)}(L^{1+3\kappa}+L^{6\kappa})\ll L^{2-\kappa+o(1)}
 \qquad(\kappa=1/20).
\]
The omitted density is at most \(L^{-2\kappa+o(1)}\) by the union of the diagonal and at most four root lines per prime. In the box, a large omitted divisor contains either a prime \(>L^\kappa\), tested separately with \(O(L^2/p+L)\) pairs, or a divisor in \([L^\kappa,L^{2\kappa}]\), tested by counting residue classes. Both the inclusion-exclusion multiplicity and the number of tests are \(L^{o(1)}\). Thus restoring the local averages for small conductors is justified even when \(P\) greatly exceeds \(L\).

The complete local convolution over \(\mathbb F_p\) gives \(O(p^{-1/2})\) after averaging for a nonprincipal cubic character. It permits restoring the missing large-conductor local averages. The resulting probabilities are positive at every \(p>3\), since \(t=-3\) in the fractional-linear substitution has \(t^2+3=12\ne0\). The excluded choices for \(X\) number at most three. There is an absolute positive lower bound for the local probabilities for all large \(p\), and the finitely many smaller primes have positive minima. Their product is \(L^{-o(1)}\). Thus one obtains \(L^{2-o(1)}\) pairs, and injectivity in \(y\) for fixed \(x\) gives the claimed number of slopes. Dividing by the gcd preserves the conditions because this gcd is coprime to \(P\).

## Rough, including the refinements

**Fixed local classes.** For \(p>3\) dividing \(M\) but not \(N\), the threefold sum of the cubes including zero covers the field by Cauchy–Davenport. If \(N\) is a noncube then \(X_0^3+Y_0^3\ne0\), which implies \(X_0+Y_0\ne0\). If it is a cube use \(Y_0=Z_0=0\). The formula for \(t_0\) works since
\[
 t_0^2+3=12(X_0^3+Y_0^3)/(X_0+Y_0)^3 .
\]
These choices and the \(p\mid(M,N)\) choices make the removed gcd a unit at those primes. Where \(p\nmid N\), a unit derivative in \(u\) at fixed \(v\) suffices. Where \(p\mid N,\ p\ne3\), \(G_0(1,w)\) has unit derivative in \(w\), even at 2.

At three, \(a_0+b_0=L(x-y)\) is a unit and \(a_0-b_0=sy+L^2\) when \(x=3s\). Hence the gcd is again a unit. For \(e=0,1\) the congruent units give \(A=\pm2\bmod9\). For \(e=0\), \(u=\pm1\) and \(v=0,\pm1\) cover the admissible units. For \(e=1\), \(r^3\equiv-A\bmod3\) forces \(A+r^3=\pm3\bmod9\). For \(e\ge2\) exactly one coordinate is divisible by three, giving \(A=\pm1\bmod9\). Starting from a root modulo nine, one can prescribe each next ternary digit by changing a unit root by \(3^{j-1}h\) at depth \(j\ge2\), in particular forcing exact valuation \(e\). This choice depends only on \(r\bmod 3^e\). For \(e\ge1\), after choosing the sign of \(u\) the change \(w\mapsto w+3^{j-1}h\) adds \(3^j h(ru+Nw)^2\bmod3^{j+1}\). The quadratic and cubic terms have valuations at least \(1+e+2(j-1)\) and \(2e+3(j-1)\), both sufficient already at \(j=1\). These checks prove the stated primitivity and CRT conditions.

**Shortest vectors.** For a short nonzero pair remove \(d=\gcd(u,v)\) and set \(q=N/\gcd(N,d)\). Then \(q\ge N/d\), and a common prime of \(u'\) and \(q\) would also divide \(v'\). In fact
\[
   \sqrt N/d\le\sqrt q,\qquad
   q>\sqrt N K^\tau,\qquad
   H(T)H(S)\ll K^{4\eta-\tau}\sqrt q .
\]
With \(q\le K^2\), \(\eta<\tau/16\) gives room for the \(\tau/4\) saving. Choose \(2\eta<\tau\nu(\tau/4)\) with strict slack for the other height condition. Modular bounds the number of possible first coordinates over all these divisors by \(K^{o(1)}\), independently of the chosen roots \(r\). If \(N\le K^{2\tau}\) a nonzero integral vector already has sufficient length. Thus only \(K^{o(1)}\) slopes can be lost, as needed also for the varying-ratio refinement.

**Sieve and final deletions.** The short-vector bound and determinant \(N\) give the claimed basis bounds by elementary reduction. The transformation from \((u,w)\) in \(G_0\) to basis coordinates is unimodular. The two rectangle endpoints put the values strictly between \(K\) and \(2K\). Its area in basis coordinates is \(\asymp R^2/A^{1/3}\) and all points have norm \(O(RK^\tau)\). These are different quantities. Using the larger enclosing box for the main term would cost the desired saving.

For \(p\nmid6M\) the nonzero homogeneous cubic has at most three projective roots over \(\mathbb F_p\), even with repeated factors, so the zero fraction is at most \(3/p<1\). The perimeter error after summing through \(R^{1/4}\) is
\[
 O_M\big(R^{1/4+o(1)} T_1+R^{1/2+o(1)}\big)
       =o\big(\mathcal A/(\log R)^3\big).
\]
The block sieve lower weight is pointwise valid by telescoping the difference between the product of upper bounds and the product of the exact block indicators. Indeed \(U_i\ge0\) and \(0\le U_i-1_{w_i=0}\le E_i\). Each block product \(V_i\) is bounded below uniformly by Mertens and \(g(p)\le3/5\). Consequently \(\sum_i C^{2r_i+1}/((2r_i+1)!\,V_i)<1/2\) for fixed large \(r\). The expanded weight has coefficients of modulus at most one. Each squarefree divisor determines a unique set of primes in each block. Either every block has at most \(2r_i\) selected primes or exactly one block has \(2r_i+1\). Its support lies below \(z^{4r+6}\). This justifies the lower bound with the asserted absolute sieve exponent \(\kappa_0\).

For \(p>z\), the line bound \(O(T_1^2/p+T_1)\) holds also for \(p>T_1\) by fixing one coordinate, or interchanging them for a vertical line. Nonprimitive pairs cost \(O(T_1^2/z)\) because a common prime cannot exceed \(T_1\) off the origin. A repeated prime divisor of a remaining value is \(>z\), and therefore contributes more than \(T_1^\gamma\) to its quotient by the radical, since \(T_1^{2\gamma}<z\). Grid applies to these *primitive pairs* with fixed \(C=4/\sigma,\gamma=\kappa_0/4\). Relative to the area, the three error scales, up to log factors, are at most
\[
 K^{2\tau+2\eta-\sigma\kappa_0},\qquad
 K^{\tau+2\eta-\sigma},\qquad
 K^{2\tau+2\eta-\sigma c}.
\]
All decay by fixed powers under the stated choices. In particular the grid saving \(c\) is chosen before \(\tau\), and \(\kappa\) is independent of \(\epsilon\).

For \(p\nmid N\) any common coordinate divisor contradicts \((j,k)=1\) since \((a,b)=1\). For \(p\mid N\) a common divisor would force \(p\mid u\) and hence \(p\mid G_0\), including when \(p^2\mid N\). Each value has \(K^{o(1)}\) preimages by the bounded-degree norm argument already checked. Greedy extraction loses \(O_\delta(T_1^2/z+T_1)\) pairs per chosen value, so the claimed exponent \(\sigma\kappa_0/3\) is safe.

For variable prime \(L\), neither \(x\) nor \(y\) in the indicated open intervals is zero modulo \(L\). Thus \(L\) divides the reduced denominator of \(\lambda=3(a-b)/(a+b)\). If \(\lambda=h/b_1\) in lowest terms, the factorization becomes
\[
 (b_1x+hL)(b_1y-hL)=-(3b_1^2+h^2)L^2\ne0 .
\]
Only \(K^{o(1)}\) triples yield each ratio by the divisor bound. All but \(K^{o(1)}\) of the \(K^{3\eta-o(1)}\) ratios are good. Ordered triples from different ratios are disjoint since the first two coordinates are positive. At a possible exceptional level \(Nt=c_i w^3\), every prime of the squarefree \(t\) has valuation one and must divide \(c_i\). Thus \(t\mid c_i\), impossible for large \(K\) with the list fixed. Uniform therefore controls the total multiplicity by \(O_\xi(B^\xi)\). Taking \(\xi=\eta/4\) gives the asserted common positive exponent after reducing it to accommodate greedy extraction.

## Why coprime cofactors do not force cofactor one

Here is an obstruction on a fixed plane that also works at arbitrarily large prescribed levels. It gives a test for any proposed deduction of principality from the two-generator conclusion in Rough.

Take
\[
 a=1,\quad b=112,\quad A=112^3+1=1404929=113\cdot12433,\quad
 q=118^3-A=238103,\quad N_j=114q^{3j}\quad(j\ge0).
\]
The three factors \(113,12433,q\) are prime by trial division and \(q\equiv2\bmod3\). Every \(N_j\) is admissible since \(114\equiv6\bmod9\) and \(q^3\equiv-1\bmod9\). Choose \(r_j\equiv25\bmod114\), and when \(j>0\) prescribe \(r_j\) modulo \(q^{3j}\) to be the unique unit cube root of \(-A\) lifting \(-118\bmod q\). This works since \(A+25^3=114\cdot12461\). In this section put
\[
 G_j(u,w)=\frac{Au^3+(r_ju+N_jw)^3}{N_j},\quad
 \theta=\sqrt[3]{A},\quad \mathcal R=\mathbb Z[\theta],\quad
 I_j=(N_j,\theta+r_j).
\]
Then the following hold.

1. \(G_j=1\) has a solution over every \(\mathbb Z_p\) and over the reals.
2. No element of \(\mathcal R\) has norm \(\pm N_j\). In particular \(I_j\) is nonprincipal and there is no integral representation of \(N_j\) with the indicated ratio, for arbitrary signed \(u,v\).
3. Assuming Theorem A, for every fixed \(M,\delta>0\) with \(M\) integral and sufficiently large \(K\ge N_j^{1/2+\delta}\), the common-ratio and pairwise-coprime conclusions of Rough hold at this very ratio, uniformly in \(j\). Thus any two selected elements with coprime cofactors generate \(I_j\). When squarefreeness is omitted these two conclusions hold unconditionally. In either case the least cofactor for this fixed plane has order \(N_j^{1/2+o(1)}\) on the logarithmic scale, as specified below.

**Local proof.** First take \(j=0\) and \(r_0=25\). Solve \(Au^3+v^3=114\) with \(v\equiv25u\bmod p\) at \(p\mid114\). At 2 take both entries 1 modulo 2. At 19 take \(u=1,v=25\bmod19\). These lift with \(v\) as the free unit variable. At 3 start at \(u=v=-1\), giving the desired value modulo 9, and lift \(v\) by multiples of \(3^{k-1}\) from depth \(k\ge2\) to \(k+1\), preserving the condition modulo 3. Thus \((v-25u)/114\) is locally integral at all three primes. At 113 and 12433 take \(u=0\) and \(v=1,589\) respectively modulo the prime, since \(589^3\equiv114\bmod12433\). At 5 cubing is bijective and at 7 use \(u=v=1\). The solutions lift by a unit derivative. Every other prime is at least 11 and the smooth plane cubic has more than three rational points by Hasse, so an affine point exists and lifts. The real assertion follows by cubing.

At primes other than \(q\), multiply the two entries by \(q^j\), preserving all needed congruences at primes of 114. At \(q\) for \(j>0\), take \(u=1\) and the unique unit root \(v^3=N_j-A\). Automatically \(v\equiv r_j\bmod q^{3j}\). This proves the local assertion. It also implies \(G_j\) is primitive and provides a class with \(G_j\equiv1\bmod6M\) for each \(M\).

**Norm proof.** For \(j=0\) the unit
\[
           \lambda=\theta^2+112\theta+112^2=(\theta-112)^{-1}
\]
has norm one and \(1<\lambda<38000\), since \(112<\theta<113\). Negating an element if needed, suppose its norm is 114. Multiply by a power of \(\lambda\) to put its real image \(x\) in \([1/128,\lambda/128)\). Both complex conjugates then have modulus \(\sqrt{114/x}\). Write the new element as \(v+u\theta+w\theta^2\). Inverting the three embeddings by the cube roots of unity gives
\[
          3|u|\theta,\quad 3|w|\theta^2
              \ \le\ x+2\sqrt{114/x}<336 .
\]
The function on the right is convex and is below 336 at both endpoints \(1/128\) and \(38000/128\). Hence \(u=w=0\), impossible since 114 is not a cube.

For \(j>0\), the factorization modulo \(q\) of the defining cubic gives
\(\mathcal R/q\mathcal R\simeq\mathbb F_q\times\mathbb F_{q^2}\). Indeed 118 is a simple root and the other two roots require nontrivial cube roots of unity. The elements
\[
              \pi=118-\theta,\qquad
              \pi'=118^2+118\theta+\theta^2
\]
have product \(q\) and norms \(q,q^2\). The ideals they generate are exactly the kernels of the two respective residue projections, by containment and equality of indices. An element of norm divisible by \(q\) has singular multiplication modulo \(q\), so at least one component vanishes. It is divisible in \(\mathcal R\) by \(\pi\) or \(\pi'\). Repeating removes every \(q\)-factor of the norm. A norm \(\pm N_j\) would therefore give a norm \(\pm114\), already excluded. This uses no unique factorization assertion in the order.

Evaluation at \(-r_j\bmod N_j\) gives \([\mathcal R:I_j]=N_j\). A generator would have norm \(\pm N_j\). Also \(Au^3+v^3\) is the norm of \(v+u\theta\), proving the claimed obstruction for the plane. It applies even though each local equation is soluble.

**Sharp lower bound for any fixed noncanceling ratio.** More generally fix a primitive pair \((a,b)\) with \(A=a^3+b^3\ne0\), let \(f(u,v)=Au^3+v^3\), and \(H=\max(|u|,|v|)\). For any fixed \(0<\alpha<1\), uniformly on primitive pairs with nonzero value,
\[
              |f(u,v)|\,|f(u,v)|_q\gg_{A,q,\alpha} H^{1-\alpha}.
              \tag{*}
\]
This is unconditional by [Schlickewei's p-adic Subspace Theorem, Evertse Theorem 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf#page=1). At each place in \(\{\infty,q\}\) take the three linear factors of \(f\) over the algebraic closure. They are pairwise independent since \(A\ne0\). There are three forms and two variables, giving exponent \(3-2-\alpha\). The finitely many exceptional lines supply at most two primitive integer pairs each. Nonzero values there can be absorbed into the implied constant.

For any primitive representation \((au,bu,v)\) of \(N_j t\) with \(t\ne0\), the pair \((u,v)\) is primitive. We have
\[
 114|t|\ \ge\ |f|\,|f|_q\ \gg\ H^{1-\alpha}
     \ \gg_A\ (N_j|t|)^{(1-\alpha)/3}.
\]
Consequently \(|t|\gg_{A,q,\alpha} N_j^{(1-\alpha)/(2+\alpha)}\). The bound permits both signs and is uniform on any fixed finite set of noncanceling ratios. The assertion is for primitive triples, since scaling an existing triple does not preserve primitivity.

**Matching upper bound on the chosen plane.** Return to \(a=1,b=112\). Inequality (*) implies
\[
                   q^{v_q(f(u',v'))}\ll_\alpha H^{2+\alpha}
\]
for every primitive pair \((u',v')\) of maximum norm \(H\), since the binary cubic has no rational projective root. For a nonzero lattice vector \(v\equiv r_j u\bmod N_j\), remove its gcd \(d\) to get \(u',v'\). Then \(q^{3j}\le d\,q^{v_q(f(u',v'))}\) by the linear congruence before cubing. It follows that
\[
                  \max(|u|,|v|)\gg_\alpha N_j^{1/(2+\alpha)} .
\]
Given \(\tau>0\), choose \(\alpha\) sufficiently small to get \(\lambda_1\ge\sqrt{N_j}K^{-\tau}\) for all large \(K\ge N_j^{1/2+\delta}\), uniformly also for bounded levels. The constant ratio, fixed \(A\), unit \(r_j\), primitive \(G_j\) and local class modulo \(6M\) now meet every hypothesis of the lattice sieve in Rough. The rectangle in basis coordinates has area \(\asymp R^2\). Omitting only the deletion by Grid leaves the common-ratio count and greedy extraction unconditionally, as all remaining inputs for this fixed plane are elementary, classical or given by (*). With Theorem A the Grid deletion adds squarefreeness. The two principal ideals have indices \(N_jt_1,N_jt_2\), so the index of their sum divides both numbers. Containment in \(I_j\) and coprimality of the \(t_i\) force equality of the sum and \(I_j\).

Fix any positive integer \(M\). Let \(m_j\) be the smallest positive \(t\equiv1\bmod M\), coprime to \(6N_j\), represented in the sense that \(N_j t\) has a primitive positive triple \((u,112u,v)\). Then
\[
               \lim_{j\to\infty}\frac{\log m_j}{\log N_j}=\frac12 .
\]
Indeed take \(K=N_j^{1/2+\delta}\) for arbitrary fixed \(\delta>0\) and use the preceding sieve upper bound for \(m_j\), then let \(\delta\) decrease to zero. The opposite inequality follows from (*) with arbitrarily small fixed \(\alpha\). With Theorem A the same limit holds if squarefreeness is imposed. The roughness exponent of the constructed upper-bound examples can depend on \(\delta\), so this limit does not assert a fixed bound on the number of prime factors of the minimizing cofactors.

For a small explicit check of the phenomenon, take \(j=0\), \(M=1\), \(K=32\,000\,000\,000\). Both rows lie in the real rectangle in Rough.

| \(u\) | \(w\) | \(v\) | triple \((u,112u,v)\) | \(t\) |
|---|---|---|---|---|
| 119 | 90 | 13235 | \((119,13328,13235)\) | \(41103864049\) |
| 119 | 92 | 13463 | \((119,13328,13463)\) | \(42173064847\) |

The cofactors are prime by trial division through their integer square roots and both are \(1\bmod6\). Direct cubing gives \(114t\) and \(\gcd(u,v)=1\) in both rows. The elements \(13235+119\theta\) and \(13463+119\theta\) therefore generate a nonprincipal ideal of index 114.

**Even the varying-slope count may select only obstructed planes.** For \(7\nmid M\) and \(N\bmod7\in\{2,3,4,5\}\), impose \(x=y=0\bmod7\) as an extra fixed condition in Slopes. This amounts to using \(7M\) for the slope lemma alone and keeping \(M\) for the cofactor sieve. Since \(7\nmid N\), the character modulus is unchanged. Here \(7\nmid L\) by the choice in Slopes. The two unreduced entries are \(L^2/2,-L^2/2\bmod7\), so they remain units there after gcd removal and \(7\mid A\). All counts in Rough, including the varying-ratio gain, persist. With \(\theta^3=A\) for this slope, the norm of \(v+u\theta+w\theta^2\) reduces to \(v^3\bmod7\), so none can give \(\pm N\). This simpler obstruction is local, unlike the preceding fixed-plane example.

**Variable small ratios under integer \(abc\).** Let \((X,Y,Z)\) be any primitive triple with \(F=N\ne0\) and \(X+Y\ne0\). Set \(D=\gcd(X,Y)>0\), \((a,b)=(X,Y)/D\), \(A=a^3+b^3\), \(M_0=\max(|a|,|b|)\) and \(B=\max(|X|,|Y|,|Z|)\). Then
\[
                    B\ll_\epsilon (M_0^2\operatorname{rad} N)^{1+\epsilon}.
\]
If \(Z=0\) this is immediate as \(D=1\). Otherwise \((D,Z)=1\), so \(g=\gcd(A,Z^3)\) is the gcd of the terms in \(D^3A+Z^3=N\). Write \(T=\max(|A|^{1/3}D,|Z|)\). Dividing by \(g\) and applying integer \(abc\) after arranging signs gives
\[
 T^3/g\ll_\alpha ((|A|/g)D|Z|\operatorname{rad}N)^{1+\alpha}.
\]
Thus \(T^{1-2\alpha}\ll_\alpha (|A|^{2/3}\operatorname{rad} N)^{1+\alpha}\). Now \(B\le T\max(1,M_0 |A|^{-1/3})\) and \(1\le |A|\le2M_0^3\). Taking \(\alpha\) sufficiently small proves the bound. In particular if the ratios vary with \(M_0=N_j^{o(1)}\), every nonzero primitive represented multiple \(N_j t\) on those planes still has \(|t|\ge N_j^{1/2-o(1)}\), since \(B^3\ge N_j|t|/3\) and \(\operatorname{rad}(N_j t)\le114q|t|\). At the exact level \(N_j\) any primitive representation must have height at least \(N_j^{1/6-o(1)}\) in **each** pair ratio, because no pair can sum to zero at a noncube.

Theorem A gives a sharper estimate off finitely many fixed projective curves. Blow up \([0:0:1]\) in \(\mathbb P^2\), disjoint from the smooth Fermat cubic boundary. The log canonical divisor upstairs is the exceptional divisor \(E\). Its height is \(\log B-\log M_0+O(1)\) by the induced projection to the first two coordinates. Truncated contact is at most \(\log\operatorname{rad}N+O(1)\). Taking the pullback hyperplane as big class gives \(B\ll_\epsilon (M_0\operatorname{rad} N)^{1+\epsilon}\) away from the projected exceptional set.

These results isolate the limitation of a descent based only on the supply of coprime cofactors or the equality of a two-generated ideal with \(I_j\). They do not exclude any other ratio at the exact level. In particular no assertion of nonrepresentability of 114 as a sum of three arbitrary integral cubes is made here. The requested equivalence for all integers remains open in this argument.
