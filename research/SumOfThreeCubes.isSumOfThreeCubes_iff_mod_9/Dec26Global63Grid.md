# Uniform radical bounds from grids of binary form values

Write \(\operatorname{rad}(n)=\prod_{p\mid n}p\) for \(n\ne0\). We use [the effective truncated Vojta inequality, Theorem A](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L238-L251) as an external paper input, only at rational points. All estimates below are deductions. No statement about a family of binary forms is presumed from that theorem.

**Grid theorem.** Fix \(C,\gamma>0\) and an integer \(d\ge2\). There is \(c>0\) such that, uniformly over all primitive integral binary forms \(G\) of degree \(d\), with nonzero discriminant and maximum coefficient \(H\le R^C\), the number of primitive integer pairs \((j,k)\) in \([-R,R]^2\) satisfying
\[
               G(j,k)\ne0,\qquad
        |G(j,k)|/\operatorname{rad}(G(j,k))> R^\gamma
           \tag{1}
\]
is \(O_{C,\gamma,d}(R^{2-c})\).

In particular all but \(O(R^{2-c})\) of the primitive pairs producing a nonzero integer with no prime factor below \(R^{2\gamma}\) give a squarefree value. This implication is used for [represented multiples](Dec26Global63Rough.md).

We give the proof for **binary cubics**, which is the case needed there. For higher degrees a coefficient issue requires an extra argument, given below. The main device is that if there are many exceptional pairs, their bipartite graph contains large complete rectangular grids. Each new row or column costs one coordinate in a projective height. The radical savings in (1) accumulate over every cell.

## The universal grid

Take \(m\ge2\) so large that
\[
                 m^2\gamma>4C+2m+3.
\]
For cubics let \(X=\mathbb P^3\times\mathbb P^{2m-1}\) with coordinates the coefficients of \(G\) and \((j_1,\ldots,j_m,k_1,\ldots,k_m)\), respectively. Let \(D\) be the sum of the \(m^2\) distinct hypersurfaces
\[
                    D_{il}:\quad G(j_i,k_l)=0 .
\]
Each is irreducible by linearity and primitivity in the coefficients, and smooth away from \(j_i=k_l=0\). If \(H_1,H_2\) denote the two hyperplane classes, then
\[
                K_X+D=(m^2-4)H_1+(3m^2-2m)H_2 .
\]
Let \(B\) be the union of all the zero-pair loci and all intersections of two distinct \(D_{il}\). Resolve the pair by a projective map \(\pi:Y\to X\) which is an isomorphism off \(B\), and write \(D'\) for the reduced total transform. The discrepancy
\[
                K_Y+D'-\pi^*(K_X+D)
\]
is exceptional over \(B\). Its negative part \(J\) satisfies \(J\le b_m\pi^*D\) for some constant \(b_m\), since \(B\subset D\).

Apply Vojta to \(Y,D'\), with big class \(\pi^*(H_1+H_2)\), degree one, base field \(\mathbb Q\) and a rational tolerance \(\eta>0\) with \(\eta(C+1)<1/2\). Outside a fixed proper closed subset of \(X\) containing \(D\), write \(h_1=\log H\) for a primitive form and \(h_2\) for the height of the grid coordinates. Suppose every pair \((j_i,k_l)\) is primitive, so the full grid vector is primitive as well, and put \(g_{il}=G(j_i,k_l)\). The theorem gives
\[
 \sum_{i,l}\log\frac{|g_{il}|}{\operatorname{rad}(g_{il})}
   \le (4+\eta)h_1+(2m+\eta)h_2+h_J+O_m(1).
 \tag{2}
\]
Indeed the discriminant term at rational points is zero. Away from a fixed finite set of primes the support of the truncated count upstairs projects into the zero set of the product of the \(g_{il}\) modulo \(p\). Hence it is bounded by the sum of the radical logarithms up to a fixed constant. Finally \(\log |g_{il}|\le h_1+3h_2+\log4\).

Here is the needed bound on \(h_J\). For a small fixed \(\rho>0\), suppose
\[
 \begin{split}
 |g_{il}|&\ge H R^{3-\rho},\\
 \gcd(|g_{il}|,|g_{i'l'}|)&\le R^\rho
                     \qquad ((i,l)\ne(i',l')) .
 \end{split}
 \tag{3}
\]
Then \(h_J=O_m(\rho\log R+1)\), where the constant is independent of \(\rho\). At infinity the bound follows from \(J\le b_m\pi^*D\), \(h_2\le\log R\) and the first inequality. At finite places the center \(B\) can be given the product ideal of all the indicated loci. Some power of its inverse-image ideal is contained in \(\mathcal O_Y(-J)\), since the support of \(J\) maps into \(B\). Thus the local height of \(J\) is bounded above by a constant times the local ideal height of \(B\), up to bounded terms vanishing at almost all places. Explicitly, for each zero pair this finite height sums to \(\log\gcd(|j_i|,|k_l|)=0\), and for an intersection it sums to \(\log\gcd(|g_{il}|,|g_{i'l'}|)\). These formulas follow from the indicated generators in primitive homogeneous coordinates. The ideal comparison follows either on affine charts by divisibility of the pulled-back generators by a local equation of \(J\), or by blowing up the product ideal first. The asserted estimate follows.

Choose \(\rho>0\) small enough that the coefficient of \(\log R\) in this estimate is less than \(1/2\). It follows from (2) that no grid off the exceptional locus with (3) can consist entirely of pairs satisfying (1), for sufficiently large \(R\).

## Avoiding the exceptional locus for every cubic

Fix a nonzero bihomogeneous equation vanishing on the exceptional locus. The coefficient classes where it vanishes identically in the grid variables form a proper closed subset of \(\mathbb P^3\). Over an algebraic closure all cubics of nonzero discriminant are in one projective \(\mathrm{SL}_2\)-orbit by transitivity on ordered triples of distinct points of \(\mathbb P^1\). Also \(\mathrm{SL}_2(\mathbb Z)\) is Zariski dense, as is seen using both elementary unipotent subgroups. Consequently some integral unimodular change of the input pair puts any such cubic outside the bad coefficient subset. A **finite** set of changes suffices by quasi-compactness of the open orbit.

Make this change and the inverse change on the points. It preserves primitivity and values, and costs a fixed factor in box size and coefficient height. These harmless factors may be treated by proving the assertion first with \(C+1,\gamma/2\) in place of \(C,\gamma\), and enlarging the box by that fixed factor. We may thus take our fixed equation to be a nonzero homogeneous polynomial on the grid variables for the chosen cubic. Its vanishing costs \(O_m(R^{2m-1})\) integer grids by polynomial interpolation.

For the estimates below it is convenient that both extreme coefficients of \(G\) are nonzero. This too can be required when choosing the finite set of changes, by adjoining the two hyperplanes to the bad coefficient subset.

## Counting grids excluded by (3)

The number of pairs violating the first condition of (3) is \(O(R^{2-\rho/3}+R)\). Factor \(G\) over \(\mathbb C\) into three linear forms normalized to maximum coefficient one, times a scalar of absolute value at least \(H/8\). A small value requires some factor of absolute value \(O(R^{1-\rho/3})\). Fixing the input corresponding to its smaller coefficient leaves \(O(1+R^{1-\rho/3})\) choices of the other input. Such exceptional pairs therefore cost \(O(R^{2m-c_1})\) grids for some \(c_1>0\).

Here and below all divisor bounds have the form \(R^{o(1)}\) since \(H\le R^C\) with \(C\) fixed. Write \(A,B_0\) for the coefficients of \(j^3,k^3\). Delete grids with a zero entry, or having
\[
                \gcd(|A|,|k_l|)> R^{\rho/6}
      \quad\text{or}\quad
                \gcd(|B_0|,|j_i|)> R^{\rho/6}
\]
for some index. This costs \(O(R^{2m-c_2})\) grids for a \(c_2>0\) by summing over divisors of the two fixed nonzero integers.

For a pair of distinct cells, fix the first value \(g\ne0\) and every variable but one occurring in the second cell and absent from the first. The second value is a polynomial \(P(w)\) of degree three in this variable. Its content is at most \(R^{\rho/2}\). Indeed as a polynomial in \(j\) its content divides \(\gcd(A,k^3)\), since \(G\) is primitive, and the analogous assertion holds in \(k\). If the gcd in (3) exceeds \(R^\rho\), there is a divisor \(b\mid g,\ b>R^{\rho/2}\) such that \(b\) divides the value of the primitive polynomial obtained by removing the content.

The roots of a primitive polynomial of degree at most three modulo \(p^e\) lie in at most three classes modulo \(p^{\lceil e/3\rceil}\). This follows by factoring over \(\overline{\mathbb Q}_p\) and using its unit Gauss norm, as in the [modular estimate](Dec26Global63Modular.md#using-the-first-coordinate). Hence for fixed \(b\) there are \(O(3^{\omega(b)}(R b^{-1/3}+1))\) choices for \(w\), by CRT. Summing over \(b\) and the finitely many cell pairs yields \(O(R^{2m-c_3})\) exceptional grids for a \(c_3>0\).

If there were \(R^{2-c}\) or more exceptional pairs in (1), there would be \(\gg_m R^{2m-m^2c}\) ordered grids consisting entirely of these pairs, with repetitions allowed. This is the elementary complete bipartite graph inequality. Average the common-neighbor count over ordered \(m\)-tuples on one side of the graph and use convexity of \(u^m\) on the degrees on the other side. Use convexity again for its \(m\)-th moment. Taking \(c<\min(1,c_1,c_2,c_3)/m^2\) supplies a grid obeying (3) off the exceptional set, the desired contradiction.

## Higher degrees

For clarity, the proof for all \(d\ge2\) does not need transitivity on configurations of more than three roots. Stratify the coefficient space by induction on the dimension of a closed \(\mathrm{SL}_2\)-stable subvariety \(V\subset\mathbb P^d\) over \(\mathbb Q\), keeping the nonzero-discriminant open subset. One can work on a geometrically integral component defined over \(\mathbb Q\). Rational points on a component not defined over \(\mathbb Q\) lie in the intersections of its distinct conjugates, of smaller dimension. The connected group stabilizes each geometric component.

Take a fixed smooth projective resolution \(\widetilde V\) isomorphic over the smooth locus. On its product with \(\mathbb P^{2m-1}\) use the same grid divisors. They are pulled back from classes \(H_1+dH_2\), with \(H_1\) pulled back from \(V\) and big. Over the smooth squarefree open, each divisor is smooth off its zero-pair locus, since a nonzero root of a separable binary form has a nonzero gradient. Distinct cells have no common component there. There is no vertical component anywhere since each specialized form is nonzero. In using a log resolution take the bad center to be the same zero-pair and intersection loci together with the loci where a cell has vanishing **both** partial derivatives in its two inputs. In fact these latter loci must also be taken into account in the height estimate in higher degrees if the discriminant degenerates. We give that estimate next.

The locus of vanishing partials of a single cell lies on its divisor by Euler's identity. Its local ideal is generated by the two partials, and contains a bounded power of the discriminant times each of two pure powers of the inputs, by the binary resultant identities. For primitive pairs the finite height is therefore bounded by a constant times the logarithm of the gcd of the discriminant with the value \(G(j_i,k_l)\), up to a fixed constant. To see this directly, the smaller valuation of the two partials is at most the valuation of \(dG(j_i,k_l)\) by Euler, and is also at most the valuation of the resultant of the partials by primitivity. This resultant is a fixed nonzero integer factor times the discriminant. Discarding grids where this gcd exceeds \(R^\rho\) costs \(O(R^{2m-c_4})\) by the same one-variable argument, with the resultant replacing the first value and the preliminary gcd cutoff replaced by \(R^{\rho/(2d)}\). The archimedean argument for the discrepancy is unchanged.

There is a constant \(b_V\) such that \(K_{\widetilde V}+b_V H_1\) is linearly equivalent to an effective divisor, by bigness. Off its support, \(h_{K_{\widetilde V}}\ge-b_V h_1-O(1)\). Now take \(m\) with \(m^2\gamma>b_V C+2m+3\). This gives (2) with \(b_V\) in place of \(4\), by the same argument. Adjoin the image of the removed support and the singular locus of \(V\) to the bad coefficient subset, which is still proper. In the counting argument replace degree three by \(d\) throughout.

Finally saturate the good coefficient open by integral unimodular changes. Again finitely many changes cover this open saturation. Its closed complement in \(V\) is stable by Zariski density and has smaller dimension, so the induction applies there. For the fixed-factor changes in the current step take the enlarged exponent \(C+1\) and smaller threshold \(\gamma/2\) before choosing \(m\). The complement is then treated with the original bounds. This is a finite induction because dimension decreases, and proves the stated generality.
