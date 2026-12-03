# Squarefree levels with a prescribed common prime removed by a fractional slope

There are absolute positive constants \(C,c,X_0\) with the following property. For any \(X\ge X_0\), any prime \(\ell>19\) with \(\ell\le c X^{1/3000}\), and either sign \(\sigma\), at least
\[
 C X^{2/3}\log X/\ell^2
\]
distinct positive squarefree levels \(n\le X\) with \(n\equiv6\sigma\pmod9\) have the following properties.

* Two nonintegral rational triples on the same level have exact denominator valuation one at \(\ell\). Their ordinary chord has an integral third point. The exhibited mixed input has an integer coordinate \(m\) whose entire integral slice has no solution.
* The integral third point arises at a rational slope of exact denominator \(\ell\). None of its coordinate orderings has any integral slope in the inverse equation.

For example, choose \(\ell\) between \((\log X)^{1/4}\) and \(2(\log X)^{1/4}\) by Bertrand’s postulate. The number of distinct levels is then \(\gg X^{2/3}\sqrt{\log X}\), and the common prime goes to infinity. A given level may have another integral representation obtainable by an integral slope. The exclusion here applies to the specific new witness in every ordering. This is a paper count using the existing verified seed and the algebra underlying the integral-slope count. [Seed and inverse formulas](MixedResolventRationalSlopes.lean) · [Uniform squarefree sieve and collision argument for integral slopes](mixed_terminal_global_density.md)

## Local controls and both marks

Set \(Q=\ell\), \(N_0=4\cdot9\cdot7\cdot19\), and \(N=5N_0\). On the modulus \(N_0\) impose
\[
 P\equiv Q/5,\quad R\equiv25\sigma/Q^2,\quad m\equiv-13\sigma.
\]
Modulo five impose \(P\equiv3Q, R\equiv0, m\equiv4\sigma\). All the indicated divisions are by units in the corresponding residue rings. At \(\ell\) impose \(\ell\nmid PR\) and \(m\equiv2RP^2\pmod\ell\). Then \(L=(m-2RP^2)/Q\) is integral, \(P/Q\) is reduced, and \(L\equiv-15\sigma/Q\pmod{N_0}\), \(L\equiv4\sigma/Q\pmod5\). Take \(r=Q^2R\), \(k=P/Q\). The integral endpoint and the level are
\[
 x=(Q^2R-3PL)/2,\quad y=(Q^2R+3PL)/2,\quad z=QL-RP^2,
 \quad 4n=4m^3+Q^6R^3-9RP^2m^2.
\]
These coordinates are congruent to \(\sigma(17,8,-16)\) modulo \(2,9,5,7,19\), giving \(n\equiv\sigma\cdot1329\equiv6\sigma\pmod9\). The level is a unit at \(2,5,7,19\) and has valuation one at three. At \(\ell\), \(n\equiv-(RP^2)^3\ne0\). The inverse cubic for the displayed ordering factors as
\[
 (x-y)+3zs+3(x+y)s^3
 =3(Qs-P)(QRs^2+RPs+L).
\]
The linear factor has no integral root. Modulo 7 the quadratic is the nonzero scalar \(5\sigma/Q\) times the seed \(5s^2+s-3\), which has no root. For the two other pair choices, the seed polynomials divided by 3 give \(s^3+8s+11\) modulo 19 and \(-8s^3+17s+8\) modulo five, both rootless. Interchanging the ordered pair negates the candidate slope. Thus all six permutations are excluded. [Lean seed tests](MixedResolventRationalSlopes.lean)

The split roots \(r,s,w\), with \(s,w=(-r\pm3mk)/2\), yield the rational mixed and companion marks by the same ring identities as in the integral-root construction. Distinguish the quadratic norm \(d=(r^2+3m^2k^2)/4\) and the companion clearing expression \(e=rd-m^3\); both are now rational numbers. At \(p=\ell\) one has \(v_p(Q)=1\) and \(R,m,P\) are units. Consequently \(v_p(d)=-2\), and \(n-m^3\equiv-9(RP^2)^3\ne0\pmod p\). The mixed pair \((x_0,y_0)\) has sum \((n-m^3)/d\) of valuation 2. Its product has valuation \(-2\) by \(3x_0y_0=(x_0+y_0)^2-d\). Both coordinates therefore have valuation \(-1\). In the companion \(r(dy_0+m^3)/e, r(dx_0+m^3)/e,-m(rd+n)/e\), the first two numerators each have valuation \(-1\), and the third is integral locally. Now \(rd\equiv3R^3P^6\) and \(m^3\equiv8R^3P^6\). Thus \(e\) is a unit at \(\ell\), so both reduced common denominators contain \(\ell\) exactly once. The real box below has \(e\asymp H^3>0\). If the third coordinate of the companion were \(m\), the nonzero \(m\) would give \(2rd+n-m^3=0\). Since \(n-m^3=r^3-3rd\), this forces \(d=r^2\), hence \(r^2=(mk)^2\). The box has \(r>8H\) and \(mk<1.1H\). Thus the two inputs are distinct. Neither mark is the integral endpoint. Noncube levels have no rational line contained in the affine cubic, so the three distinct collinear points give an ordinary chord. [Identities for rational marks](MixedResolventChord.lean)

## The uniform count

Let \(H\) be a fixed small constant times \(X^{1/3}\), and allow \(\ell\le H^{1/1000}\). Choose positive parameters in the box
\[
 H^{.01}\le P\le H^{.02},\qquad 8H/Q^2<R<10H/Q^2,\qquad
 HQ/P<m<1.1HQ/P.
\]
Then \(r\asymp H\), \(mk\asymp H\), \(m=o(H)\), and \(0<n\asymp H^3\le X\) uniformly. Let \(V\asymp H^2/(PQ)\) be the area of the \((R,m)\) rectangle. The seed at \(N\) costs a fixed constant. At \(\ell\) the fixed slope with nonzero \(R\) costs density \((\ell-1)/\ell^2\asymp1/\ell\). For primes outside \(N\ell\), the discriminant of the binary form \(4n\) is \(108Q^6(27P^6-4Q^6)\). All local estimates for ordinary and multiple roots in the squarefree sieve apply to its polynomial in \(m/R\), whose leading coefficient 4 is a unit. At such a prime dividing \(R\), divisibility of \(4n\) implies divisibility of \(m\) as well.

Fix a constant small-square cutoff \(Y\). Uniformly in \(Q\), a positive proportion of the \(P\) in the prescribed single class modulo \(N\) on each dyadic interval satisfy \(\ell\nmid P\), a constant bound on \(\sum_{p\mid27P^6-4Q^6,\,p\nmid NQ}1/p\), and an arbitrarily small fixed cap on the part at \(p>Y\), once \(Y\) is large enough. The argument is the same first-moment estimate as for \(432t^6-1\). There are at most six roots per prime in the allowed progression and a bounded number of prime factors larger than the dyadic interval length, since \(Q\ll H^{.001}\) and \(P\ge H^{.01}\). The omitted prime \(\ell\) costs proportion \(1/\ell+o(1)\) uniformly, which is less than a tenth for the allowed primes and large \(H\). At the primes through \(Y\) outside \(N\ell\), the loss is at most \(4/p^2\) at ordinary primes and at most \(1/p^2+3/p\) at bad ones, as before. This gives allowed density \(\gg1/\ell\), uniformly in the subsequently fixed cutoff, for the selected \(P\).

In addition require an inert prime \(p\equiv2\pmod3\) in \((H^{.55},H^{.60})\) dividing \(R\), and one \(p'\equiv2\pmod3\) in \((H^{.62},H^{.67})\) dividing \(Q^3R+3mP\). Both factors are nonzero, and their sizes \(O(HQ)\) ensure at most one prime in each interval. For each nonzero residue of \(R\) modulo \(\ell\) impose the resulting residue of \(m\), and use CRT with the fixed small-sieve modulus, omitting \(\ell\) from that modulus if needed. Counting first \(R\) with \(p\mid R\), then \(m\) with the condition at \(p'\), multiplies the main term by two absolute positive Mertens interval constants. The rounding error after summing over at most \(\ell\) residue pairs and both primes is
\[
 O_{N,Y}\big(H^{1.67}/Q^2 + H^{1.60} Q/P + \ell H^{1.27}\big)=o(V/\ell).
\]
Indeed for one prime pair and one residue pair the error is \(O_{N,Y}(1+H/(Q^2\ell p)+HQ/(P\ell p'))\); the two reciprocal prime sums are bounded.

For the squarefree tail at \(v>Y\), \(v\nmid N\ell\), first remove nonprimitive parameters. If \(v\mid R,m\), count \(R/v\) in an interval and then \(m/v\) in its prescribed residue class modulo \(\ell\). Over \(v\) up to the smaller coordinate bound this costs \(O(V/(\ell Y)+H\log H)\); the primes in \(N\ell\) were already controlled. For primitive parameters the condition \(v^2\mid 4n\) now prescribes a slope modulo \(v^2\) **in addition** to the one modulo \(\ell\). Consecutive vectors on the combined slope lattice have determinant a nonzero multiple of \(\ell v^2\), so there are \(O(1+V/(\ell v^2))\) primitive pairs per root. Ordinary primes contribute \(O(H^{3/2}+V/(\ell Y))\). The bad ones cost
\[
 O\left(P^6\log H+\frac{V}{\ell}\sum_{\substack{v\mid27P^6-4Q^6\\v>Y,\,v\nmid N\ell}}1/v\right),
\]
since their number of lifts is at most \(3v\), and \(P\gg Q\). All power-sized errors are \(o(V/\ell)\). Choosing the bad-prime tail threshold and then \(Y\) as in the integral-slope proof leaves \(\gg V/\ell\) squarefree pairs for each selected \(P\). For every surviving pair the two inert primes divide any putative integral sum \(x_0+y_0\) in the starting slice: \(4(n-m^3)=R(Q^3R-3mP)(Q^3R+3mP)\). Their product is \(>H^{1.17}\) and the possible nonzero sum has absolute value \(\le(4|n-m^3|)^{1/3}\ll H\). [Mertens in arithmetic progressions](https://doi.org/10.1016/0022-314X(74)90032-8)

For distinct \(P,P'\) in the full range the binary forms are inequivalent over \(\mathbb Q\). Write \(s=\min(P,P'),t=\max(P,P')\), and suppose \((27t^6-4Q^6)/(27s^6-4Q^6)=(h/j)^6\) in lowest positive terms. We have \(j<2s\) and \(hs>jt\). Subtract sixth powers as in the integral-slope proof to obtain
\[
 27s^6-4Q^6\le 4Q^6jt\le8Q^6st.
\]
But \(Q\ll H^{.001}\), \(s\ge H^{.01}\), \(t\le s^2\), so the inequality fails for large \(H\). Thus rational lines of the pairwise cubic equality surfaces only contribute the at most six binary automorphisms for equal parameters. Individual pairs \((R,m)\) are primitive by squarefreeness and the control at two. Their heights are \(O(H)\). Heath-Brown's uniform off-line bound on smooth cubic surfaces gives \(O_\eta(H^{52/27+.04+\eta})\) for all other coincidences combined, uniformly in \(\ell\). This is \(o(H^2/\ell^2)\) for small fixed \(\eta\). Summing \(V/\ell\asymp H^2/(P\ell^2)\) over the selected dyadic progressions gives \(\gg H^2\log H/\ell^2\) distinct levels, as claimed. [Heath-Brown, Theorem 10](https://ora.ox.ac.uk/objects/uuid%3A61776df1-3232-4fdc-87de-f3c01f6bce3f/files/m59be1594382f3e2554c57fc1628d3c42)
