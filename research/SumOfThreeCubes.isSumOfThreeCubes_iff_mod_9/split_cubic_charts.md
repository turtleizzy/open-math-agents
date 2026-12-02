# Cubic charts whose nine branch points lie in the normal closure

Write \(n=114,\ \theta^3=n,\ L=\mathbf Q(\theta),\ D=L(\zeta_3)\). The local arguments at 3 and 19 show that a cubic polynomial coordinate taking an integer value on a rational-function section requires all nine roots of \(H^3-n\) to belong to \(D\). This condition on the roots and the simultaneous local criterion at 19 are individually weaker than a section. [Ramification at 19](ramified_cubic_19.md) · [Irreducible composition at 3](cyclotomic_cubic_integrality.md)

## A Dickson polynomial construction

For \(e\in L^\times\) let \(e^\#=N_{L/\mathbf Q}(e)/e\). Suppose \(g=ke^\#\), with nonzero rational \(k\), satisfies
\[
  e^3+g^3=C+B\theta,\qquad B\ne0.
\]
Set \(d=eg\in\mathbf Q\). The nonmonomial cubic \(H_0(t)=(t^3-3dt-C)/B\) has all three preimages of \(\theta\) in \(D\), namely \(\zeta^j e+\zeta^{-j}g\) for \(0\le j<3\). Cubing these expressions gives the claim. Their conjugates give every root of \(H_0^3-n\). Scaling the parameter to give unit linear coefficient gives \(H(t)=At^3+t+c\), with \(A=-B^2/(27d^3),\ c=-C/B\). Conversely, when \(H(t)-\theta\) has one real root in \(L\) and its two other roots are interchanged by complex conjugation inside \(D\), Fourier inversion on these three roots supplies real \(e,g\in L\) with rational product after depressing and scaling the cubic.

For \(e=u+v\theta+w\theta^2\),
\[
 e^\#=(u^2-nvw)+(nw^2-uv)\theta+(v^2-uw)\theta^2.
\]
Define \(P(u,v,w)=u^2w+uv^2+nvw^2\). The coefficient of \(\theta^2\) in \(e^3\) is \(3P(e)\). For \(P(e^\#)\ne0\), the construction therefore needs exactly \(-P(e)/P(e^\#)=k^3\), together with \(B\ne0\).

A normalized equivalent formulation sets \(k=1\) by simultaneous rational scaling of \(e,g\). With \(e^3\ne1\), the identity
\[
  e^3+(e^\#)^3=(1-e^3)^\#+\operatorname{Tr}_{L/\mathbf Q}(e^3)-1
\]
shows that the criterion is \((1-e^3)^{-1}\in\mathbf Q+\mathbf Q\theta\), with nonzero \(\theta\) coefficient. It follows by expanding the adjugate as the product of the two other conjugates.

For a normalized chart meeting the local section criterion at 19, \(v_{19}(e)\notin\mathbf Z\). Indeed its cubic of zeros \(t^3-3dt-C\) has three conjugates all of the same noninteger valuation \(v(C)/3\) and all pairwise differences at that scale. Consequently \(v(C)\notin3\mathbf Z\) and \(v(d)>2v(C)/3\). The inequality is strict because equality would give a nonintegral rational valuation for \(d\). Also \(v(C)\le v(B)\) by the simple-tail condition that the centered ordinate \(-C/B\) has nonpositive valuation. Hence \(v(e^3+g^3)=v(C)\). If \(v(e)\) were integral, \(v(g)\) would also be integral. Unequal valuations would force \(3\mid v(C)\), and equal valuations with cancellation would give \(v(C)>3v(e)=3v(d)/2\). This proves the assertion. In primitive integral projective coordinates \([u:v:w]\) it implies \(19\mid u\).

Two seed directions illustrate the residual gap.

| \((u,v,w)\) | \(k\) | normalized \(A\) | normalized \(c\) |
|---|---:|---:|---:|
| \((133,-294,18)\) | \(-1/4669\) | \(-1572528/27056855\) | \(9435168/1424045\) |
| \((-342,756,49)\) | \(-1/12006\) | \(4558225/123865902\) | \(-4558225/1086543\) |

Both have \(v_{19}(A)=-1,\ v_{19}(c)=0\) and \(-c/(114A)=1\). Thus the root-field test at 19 and the global splitting condition hold simultaneously. They satisfy \(c=-114A\), so \(H=t+A(t^3-114)\). Neither gives a section with an integral value by the 7-adic argument for this chart; both also fail the smooth Cartier test modulo 13. [The chart with preimage \(\theta\)](cubic_coordinate_descent.md)

## Infinitely many split charts from an elliptic curve

Choose rational \(U,Z\) with \(U^3-Z^3=2n^2\). For \(e=U+\theta^2\), take \(k=1/Z\). Direct expansion gives

\[
  C=\frac{2U^6-8U^3n^2-n^4}{Z^3},\qquad B=\frac{9Un(U^3-n^2)}{Z^3},
  \qquad d=\frac{U^3+n^2}{Z}.
\]

For example \(U=1802/61,\ Z=-364/61\). The generating elliptic curve is birational to \(y^2+y=x^3-97741\) and the displayed point corresponds to \((61,359)\). PARI's 2-descent gives rank bounds \([1,1]\). Its multiples give infinitely many values of the nonconstant rational function \(-C/B\). They fail the 19-adic test: \(v_{19}(U)=v_{19}(Z)\le0\) and \(v_{19}(-C/B)=2v_{19}(U)-1<0\). In fact the constant coefficient of the seed \(e\) has minimal valuation, also contradicting the preceding necessary condition for sections.

## Finiteness for a fixed center

Fix a rational center \(c\) and vary \(q=1/A\). Over \(D\), write the three conjugates of \(\theta\) as \(\theta_i\). Each of the splitting covers defined by
\[
  t^3+qt+q(c-\theta_i)=0
\]
has geometric Galois group \(S_3\). The underlying degree-three map is \(q=-t^3/(t+c-\theta_i)\). Its ramification has index 3 at 0, index 2 at infinity, and index 2 at \(q_i=-27(c-\theta_i)^2/4\). The three \(q_i\) are distinct and nonzero since \(c\) is rational and \(\theta\) has degree three. The compositum of the Galois covers has group \(S_3^3\): inertia at \(q_i\) supplies a transposition supported only on factor \(i\), and its conjugates generate the full copy of \(S_3\) in that factor.

Over the algebraic closure the compositum has cyclic inertia of order 3 at 0, of order 2 at infinity and of order 2 at each \(q_i\). Riemann–Hurwitz for the 216-sheeted cover gives genus 73. The arithmetic Galois group over \(D(q)\) lies in \(S_3^3\) and contains the full geometric group, so the splitting curve is geometrically connected over \(D\). Every rational nonzero \(A\) splitting all nine branch points over \(D\) gives a \(D\)-rational point on this curve. The excluded finite branch values are nonrational. Faltings' theorem consequently gives only finitely many such \(A\) for each fixed rational \(c\). This supplies no effective height bound.

There is a smaller genus-three curve for the necessary condition that one preimage \(\beta\) lie in \(L\). Choosing one of the three roots for each \(\theta_i\) makes a degree-27 cover. On this set the ramification contributions are 18 at 0, 13 at infinity and 9 at each \(q_i\), giving genus 3. Its plane model in \(\mathbf P(L)\) is \(\det_{\mathbf Q}(\beta^3,\beta,\theta-c)=0\). On the open where \(\beta^3,\beta\) are independent, the two proportionality coefficients determine the scale of \(\beta\) and the value of \(A\) uniquely outside the zero coefficients. In the split coordinates over an algebraic closure, the exceptional locus consists of finitely many projective directions with cube proportional to the original vector or with one coefficient zero. Thus the determinant quartic is birational to the genus-three cover. Its arithmetic genus is three, so its projective model is smooth.

## Restriction on the descent image in the surviving branch

Over \(K=\mathbf Q(\zeta_3)\) write the nine-point polynomial as the product, up to its leading cube, of the three distinct monic cubics \(M_1,M_2,M_3\). The descent valuation vector \((i_1,i_2,i_3)\in\mathbf F_3^3\) for \(\lambda=1-\zeta_3\) is defined up to adding the boundary torsion vector \((1,1,1)\). A nonconstant vector with two equal coordinates is impossible. To see this, subtract a torsion multiple so that the unique coordinate becomes zero. If that factor has root \(\beta\), reduction there makes \(cQ(\beta)^j\) a cube, with \(j=1\) or 2, \(Q=(H^3-n)/M_i\), and \(c\) a power of \(\zeta_3\). At 19 all cube roots of unity are cubes since \(9\mid18\). Also \(K\) splits there and every branch root lies in \(\mathbf Q_{19}(\theta)\). Consequently \(Q(\beta)\) itself is locally a cube. Use the local trace-zero chart at this root, allowing arbitrary 19-adic affine reparametrization. Its monic complementary cofactor changes by a cube. The 19-adic proof in the pure cofactor note applies verbatim, even when this cubic factor has nonreal coefficients globally. It gives a chart with a simple 19-adic zero, already excluded. [Cofactor computation](pure_cubic_cofactor.md) · [Simple-zero obstruction](ramified_cubic_19.md)

Thus the valuation vectors lie in the plane \(i_1+i_2+i_3=0\). Zero valuation vectors give only constant root-of-unity classes, killed by reduction at the real branch field \(K(\theta)\), which lacks ninth roots of unity. Modulo the boundary torsion, the descent image has dimension at most one. A rank-positive group therefore has free \(\mathbf Z[\zeta_3]\)-rank one and all its nonconstant valuation vectors are permutations of \((0,1,2)\).

At a good prime \(p\equiv1\pmod3\) where \(n\) is a unit noncube, this gives three independent-to-check conditions
\[
 \frac{M_j(\beta_i)}{M_k(\beta_i)}\in\mathbf F_{p^3}^{\times3}
  \qquad(\{i,j,k\}=\{1,2,3\}).
\]
The three branch polynomials remain irreducible cubics and every rational residue, including the power of \(\zeta_3\), is a cube in the degree-three field. For mixed smooth reductions \(H=a t^3+t+c\), these tests together with the earlier Cartier tests leave the three pairs \((a,c)=(5,33),(13,34),(19,7)\) at 37 and \((2,30),(16,21),(55,22)\) at 73. Each triple is one orbit under multiplying \(H\) and rescaling its argument by cube roots of unity. Other monomial or bad shapes need their own tests.

## The height of the leading coefficient

Suppose \(H=At^3+t+c\) admits a section and takes an integer value at a rational parameter. At \(p=7,13\) there are **no** mixed smooth reductions with a compatible ordinary elliptic factor and three cubic factors satisfying the all-distinct descent tests. The Lean calculation tests the Cartier block of size five. Indeed the action \(w\mapsto\zeta w\) on the constructed map to the Fermat cubic multiplies both affine target coordinates by \(\zeta^{-1}\), hence acts on its invariant differential by \(\zeta\). The pullback lies in the block with denominator \(w^2\). In good characteristic any inseparable part can be removed by factoring through absolute Frobenius, preserving this eigenspace since \(p\equiv1\pmod3\). The target is ordinary at both primes. The block must consequently have the target's nonzero Cartier eigenvalue, 6 at 7 and 5 at 13.

For any mixed candidate the calculation enumerates the roots of \(H(t)=\theta\) in \(\mathbf F_p[\theta]/(\theta^3-114)\), and tests the reciprocal characters at each of the three cubic factors. The Kronecker polynomial-coefficient encoding used for the Cartier block is exact since every coefficient before reduction is bounded by \(120^8<2^{64}\). The resulting two finite classifications have been checked by the kernel with propositional extensionality as their only axiom. [Finite certificate](SplitCubicSmall.lean)

If \(v_p(c)\ge0\), a positive valuation of \(A\) gives three separated incompatible simple tails. To see this, choose \(\sigma^2=-A\) and use \(U=\sigma t\). Then \(\sigma H=U-U^3+\sigma c\) reduces to a polynomial with three distinct roots over a residue extension of degree at most two. Each elliptic tail is a cubic twist \(E_{114}\) different from \(E_1\), even over that quadratic residue extension. A unit \(A\) gives the excluded smooth mixed reduction: a common critical point would force a cube root of 114 into an extension of degree at most two. Therefore \(v_p(A)<0\). Since every branch point lies in the unramified cubic extension, solving \(At^3+t=\theta-c\) with unit right side gives \(v_p(t)=-v_p(A)/3\in\mathbf Z\).

If \(v_p(c)<0\), the three-simple-tail exclusions for an integral specialization force \(v_p(A)=-2v_p(c)>0\). Odd \(v_p(c)\) is impossible: the involution on a possible quadratic tail fixes only the elliptic quotient in the squared parameter, isogenous to the incompatible simple-tail cubic. Thus \(v_p(A)\) is a positive multiple of four. [Negative centers and quadratic tails](cubic_coordinate_centers.md)

Write \(A=a/b\) in lowest terms with \(b>0\). Each of 7 and 13 therefore occurs in \(b\) to order at least three or in \(a\) to order at least four. In addition \(19\mid b\). The four choices give \(\max(|a|,b)\ge28561=13^4\). If \(c\) is an integer, both valuations are negative and \(19\cdot7^3\cdot13^3=14317849\) divides \(b\).

## An effective test for a fixed integer center and reciprocal-integer coefficient

Set \(A=1/q\), with nonzero integer \(q\), and fix \(c\in\mathbf Z\). Suppose there is a pure preimage \(\beta\in L\) with \(\beta^3+q\beta=q(\theta-c)\). Every branch point \(\gamma\) is an algebraic integer as a root of the monic polynomial \((t^3+qt+qc)^3-q^3n\). Its degree \(d\) is divisible by three because its field contains a cube root of \(n\). The algebraic integer \(\theta_j-c-\gamma=\gamma^3/q\) has norm \(N(\gamma)^3/q^d\). Consequently \(N(\gamma)/q^{d/3}\) is an integer. Multiplying the normalized norms over the irreducible factors gives \(n-c^3\). In particular \(k=N(\beta)/q\) is one of the finitely many signed divisors of \(n-c^3\).

For the roots \(r_{ij}\) of \(t^3+qt+q(c-\theta_i)\), define
\[
 \mathcal P_c(k,q)=\prod_{j_1,j_2,j_3}
        \left(k-\frac{r_{1j_1}r_{2j_2}r_{3j_3}}{q}\right).
\]
It belongs to \(\mathbf Z[k,q]\). The individual quotients are integral over \(\mathbf Z[q]\) because their cubes are products of three integral quantities \(\theta_i-c-r_{ij}\), and the coefficients are rational functions fixed by all the permutations and field automorphisms. The polynomial has \(q\)-degree at most four. At infinity each cubic has one finite root and two roots of order \(q^{1/2}\). Only the eight triples consisting entirely of large roots contribute growth, at most \(q^{1/2}\) per factor after the division by \(q\). At zero every triple product divided by \(q\) limits to one of the three cube roots of \(n-c^3\), each with multiplicity nine, so \(\mathcal P_c(k,0)=(k^3-(n-c^3))^9\).

For a fixed \(k\) the polynomial in \(q\) is nonzero: otherwise one of the triple products would identically be \(qk\) and independent permutations of its first root in the geometric group \(S_3^3\) would contradict separability. Thus rational-root extraction in this polynomial of degree at most four lists every possible nonzero integer \(q\), with no imposed height cutoff. In fact \(q\mid(k^3-(n-c^3))^9\). For \(c=260\) the eight positive divisors and their negatives already fail the necessary cube congruences at 7, 13 and 19. This excludes these charts despite the positive rank of the curve of rational companions at the single height \(z=260\).

Exact coefficients are computed from the power sums \(S_j\in L\) of one cubic's roots. Start with \(S_0=3,\ S_1=0,\ S_2=-2q\) and use \(S_j=-qS_{j-2}+q(\theta-c)S_{j-3}\). The power sums of the 27 normalized products are \(N_{L/\mathbf Q}(S_j)/q^j\). Newton's identities give \(\mathcal P_c(k,q)\) at four nonzero inputs, which together with the known value at zero determine every coefficient. This verifies necessary candidates without factoring polynomials over number fields. [Exact quartic and signed-divisor calculation](cubic_five/fixed_center_quartic.py)

## Explicit ranges of coefficients

Suppose \(H(t)=At^3+t+c\), with \(A,c\in\mathbf Q\) and \(A\ne0\), admits a section and takes an integer value at some rational parameter. Write \(A=a/b\) in lowest terms with \(b>0\). The following two bounds use the written local and descent arguments above and exact finite computations.

1. For every rational \(c\), the height \(\max(|a|,b)\) exceeds \(10^9\).
2. For integral \(c\), one has \(|c|\ge22{,}344{,}827\). If in addition \(1/A\) is an integer, then \(|c|>10^9\), irrespective of the size of \(1/A\).

The computations start with the primes \(7,13,31,37,43,67,73,79,97,103,109,127,139\). For a unit \(A\), a pole of \(c\) is excluded by the negative-center argument, so the reduction is mixed. For integral \(c\) and negative \(v_p(A)\), the valuation is a multiple of three and the reduced coordinate after scaling the argument is monomial plus \(\bar c\). For positive \(v_p(A)\) an integral ordinate requires a pole of \(c\), with \(4\mid v_p(A)\). This last case is excluded altogether at 37, 67 and 73. Each smooth reduction retained in the table satisfies three necessary conditions. The Cartier block for \(dt/w^2\) admits the target's eigenvalue, the branch polynomial has three distinct cubic factors, and their three reciprocal characters agree in the sense above. The independently regenerated tables have respectively \(6,3,12,9,6,12,6,27,15,30,12,54,54\) rows, using one representative for each monomial leading cube class. [Residue table](split_cubic_sieve/rows.json) · [Independent finite-field calculation](split_cubic_sieve/finite_rows.py)

The projected conditions on \(A\), together with \(v_{19}(A)<0\) not divisible by three, leave only \(102722701/486806866\) in the height range of (1). This fraction has mixed leading residues \(60,124,161\) at \(151,157,163\), respectively. The same three finite tests exclude every center at each of these primes. For (2), the projections to \(c\) and the condition \(19\nmid c\) leave the following seven possible integers in the range \(|c|\le10^9\), in order of absolute value.

```
22344827   -43382709   -223403403   -739429241
-799186442   -818847021   -939729481
```

Apply the previous section with \(q=1/A\) integral. Among the signed divisors of \(114-c^3\), the counts remaining after testing \(k^3\equiv114-c^3\) modulo 7, 13 and 19 are \(0,2,2,0,1,0,0\), respectively. None of the resulting quartics has an eligible integer root. [Exact CRT bounds](split_cubic_sieve/bounds.py) · [Fixed-center quartics](cubic_five/fixed_center_quartic.py)

From this document's directory the following commands reproduce the residue tables, the two bounded projections, the last leading-coefficient exclusion and the unbounded reciprocal-integer test. The full enumeration uses Python integer arithmetic, polynomial arithmetic modulo a prime and exact quartic root extraction. The two small-prime mixed exclusions have a separate Lean certificate.

```sh
OPENBLAS_NUM_THREADS=1 python3 split_cubic_sieve/finite_rows.py
python3 split_cubic_sieve/bounds.py leading 1000000000
python3 split_cubic_sieve/bounds.py center 1000000000
OPENBLAS_NUM_THREADS=1 python3 split_cubic_sieve/finite_rows.py 151 157 163 --leading 102722701 486806866
python3 cubic_five/fixed_center_quartic.py 22344827 -43382709 -223403403 -739429241 -799186442 -818847021 -939729481
```
