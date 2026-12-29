# A pair sum cannot be a Laurent monomial

Suppose \(A\in\mathbf Q^\times\) and \(k\in\mathbf Z\) with \(3\nmid k\). If
\[
 X^3+Y^3+Z^3=A t^k,\qquad X,Y,Z\in\mathbf Q(t),
\]
then no pair sum is supported on a single power of \(t\). This applies even with unrestricted rational functions in all three coordinates. In particular, a reduced common denominator \(t\) for a section of the level \(t\) requires numerator degree at least seven.

The arithmetic ingredient below classifies a family of isotrivial elliptic curves over \(\mathbf Q(t)\). The proof uses periods and explicit sections of degrees two, four and five. It does not require a computation of a Mordell–Weil lattice. For related work on geometric ranks and fields of definition see [Butler and Elsenhans](https://arxiv.org/abs/2601.17182). This note makes no claim of priority for the rank computations.

## Rank calculation

Let \(m\ge1\), \(3\nmid m\), and \(a,b\in\mathbf Q^\times\). Put
\[
 E_m:\qquad y^2=x^3+b+a t^m.
\]
Then \(E_m(\mathbf Q(t))\) is trivial except if \(m\) is even, \(r^3=-b\) for \(r\in\mathbf Q\), and one of \(a,-3a\) is a rational square. In the exceptional cases it is infinite cyclic. Write \(P=(r,\sqrt a\,t^{m/2})\) and let \(\omega\) act by \((x,y)\mapsto(\omega x,y)\) for a primitive cube root of unity \(\omega\). A generator is \(P\) if \(a\) is square and \((\omega-\bar\omega)P\) if \(-3a\) is square. Here the subtraction means subtraction in the elliptic curve group.

### From sections to holomorphic forms

Fix an embedding \(\overline{\mathbf Q}\subset\mathbf C\). On the compact Riemann surface of the curve \(C_m:w^6=b+a t^m\), a geometric section determines a morphism to \(E_*:v^2=u^3+1\) by
\[
 u=x/w^2,\qquad v=y/w^3.
\]
The curve \(C_m\) is connected since the polynomial defining \(w\) is Eisenstein at each simple root of \(b+a t^m\). We use the smooth complete model, so the rational map to the projective elliptic curve extends everywhere.

Pulling back the invariant differential \(du/v\) embeds \(M=E_m(\overline{\mathbf Q}(t))\) additively into the holomorphic differentials on \(C_m\). Indeed the change of scale respects addition and the invariant differential pulls back by addition to the sum on both factors. Zero differential implies a constant map. The deck transformation \(w\mapsto\zeta_6 w\) induces \((u,v)\mapsto(\zeta_6^{-2}u,\zeta_6^{-3}v)\). Its only fixed point is the origin at infinity, proving injectivity.

The image is discrete. Every period of a pulled-back form is in the period lattice of \(du/v\). To see discreteness of that lattice directly, the two periods on a homology basis of the genus-one target must be real-linearly independent. Otherwise, after a complex rescaling the imaginary part of a primitive would give a single-valued harmonic function on a compact Riemann surface and hence be constant. Holomorphicity would force the differential to vanish. The period map for forms on \(C_m\) into a finite product of copies of \(\mathbf C\) is injective since a form with zero periods has a single-valued holomorphic primitive and this too must be constant. This proves discreteness, so a subgroup whose forms lie in a complex subspace of dimension \(h\) is free abelian of rank at most \(2h\). In particular \(M\) is finitely generated and torsion-free.

The pullbacks transform under the deck transformation by \(\zeta_6\). Thus they have the form \(f(t)dt/w^5\) since division by \(dt/w^5\) gives an invariant meromorphic function. At each finite point \(dt/w^5\) has order zero, including at the simple branch roots, where \(w\) is a parameter. Hence \(f\) is polynomial. At every point over infinity, \(t\) has pole order \(6/e\) and \(w\) has pole order \(m/e\), with \(e=\gcd(6,m)\). This follows by extracting the analytic sixth root of the unit \(a+b/t^m\) near infinity and normalizing the resulting monomial equation. The order of \(t^{i-1}dt/w^5\) there is \((5m-6i)/e-1\). It follows that the pullbacks lie in the span
\[
 \left\{t^{i-1}\frac{dt}{w^5}:\quad 0<i<5m/6\right\}.
\]

### Cyclic base change

Let \(g\) be substitution \(t\mapsto\zeta_m t\), acting on this span with eigenvalues \(\zeta_m^i\). On \(V=M\otimes\mathbf Q\), write \(V_d=\ker\Phi_d(g)\) for \(d\mid m\), so \(V=\bigoplus V_d\) by the factorization of \(X^m-1\). The commuting automorphism \(\omega\) acts on pullbacks by multiplication by \(\omega\). Thus each nonzero \(V_d\) is a vector space over
\[
 \mathbf Q(\zeta_3)\otimes_{\mathbf Q}\mathbf Q(\zeta_d)
   \simeq\mathbf Q(\zeta_{3d}),
\]
a field of degree \(2\varphi(d)\) since \(3\nmid d\). On the other hand, the period bound applied to \(M\cap V_d\) gives
\[
 \dim_{\mathbf Q}V_d\le 2\#\{i:0<i<5m/6,\ m/\gcd(i,m)=d\}.
\]
The index set is empty for \(d=1\), and misses at least \((d-1)m/d\) among the \(\varphi(d)\) primitive indices for every \(d\ge6\). Hence the only possible nonzero components are \(d=2,4,5\). Each such component, if nonzero, is one-dimensional over the field displayed above.

Galois acts on \(M\) by acting on the constants. It preserves each component because it conjugates \(g\) to a coprime power of \(g\). If a rational section projects nontrivially to \(V_d\), the projection is a Galois-fixed generator of \(V_d\) over \(\mathbf Q(\zeta_{3d})\). Any automorphism fixing \(\zeta_{3d}\) commutes with \(\omega\) and with the restriction of \(g\) to \(V_d\), because that restriction has order \(d\). Thus it acts trivially on the entire component. By torsion-freeness, every actual section in this component must then have coordinates in \(\mathbf Q(\zeta_{3d})(t)\).

### Testing the fields of definition

In each case use \(T=t^{m/d}\), on which \(g\) acts by a primitive \(d\)-th root.

* For \(d=2\), the point \(P=(r,\sqrt a\,T)\), \(r^3=-b\), is negated by \(g\), so lies in \(V_2\). If \(-b\) is not a rational cube, \(r\) generates a non-Galois cubic field. It cannot belong to an abelian extension of \(\mathbf Q\).
* For \(d=4\), choose \(r^3=-b\), \(u^2=3\), \(z^4=a/(r(2u-3))\). Then
  \[
   x=r+z^2T^2,\qquad y=urzT+z^3T^3
  \]
  gives a section negated by \(g^2\), so in \(V_4\). The same cubic argument works if \(-b\) is not a cube. Otherwise choose \(r\in\mathbf Q\). The two real embeddings of \(\mathbf Q(\sqrt3)\) give \(a/(r(2u-3))\) opposite signs. Consequently \(z^2\) has both real and nonreal conjugates, also impossible in an abelian extension. Indeed complex conjugation is central there, so any element with one real conjugate has only real conjugates.
* For \(d=5\), the following construction gives a section with mixed real and nonreal conjugates of its constant \(y\)-coefficient, for every \(a,b\). Its membership in \(V_5\) follows from invariance under \(g^5\) and \(V_1=0\).

To construct the last section, put
\[
\begin{aligned}
 H(r)&=729r^4-2916r^3+3024r^2-576r-256,\\
 F(r,z)&=135r^3-216r^2z-216r^2+48rz^2+288rz+80r-64z^2-64z.
\end{aligned}
\]
The polynomial \(H(s+1)=729s^4-1350s^2-360s+5\) is Eisenstein at five, and \(H(0),H(1),H(2)\) are \(-256,5,-976\). Take a root \(r\) of \(H\) and choose \(z\) with \(F(r,z)=0\), possible since \(3r-4\ne0\). Define
\[
 B=12r(1+z)-9r^2,\quad C=16r(1+6z)-6r B,\quad W=8BC-3072rz^2.
\]
For an indeterminate \(U\), set \(L=1+U+zU^2\) and \(J=32+48rU+4BU^2+CU^3\). Direct expansion and the two root equations give
\[
 J^2-1024rL^3=1024(1-r)+W U^5.
\]
Here \(W\ne0\). Otherwise \(J,L\) are coprime, and differentiation forces \(L^2\mid J'\). Since \(J'\) is nonzero of degree at most two, this is impossible when \(z\ne0\). When \(z=0\), the degree-three term of \(1024r L^3+1024(1-r)\) rules out a square.

Choose \(x_0^3=br/(1-r), y_0^2=b/(1-r)\). The two roots of \(H\) in \((0,1)\) and \((1,2)\) are conjugate, so \(y_0\) has both real and nonreal conjugates. With \(U=cT\), \(c^5=1024a/(W y_0^2)\), the desired section is
\[
 x=x_0L,\qquad y=y_0J/32.
\]

### The remaining component

The field tests show that a rational section must lie in \(V_2\), and can be nonzero only for \(m\) even and \(-b=r^3\) with \(r\in\mathbf Q\). Then \(P\) spans \(V_2\) over \(\mathbf Q(\omega)\). For a nonzero rational section to exist, \(\sqrt a\) must belong to \(\mathbf Q(\omega)\), equivalently \(a\) or \(-3a\) is a square. In the former case the Galois-fixed line is \(\mathbf Q P\), and in the latter case complex conjugation negates \(P\), making the fixed line \(\mathbf Q(\omega-\bar\omega)P\), where the last expression denotes the rational span of \((\omega-\bar\omega)P\).

To see that these points are primitive, every section in this component is fixed by \(g^2\), so descends to \(\overline{\mathbf Q}(T)\) with \(T=t^{m/2}\). On the curve \(w^6=b+aT^2\), the map given by \(P\) has degree two. The two choices of \(w\) from \(u=r/w^2\) determine \(T\) by \(v=\sqrt a\,T/w^3\), and both choices work. The endomorphism \(\omega-\bar\omega\) of \(E_*\) has square \([-3]\), hence degree three. The two proposed generators therefore have map degrees two and six respectively. Divisibility by an integer \(q>1\) would force divisibility of the degree by \(q^2\), the degree of multiplication by \(q\) on an elliptic curve. This proves the classification.

## Application to the sum of cubes

Set \(S=X+Y\), which cannot vanish identically since \(A t^k\) is not a cube. Then
\[
 u=-12 Z/S,\qquad v=36(X-Y)/S,\qquad
 v^2=u^3-432+1728 A t^k/S^3.
\]
If \(S=c t^j\), invert \(t\) when necessary and use the rank calculation with \(m=|k-3j|\) and \(b=-432\). Since \(432\) is not a rational cube the affine point is impossible.

For example suppose \(P,Q,R\in\mathbf Q[t]\) have no common factor and \(P^3+Q^3+R^3=t^4\). Let \(D\) be the maximum degree, at least two. The leading and constant triples are both nonzero and both have zero sum of cubes. By Fermat's theorem for exponent three each is a permutation of \((c,-c,0)\) with a possibly different \(c\). To align the permutations, adapt [the polynomial flex argument](polynomial_flex_alignment.md). For any pair, say \(P,Q\), the polynomial \(H=P^2-PQ+Q^2\) has nonzero constant term and degree \(2D\). In the quotient by \(H\), \(t\) is invertible and \(t=(R/t)^3\). Taking norms shows that \(H(0)/\operatorname{lc}(H)\) is a rational cube. If the zero coordinates at the two ends differed, the ratios for the two pairs complementary to those coordinates would differ by a factor of nine, impossible for rational cubes.

After permutation \(R(0)=0\) and \(\deg R<D\). Now \(S=P+Q\) satisfies \(S H=t^4-R^3\), so \(t^3\mid S\). Since \(S\) cannot be monomial, \(\deg S\ge4\). Consequently \(2D+\deg S>4\), giving \(2D+\deg S=3\deg R\le3D-3\), and hence \(D\ge7\).

[The Lean file](Dec29AGIMonomial.lean) checks the pair-sum equation, the two lower-degree section identities, the shift and signs of the quartic, and the degree-five jet including its reduction modulo \(H,F\). The period argument, field tests, primitivity and endpoint deductions above are mathematical proofs outside Lean. None of these exclusions gives an integral point at an arbitrary admissible integer level.
