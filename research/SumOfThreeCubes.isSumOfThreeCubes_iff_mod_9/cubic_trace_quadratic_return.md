# Returning from a conjugate triple to an ordinary rational triple

Let \(3\nmid k\) and let \(e\in\{1,-1\}\) be congruent to \(k\) modulo three. The three cubic conjugates of \(e+(k-e)\alpha/6\), where \(\alpha=t^2+t+4\) and \(t^3+3t+2=0\), have cube sum \(3k\) and integer total \(S=k+2e\). From these data, two chords on the cubic surface produce an **ordinary rational triple of the same level whose least common denominator is prime to three**. The construction allows a different total. At \(k=10\) the original integer-total plane has no ordinary affine rational point of any denominator. The new triple may have denominator primes away from three. [Executable construction and checks](cubic_trace_quadratic_return.gp)

## The quadratic point from tripling

Write \(\delta^2=-6\), \(d=k-e\), \(K=(S^3-3k)/3\). For \(d\ne0\) let
\[
 g=2e+d\delta/6,\qquad h=2e-d\delta/6,\qquad
 Q=(S-g^2/h,\ S-h^2/g,\ S-K/(gh)).
\]
These three coordinates have cube sum \(3k\), including at the other singular specialization \(k=-8e\). On the smooth plane they are the elliptic triple of the cubic-conjugate point up to ordering. In fact the three \(u_i=\alpha_i/6\) have elementary symmetric functions \((1,1/2,1/6)\), and their polynomial discriminant is \(-1/6\). For complementary coordinates \(a_i=k+e-du_i\), put \(L=\sum a_i^2-\sum_{i<j}a_i a_j=-d^2/2\). The cyclic sums \((\sum a_i^2a_{i+1}-3K)/L\) and its reverse have sum \(4e\), and their difference squared is \(-2d^2/3\), giving \(g,h\). The tripling formula gives the stated coordinates. At infinity their direction is \((1+\delta/6,1-\delta/6,-1)\), a point on the Fermat cubic. [Tripling formula](ramified_fiber_saturation.md)

It suffices below to work with \(e=1\); negation handles the other sign. Write
\[
 Q=(x+\delta u,x-\delta u,x+v),\qquad
 x=\frac{d^3+9d^2+24d+24}{d^2+24},\quad
 u=\frac{d(d^2-72)}{6(d^2+24)},\quad
 v=\frac{-2d(d^2+12d+24)}{d^2+24}.
\]
For \(a=v_3(d)\ge1\), let \(D=3^a\). Then \(x\equiv1\bmod3\), and \(u/D,v/D\) are 3-adic units. In the expression for \(u\) the borderline case \(a=1\) uses \((d/3)^2-8\not\equiv0\bmod3\). At \(d=0\) the diagonal gives the integral triple immediately.

## A Fermat direction with the matching depth

On \(Y^2=X^3+2\) take \((X,Y)=[D](-1,1)\). The triple of \((-1,1)\) has abscissa \(127/21^2\) and ordinate \(13175/21^3\), giving formal depth one at three (the sign of the ordinate is immaterial). All higher triplings increase this depth by one, by the elliptic formal logarithm over \(3\mathbb Z_3\). Hence \(v_3(X)=-2a,\ v_3(Y)=-3a\). Put
\[
 m=-1/X,\quad c=\pm X/Y,\qquad
 V=(1+\delta mc,-\delta c,-1+\delta mc).
\]
Here \(v_3(m)=2a,\ v_3(c)=a\). The identity \(m+(1-2m^3)c^2=0\) gives \(\sum V_i^3=0\). This is the quadratic Fermat family obtained from the infinity direction above by the standard Fermat-to-Mordell change of variables, followed by a permutation and a projective scaling. The family can also be used solely via the displayed identities. [Formal neighborhoods and multiplication, Silverman IV, VII](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf)

Let \(F(v)=\sum v_i^3\). On the line through \(Q\) toward \(V\) the other affine root is
\[
 R=Q+sV,\qquad s=-\frac{\sum Q_i^2V_i}{\sum Q_i V_i^2}.
\]
The denominator reduces to \(2x\ne0\) in the residue field at three. Use the coefficient ring \(A=\mathbb Z_3[\delta]\) and reduce modulo \(D^2A\). Since \(v_3(m)=2a\), one has \(V\equiv(1,-\delta c,-1)\), and expansion gives
\[
 s\equiv v+\delta(-u+xc/2)\pmod {D^2A}.
\]
Indeed the numerator before negation is \(-2xv+2x\delta u-x^2\delta c\) modulo \(D^2 A\), and the denominator is \(2x\bmod DA\). Write \(R_i=r_i+\delta D W_i\) with \(r_i,W_i\in\mathbb Q\cap\mathbb Z_3\). Extracting the imaginary coefficient yields
\[
 (W_1,W_2,W_3)\equiv(C,-U,U-C)\pmod3,\qquad
 C=(x/2)(c/D),\quad U=u/D .
\]
Both residues are units. Choose the sign of \(c\) to give \(C=-U\). Then all three \(W_i\) have the same nonzero residue modulo three, so all three cubes are equal modulo nine with value \(1\) or \(-1\). In particular \(v_3(F(W))=1\).

The line \(r+tW\) has the two known roots \(t=\pm\delta D\) over \(\mathbb Q(\delta)\). Vieta gives the third point
\[
 Z=r-3\frac{\sum r_iW_i^2}{F(W)}W.
\]
Its coordinates belong to \(\mathbb Q\cap\mathbb Z_3\) and \(F(Z)=3k\). Both chord denominators are nonzero by the local checks. This proves the uniform return. The ordinary triple depends on the depth \(v_3(k-e)\); the Mordell multiplication can have large output height. [Exact experiment and implementation](cubic_trace_quadratic_return.gp)

At \(k=2\) the routine returns a triple at level 6 of exact denominator
\[
819068281119951485504914775895627598576024.
\]
It is congruent to one modulo three and has 2-adic valuation three. The Lean example checks all three integer numerators, their cube identity and primitivity. At \(k=1,-1\) the returned triples are the diagonal, with denominator one. [Lean certificate](CubicTraceQuadraticReturn.lean)

The absolute logarithmic height of the final projective point is \(O(\log(2+|k|)+9^a)\). The fixed elliptic curve has \(\widehat h([D]G)=D^2\widehat h(G)\); its affine coordinates have logarithmic heights \(O(D^2)\). Each remaining formula uses a fixed number of field operations in the fixed quadratic field, with nonzero divisors as proved above. Thus for any fixed \(A\) the coordinate height is polynomial in \(|k|\) on the hard integers with \(a\le A\), a set of relative density \(1-3^{-A}\). This estimate concerns the size of the constructed ordinary rational marks, without asserting an integer point.

## Why the original integer-total plane cannot furnish the same return

Its generic target is \(3S-6e\). The rational elliptic surface has fibers \(I_3,I_3,I_3,I_2,I_1\), geometric rank one, and just the three boundary flexes \(T\) as rational sections. The double zero is at \(S=3e\) in \(9n-S^3=-(S-3e)^2(S+6e)\). For the ordered cubic conjugate point \(P\), a three-cycle acts as \(P\mapsto P+T_0\) for a generator \(T_0\) of the boundary. The transposition fixing the boundary origin acts as negation: it interchanges the two coordinates through which that origin is defined. It is an origin-fixing involution different from the identity. These actions apply on every smooth specialization, because the cubic conjugates remain distinct there. [Rank, singular fibers and the affine-total obstruction](affine_total_sections.md)

Thus a point in the group generated by the conjugates and the boundary can be rational only as \(mP+jT_0\) with \(3\mid m\) and \(2mP=0\). The subgroup can acquire a nonboundary rational point only via a rational point of order two, giving a symmetric integral triple on this plane. In fact **every smooth hard integer specialization has only the boundary in this intersection**. Here is a finite check of all possible exceptions.

Take \(e=1\). Write the symmetric triple as \((X,X,Y)\), so \(2X+Y=k+2\). Rational two-torsion on an integral total always yields integer \(X,Y\). The equation becomes \(2(X-1)^2(X+2)+(Y-1)^2(Y+2)=0\). Except for \(X=Y=1\), put \((X-1,Y-1)=l(a,b)\), with coprime integers \(a,b\). Then \(l=-3(2a^2+b^2)/(2a^3+b^3)\). Each prime \(p\mid 2a^3+b^3\) away from 2 and 3 must divide both \(2a^2+b^2\) and \(2a^2(a-b)\), forcing \(p\mid a-b\), then \(p\mid3a^3\), a contradiction. If the denominator is even then \(b\) is even, \(a\) odd and its valuation is one. If three divides it then \(a\equiv b\ne0\bmod3\) and the two unit cubes are equal modulo nine, giving valuation one. After changing both signs the denominator is therefore \(1,2,3,6\). PARI's rigorous Thue solver with flag one gives the following complete pairs \((b,a)\). [Two-torsion integrality](total_sum_torsion_integrality.md) · [PARI Thue documentation](https://pari.math.u-bordeaux.fr/dochtml/html/General_number_fields.html#thueinit)

| \(2a^3+b^3\) | \((b,a)\) |
|---|---|
| 1 | \((-1,1),(1,0)\) |
| 2 | \((0,1)\) |
| 3 | \((-5,4),(1,1)\) |
| 6 | \((2,-1)\) |

The resulting \(k\) are \(1,-8,-2,-5,-170\), of which \(1,-8\) have singular planes. On the other three planes \([3]P\) is anti-invariant under the nontrivial element of the quadratic resolvent, hence corresponds to a rational point of the quadratic twist by \(-6\). The exponent of rational elliptic torsion divides 2520 by Mazur's theorem. At good primes splitting the original cubic fully, the orders of the reductions of \(P\) are 57 at \((k,p)=(-2,227)\), 114 at \((-5,227)\), and 86 at \((-170,241)\). None divides \(3\cdot2520\). The point \([3]P\) consequently has infinite order in every potential returning case. This proves the asserted exclusion. The PARI program recomputes the Thue sets and reductions. [Mazur, Modular Curves and the Eisenstein Ideal](https://www.numdam.org/articles/10.1007/BF02684304/)

At \(k=10\), PARI's rational descent gives \(\operatorname{rank}E=0\) and rational torsion of order three on
\[
 y^2+24xy+566y=x^3 .
\]
Here the entire affine sum plane is empty over \(\mathbb Q\). This specifically rules out an ordinary return on total 12 for target 30, including division or isogeny procedures that would end on that same plane. [PARI elliptic descent](https://pari.math.u-bordeaux.fr/dochtml/html/Elliptic_curves.html#ellrank)

## Local integral points on the original plane

Every hard \(k\) nevertheless has local integral points on its original total plane at every finite prime. With \(e=1\) write \(k=1+3u\). At three set \((x,y,z)=(1+3a,1+3b,1+3c)\); one needs \(a+b+c=u\) and \(\sum a^2(a+1)=0\). For \(u\) a unit, choose one or two entries \(-1\) modulo three, the rest zero, to match the sum. Their derivatives \(2a\bmod3\) differ, so one can lift on the fixed-sum plane. For \(u\ne0\) divisible by three write \(u=3^h v\), scale \((a,b,c)=3^h(A,B,C)\), and reduce \(\sum A^2(1+3^h A)=0\). Choose three units of mixed signs with sum \(v\bmod3\). Their squares sum to zero and the derivatives again differ. At \(u=0\) take the diagonal. At two take one or two odd coordinates matching the prescribed total modulo two; mixed parities give a unit derivative. At good primes \(p\ge 11\), Hasse gives more than the three boundary points. At a bad prime \(p\ge5\) with \(K=0\bmod p\) there is a smooth point on a component with precisely one complementary coordinate zero. At a bad prime with \(K\ne0\bmod p\), the nodal cubic has at least \(p-1\) smooth points, and at most three of those are on the boundary. At 5 and 7 a finite enumeration covers the good and bad cases. The local solubility, the elliptic descent, and the height-lattice interpretation use mathematical arguments outside the Lean kernel.

The pinned Lean module checks the finite quadratic input, normalized boundary direction, the first-order secant identity modulo a square-zero parameter, the unit-cube identity, the rational conjugate-chord level, smooth points at 5 and 7, and the primitive returned example. The formal logarithm, valuation specialization and geometric-group interpretations are paper proofs. [Lean axiom audit](CubicTraceQuadraticReturn.lean)
