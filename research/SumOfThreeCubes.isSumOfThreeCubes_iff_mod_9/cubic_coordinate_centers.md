# Local restrictions on the center of a cubic third coordinate

Let \(H(t)=At^3+t+c\), with \(A\ne0\), and suppose \(x(t)^3+y(t)^3+H(t)^3=114\) over \(\mathbf Q(t)\). If \(H(t_0)\) is an integer for a rational parameter \(t_0\), then

\[
v_{37}(c)=v_{73}(c)=0,\qquad v_{67}(c)\ge0.
\]

If \(v_7(c)=k<0\), then \(k\) must be even, \(v_7(A)=-2k\), \(v_7(4+27Ac^2)>-k\), and \(7^{-k}c\) must be a quadratic nonresidue modulo 7. In particular a rational cubic with a double zero cannot occur at 114, even without the integral-value hypothesis. The restrictions leave other centers open.

The calculations for the double-zero family at 37, its monomial degeneration, and the quadratic tail at 37 are Lean-checked. The specialization and valuation arguments below are written mathematics. Other finite-field exclusions can be reproduced with the accompanying Python program. [Cubic coefficient matrices at 37](CriticalCubic37.lean) · [Quadratic coefficient matrices at 37](QuadraticThird37.lean) · [Independent arithmetic checks](cubic_center_cartier.py)

## A center with negative valuation

Take \(p\equiv1\pmod3\), \(p>3\), at which 114 is a unit noncube. Put \(k=v_p(c)<0\), \(g=v_p(A)+2k\). The cover \(C_K\colon K w^3=114-H^3\) must map nonconstantly to \(E_K\colon x^3+y^3=K\) for every nonzero rational constant \(K\).

Where the scaled cubic has three well-separated simple roots, insert three discs in the parameter line, one around each root \(r\), using \(V=H'(r)(t-r)\) in the original parameter. On these discs \(H\) reduces to a linear coordinate, so each tail is a copy of the projective cubic \(K w^3+V^3=114\). The discs are disjoint because \(|H'(r)(r-r')|_p>1\) for distinct roots. Off the discs the cover splits geometrically on every annulus: \((w/H)^3=-K^{-1}(1-114/H^3)\) has three distinct reductions and the second factor has a cube root. The central components and any components inserted in resolving nodes are rational. Thus the simple tails supply the entire abelian part of the semistable Jacobian. A nonconstant map to \(E_K\) would induce pullback and pushforward with composite multiplication by a positive integer. This persists after specialization, so a torus and geometrically rational components cannot supply the required elliptic factor. [Semistable Jacobians](https://www.math.stonybrook.edu/~kamenova/homepage_files/Bosch_Raynaud_Neron_Model_tc.pdf#page=253)

- If \(g<0\), an integral value of \(H\) requires \(v_p(t_0)=(k-v_p(A))/3\). At this valuation the cubic and constant are the two terms of smallest valuation. Write \(t=p^{v_p(t_0)}U\), divide \(H\) by \(c\), and reduce. The resulting \(1+aU^3\) has a residue-field root, hence three distinct roots since the cube roots of unity are rational. Hensel's lemma separates all three discs over \(\mathbf Q_p\).
- If \(g>0\), put \(\sigma^2=-A\), \(U=\sigma t\). Now \(\sigma H=U-U^3+\sigma c\) reduces to \(U-U^3\) with three distinct roots. The required residue extension has degree at most two.
- If \(g=0\), set \(t=cU\), \(b=Ac^2\). The normalized cubic \(G=H/c=1+U+bU^3\) has a residue-field root whenever \(H\) has an integral value. If it is separable its remaining roots are defined over at most a quadratic residue extension.
- A repeated root requires \(4+27b=0\) in the residue field. There is one simple root and a double root with critical lift \(r\equiv-3/2\) satisfying \(1+3br^2=0\) over \(\mathbf Q_p\). Its critical value is \(h=c(1+2r/3)\), and
  \[
  v_p(h)=k+v_p(4+27b).
  \]
  This follows by multiplying \(1+2r/3\) by the unit \(1-2r/3\). If \(v_p(h)<0\), the two roots near \(r\) split over at most a quadratic extension. Their separation times the valuation-scale of the first derivative has absolute value \(|h|_p>1\), since locally \(H=h+3cbr(U-r)^2+cb(U-r)^3\). This again gives two simple tails in addition to the tail of the original simple root.
- If \(v_p(h)\ge0\), choose \(\rho=p^{-k/2}\), using a totally ramified quadratic extension for odd \(k\). At \(U=r+\rho V\) the reduced third coordinate is \(aV^2+\bar h\), with \(a=\overline{3brc\rho^2}\ne0\). The curve \(K w^3=114-(aV^2+\bar h)^3\) is a smooth genus-four tail: a repeated branch point would force a cube root of 114 in the residue field. It joins the three central sheets at its three points at infinity. Together with the simple elliptic tail and the two cycles in the dual graph, this accounts for genus seven. If \(k\) is odd, inertia acts by \(V\mapsto-V\), fixing \(w\). A homomorphism descended from \(\mathbf Q_p\) is invariant under this involution, hence up to isogeny factors through the invariant Jacobian, the elliptic quotient in \(V^2,w\).

For \(K=1\), the distinguished simple-tail and target traces modulo \(p=7,37,67,73\) are respectively \((-4,-1),(-1,11),(11,5),(17,-7)\). The two traces are also different over each quadratic extension, by \(t_{p^2}=t_p^2-2p\). For other twists used in excluding quadratic tails, the same nonisogeny persists by simultaneously cubically twisting both elliptic curves, or directly comparing their traces. Indeed simultaneous twisting preserves the relative nontrivial cubic twist between these ordinary elliptic curves, and over the quadratic extension their CM Frobenius eigenvalues still differ.

At 37, 67 and 73 every quadratic tail fails the simultaneous Cartier tests; at 37 twist \(K=2\) alone suffices. At 7 only \(\bar h=0\) and square \(a\) survive. For this residue case \(w^3=2-V^6\) actually maps to the short target \(y^2=x^3+2\) by \(x=-w,y=V^3\). The map changes sign under the inertia involution, so odd \(k\) remains impossible. For even \(k\), the formula \(3br\equiv3\pmod 7\) gives the claimed nonsquare condition on \(7^{-k}c\).

## Integral centers and a double zero

If \(v_p(c)>0\), then \(v_p(A)>0\) gives the three simple tails by the \(\sigma\)-substitution above. For \(v_p(A)=0\), one gets good reduction with \(H\equiv aU^3+U\). For \(v_p(A)<0\), adjoin a cube root of \(p\) to normalize the cubic coefficient and obtain good reduction with \(H\equiv aU^3\). At 37 and 73 all the listed good reductions fail the simultaneous Cartier tests. A zero center is excluded by the same tests. Combining with the negative-valuation analysis yields \(v_{37}(c)=v_{73}(c)=0\).

A cubic with a double rational zero can be written after rational translation and scaling as \(H=B U^2(3-U)\) with \(B\ne0\); a triple zero is the pure monomial case. Use \(p=37\). For \(v_p(B)=0\), this is good reduction. For \(v_p(B)>0\), a totally ramified cubic scaling makes it reduce to a unit times \(U^3\). Both cases are excluded by the two invertible genus-seven Cartier blocks with \(K=2\). Replacing \(U\) by \(-U\) gives \(U^2(3+U)\), the form in the Lean certificate. For \(v_p(B)<0\), the double root at 0 and the simple root at 3 are rational. The double tail is the genus-four curve at \(\bar h=0\), excluded for either squareclass of its quadratic coefficient. No integral-value assumption is used here.
