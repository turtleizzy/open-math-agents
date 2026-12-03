# Integral radial marks on cubefree levels have no rational third

Let \(n\ne0\) be a cubefree integer. On any smooth flex plane \(Jz=I(x+y)\) of \(X_n\), with \([1:-1:0:0]\) as elliptic origin, **no nontorsion affine integral point belongs to \(3E(\mathbb Q)\)**. Thus the index of an integral multiple of any nontorsion rational generator is prime to three. All denominator types and all three permutations of the marked flex are allowed. The proof uses the checked rational tripling identities, four fixed binary cubic Thue equations, and elementary valuations at 2 and 3. [Tripling formulas](radial_third_cofactors.md) · [PARI/GP verification of the Thue solutions](radial_integral_triple_exclusion.gp)

Suppose \(P=(x,y,z)\) is nontorsion and \([3]P\) is integral. Put \(W=x-y\), \(S=x+y\), and \(r=1-SW^2/n=a/b\) in lowest terms with \(b>0\). Here \(W\ne0\) since negation swaps the first two coordinates. Also \(S\ne0\) since \(J\ne0\), \(n\ne0\). For \(D=b^3+3ab^2-a^3\), the tripling formulas give
\[
 S_3=\frac{3n a^2(b-a)}{D W^2},\qquad
 W_3=\frac{W(2a+b)(a^3+6ab^2+2b^3)}{3aD}.
\]
The sign of \(W_3\) depends on the order of the first two coordinates. The case \(a=0\) would give a genuine pole of the triple, impossible for nontorsion \(P\), and \(D=0\) has no rational slope. At any prime \(q>3\) dividing \(D\), the integers \(a,b,b-a\) and the two factors in the numerator of \(W_3/W\) are units. This follows from \(a^3+6ab^2+2b^3=3a^3+2D\) and \(8D+3b^3=(2a+b)(-4a^2+2ab+11b^2)\). Integrality of \(W_3\) gives \(v_q(W)\ge v_q(D)\), without any previous integrality assumption on \(W\). Integrality of \(S_3\) now forces \(v_q(n)\ge v_q(D)+2v_q(W)\ge3v_q(D)\). Thus \(D\) has no prime divisor above three. It is odd by primitivity. Finally \(3\mid D\) implies \(a=b+3t\), \(3\nmid b\), and \(D=3(b^3-9bt^2-9t^3)\). Consequently \(D\in\{\pm1,\pm3\}\). [Lean residue identities](RadialDifferenceTripling.lean) · [Cleared cubics and duplication](RadialCyclicPrimeGenerator.lean)

For the monic signed version \(a^3-3ab^2-b^3=-D\), `thueinit(x^3-3*x-1,1)` followed by `thue` on the four right-hand sides gives exactly
\[
    r\in\{-2,-3/2,-1,-1/2,-1/3,0,1,2\}\quad (b>0).
\]
The initialization flag requests unconditional number-field certification. The slope 0 was excluded, and 1 would give \(SW^2=0\). At \(-1/3\), the surface identity \(S^3+4z^3=n(1+3r)\) would give \((z/S)^3=-1/4\), impossible in \(\mathbb Q\). At \(-1/2\) the output difference vanishes, so the triple equals its negative, also impossible. [PARI Thue routines](https://pari.math.u-bordeaux.fr/dochtml/html-stable/General_number_fields.html#thueinit)

Put \(s=S/W\), \(u=z/S\) and \(K=(1+3r)/(1-r)\). Two consequences of the surface equation are
\[
   s^2(1+4u^3)=K,qquad n=s W^3/(1-r).
\]
For \(r=-1,2,-3/2\), both \(K\) and \(1-r\) are 3-adic units. For every rational \(u\), \(v_3(1+4u^3)\le1\). This is immediate for 3-nonintegral \(u\), and for integral \(u\) follows from cube residues \(0,\pm1\) modulo 9. Since \(2v_3(s)+v_3(1+4u^3)=0\), we get \(v_3(s)\ge0\). The three respective scales \(W_3/W\) are \(5/3,-55/3,332/9\), up to sign. Hence \(v_3(W)\ge1\) and \(27\mid n\), contradicting cubefreeness.

At the last slope \(r=-2\), \(K=-5/3\) is a dyadic unit. The valuation \(2+3v_2(u)\) is never zero, so \(v_2(1+4u^3)\le0\), also at \(u=0\). Therefore \(v_2(s)\ge0\). Now \(S_3=4S\), \(W_3=\pm3W\), and \(n=sW^3/3\). Integrality of \(W_3\) gives \(v_2(W)\ge0\). If \(v_2(W)=0\), then the integer sum \(S_3\) is even while the integer difference \(W_3\) is odd. If \(v_2(W)>0\), then \(8\mid n\). This eliminates the last possibility.

The local arguments and the elliptic interpretation are paper steps. The algebraic identities have Lean certificates and the four Thue solutions have a reproducible PARI calculation. Cubefreeness matters. At \(n=456121449000\), the nontorsion point \((27189/2,-23661/2,-7371)\) triples on \(28z=-117(x+y)\) to the integral point \((421322,-516578,398034)\). The script checks the group multiplication and infinite order directly.
