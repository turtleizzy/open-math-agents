# Descending the linear and quartic identities over the real cubic field

Put \(K=\mathbb Q(u)\), \(u^3=2\). The degree-one identity
\((t+1)^3+(t-1)^3+(-ut)^3=6t\) already works over this field. Over the rationals Vaserstein's Proposition 3 and Lemma 5 constrain polynomial representations of a linear target. [Vaserstein, *Sums of cubes in polynomial rings*](https://doi.org/10.1090/S0025-5718-1991-1052104-3)

## Fixed-coordinate trace of the quartic identity

Use the coordinates \(A,B,C\) of [QuarticSubfieldDescent.lean](QuarticSubfieldDescent.lean), with \(r=6u\). Fix \(n\in\mathbb Q^\times\), \(k=n/6^8\), and choose \(\lambda,t\in K\) with \(\lambda^3rt=k\). If \(\lambda C\) is rational, then \(\lambda\) is rational.

Indeed, write \(v=\lambda^{-2}\). Substitution gives
\[
\lambda C=24kv-(k^3/36)v^4.
\]
If \(v\) has degree three, its minimal polynomial divides \(T^4-\alpha T+\beta\), where \(\beta\in\mathbb Q\) and \(\alpha=864/k^2=6h^2\), \(h=12/k\). The fourth root \(s\) is rational. The cubic factor is
\(T^3+sT^2+s^2T+s^3-\alpha\). Its constant term gives
\(w^2=\alpha-s^3\) with \(w=N_{K/\mathbb Q}(\lambda^{-1})\ne0\).
Its discriminant is \(-16s^6+40\alpha s^3-27\alpha^2=-3y^2\) for a rational \(y\). The last assertion follows by change of basis from the discriminant \(-108\) of \((1,u,u^2)\). These identities give
\[
V^2=1+4U^2+12U^4,\qquad U=w/(3h),\quad V=y/(6h^2).
\]
Hence \((12U^2,12UV)\) lies on \(E: Y^2=X^3+4X^2+12X\) with \(X>0\).

A rational 2-isogeny descent gives \(E(\mathbb Q)=\{O,(0,0)\}\). For \(E\) the squareclasses of the descent image are among \(1,2,3,6\), using positivity of the quadratic factor. The class 3 occurs at the 2-torsion point. The class 2 would require \(W^2=2A^4+4A^2B^2+6B^4\) with coprime \(A,B\), impossible modulo 16. For \(E':Y^2=X^3-8X^2-32X\) the classes are among \(1,-1,2,-2\) and \(-2\) occurs. The class \(-1\) would require \(W^2=-A^4-8A^2B^2+32B^4\). An odd \(A\) fails modulo 8. For \(A=2v\), \(B\) odd, divide by 16 to get a square congruent to 2 or 7 modulo 8. The rank formula gives \(2^{\operatorname{rank}}=2\cdot2/4=1\). At good primes 5 and 11 the point counts are 6 and 8, so rational torsion has order 2. [Dixit, Murty and Pathak, §2](https://www.imsc.res.in/~anupdixit/rankproblem.pdf)

This excludes degree-three \(v\). As \(K\) has no quadratic subfield, \(\lambda^2\in\mathbb Q\) implies \(\lambda\in\mathbb Q\). Now \(t\in u^2\mathbb Q\), both \(\lambda A,\lambda B\) belong to \(u^2\mathbb Q\), and their conjugates lie on one line through the origin of the affine \((A,B)\)-plane. On a smooth fixed-third-coordinate Fermat cubic, three collinear points sum to the identity when a rational flex is used as origin. The scalar descent and arithmetic identities and modular exclusions in this proof are separately checked in Lean. The elliptic and number-field arguments are mathematical deductions.

## Asymmetric trace of the linear identity

Choose \(\eta,t\in K\) such that \(6\eta^3t=n\) and \(x=\eta(t+1)\in\mathbb Q\). A degree-three \(\eta=A+Bu+Cu^2\) has minimal polynomial \(T^3-xT^2+n/6\). Its second elementary symmetric coefficient gives \(A^2=2BC\). For \(B\ne0\) this conic is parametrized by
\[
\eta=q(2rs+2r^2u+s^2u^2),\quad x=6qrs,\quad
n=-24q^3(2r^3-s^3)^2,
\]
where \(q\ne0\), \(r,s\) are coprime integers and \(r\ne0\). For \(B=0\) one has \(A=0\), so \(x=0,t=-1\), and the third coordinate \(u\eta\) is rational. The three conjugates are collinear. Rational \(\eta\) gives a point with two rational coordinates and forces the third to vanish or to be a rational multiple of \(u\). In the latter case the three conjugates again lie on a line.

Set \(H=(s/r)^3\), \(D=H^2+5H+13\). Up to swapping its two coordinates, the trace in the elliptic group of the conjugate pair in the fixed-\(x\) plane is
\[
Y=\frac{2qr^2(H^3-6H^2-69H-89)}{3D},\qquad
Z=-\frac{2qr^2(H^3+21H^2+66H+19)}{3D}.
\]
For the derivation divide all coordinates by \(qr^2\), put \(a=s/r\), and denote the remaining pair by \((y,z)=(2a-4u-2a^2u^2,\;2a^2-4au+2u^2)\). The conic \((y+z)(l y+bz+c)+d=0\) uses
\[
\begin{split}
l&=a^3+3a+1,\quad b=a^4-a^3+a-4,\\
c&=-2(a^3+1)(a^3-3a+4),\quad
d=-12(a+1)(a^3+4)(a^3+1).
\end{split}
\]
It contains the three conjugates and passes doubly through the flex \((1:-1:0)\). The residual intersection has \(y+z=-18(H+1)(H+4)/D\). Substitution gives the displayed pair. Conic sections on a cubic are linearly equivalent to six copies of the flex, hence the residual intersection is the negative of the trace. Swapping the coordinates negates on this Fermat cubic. These computations hold as identities of rational functions and specialize by properness on every smooth rational fiber, including any accidental tangency. Singular fibers over rational \(a\) occur only for \(a=-1\). There the displayed triple is a cube with a cancelling pair. [LinearCubicFieldTrace.lean](LinearCubicFieldTrace.lean)

For an integral specialization put \(D_h=s^6+5s^3r^3+13r^6\). This positive odd integer is prime to \(r\). For \(p^e\parallel D_h\), \(p\ne3\), reduce the numerators modulo \(D_h\) using the checked remainder identities. A common zero with the first numerator would force \(H=2\) and \(D(2)=27\) in \(\mathbb F_p\), impossible. Thus \(v_p(q)\ge e\), and \(v_p(n)\ge3e\). At 3, if \(3\mid D_h\) then \(v_3(D_h)=2\) by the checked primitive residue table modulo 27. It follows that \(D_h\le9\) whenever \(n\) is cubefree. Since \(4D_h=(2s^3+5r^3)^2+27r^6\), this forces \(r=\pm1\) and \(s=-r\), the singular case. For any fixed nonzero integer \(n\), if \(h^3\) is its largest positive cube divisor, the bound \(D_h\le9h\) gives a finite explicit list of \(r,s\), followed by the one rational-cube test for \(q\). This classification concerns the displayed trace itself. Multiples of that trace can have different arithmetic.
