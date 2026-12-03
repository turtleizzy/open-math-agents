# Two unconditional size bounds for rational chord slopes

Let \((x,y,z)\in\mathbb Z^3\), \(n=x^3+y^3+z^3\), and suppose the inverse chord equation has a finite reduced rational slope \(k=P/Q\), \(Q>0\). That equation is
\[
 (x-y)Q^3+3zPQ^2+3(x+y)P^3=0.
\]
Write \(r=x+y\), \(m=z+3r k^2\), \(T=\max(|P|,Q)\). The inverse lattice theorem gives integers \(m,\rho,L\) with
\[
 3r=Q^2\rho,\qquad x-y=-P L,\qquad 3z=QL-\rho P^2,
 \qquad 3m=QL+2\rho P^2.
\]
Hence \(Q_k(r,m)=r^3-9k^2rm^2+4m^3=4n\). Call a level hard if it is \(3\) or \(6\pmod9\). All counts below are for distinct levels. [Exact lattice and reconstruction](MixedResolventRationalSlopes.lean)

**Unbounded slope height.** For \(X,M\ge2\), the number of hard \(0<n\le X\) having an endpoint as above with \(|m|\le M\) is
\[
 \ll (X+M^3)^{2/3}\log^2(2X+2M^3).
\]
This holds for noncubefree levels as well, with arbitrarily large endpoint coordinates. For \(M\ll X^{1/3}\) its power of \(X\) is optimal. The lower bound for every one of the two hard classes is \(\gg X^{2/3}\log X\), even on the integral-slope subfamily. In particular, \(M=o(\sqrt X/\log X)\) covers a zero-density set of hard levels. [Integral slopes giving the lower bound](mixed_terminal_global_density.md)

**Unbounded mixed-coordinate height.** The number of cubefree hard \(0<n\le X\) having a slope \(|P|\le U, Q\le V\) is
\[
 \ll UV\log^2(2X)+X^{2/3}\log(2X)\log(2U+2V)\qquad(U,V\ge1).
\]
In particular \(T=o(\sqrt X)\) covers a zero-density set of cubefree hard levels, using the refinement below. Universally bounding either of the two independent sizes by \(n^{1/2-\delta}\), for fixed \(\delta>0\), therefore misses almost every cubefree hard level. The individual size bounds give no contradiction when both are large. The final section records a conclusion for unbounded simultaneous sizes conditional on Vojta's conjecture. The counting and conditional arguments are on paper. [Lean universal irreducibility and discriminant](mixed_terminal_global_thue.lean)

## Integer gaps for the first bound

Put \(Z=X+M^3\) and \(H=Z^{1/3}\). The lattice identity gives
\[
 108(n-m^3)=\rho\left[(Q^3\rho)^2-(9mP)^2\right].
\]
Hard levels exclude \(n=m^3\), \(\rho=0\), and \(m=0\) (the last gives \(4n=r^3\)). The case \(P=0\) gives \(4n=r^3+4m^3\), so it contributes \(O(MH)\) levels. For the remaining cases put \(A=|\rho|\), \(s=Q^3 A\) and \(w=|9mP|\). Then \(w\) and \(s\) are distinct positive integers. Consequently
\[
 Q^3 A^2\le108Z,\qquad |w-s|\le108 Z/(Q^3A^2),\qquad
 w\le s+\sqrt{108Z/A}.
\]
Each \(w\) allows at most \(O(\tau(w))\) choices for \((m,P)\). Fixing the sign of \(\rho\), each such choice gives at most one level. We can forget all congruence restrictions for this upper bound.

If \(Q^2A\le H\) then \(s\le\sqrt{Z/A}\), and \(\sum_{w\le C\sqrt{Z/A}}\tau(w)\ll\sqrt{Z/A}\log(2Z)\). Summing over \(A\le H/Q^2\), then \(Q\le\sqrt H\), costs \(O(Z^{2/3}\log^2(2Z))\).

Otherwise put \(J=Q^2A/H>1\), so \(s=QHJ\) and \(W=108Z/(Q^3 A^2)=108QH/J^2\). If \(J\le Z^{1/30}\), then \(W\gg\sqrt s\). By pairing divisors around \(\sqrt w\), the sum of \(\tau(w)\) on this interval is at most \(O(W\log(2Z)+\sqrt s)=O(W\log(2Z))\); here \(W=O(s)\). For every \(K\ge1\),
\[
 \sum_{Q^2 A>KH} W
 \ll \sum_Q \frac{Z}{Q^3}\min\left(1,\frac{Q^2}{KH}\right)
 \ll \frac{Z}{KH}\log(2KH).
\]
For \(1<J\le Z^{1/30}\) use \(K=1\). For \(J>Z^{1/30}\) the nonzero difference ensures at most \(2\lfloor W\rfloor\) integers \(w\), and \(w\ll Z\) by the above bounds. Here the elementary pointwise bound \(\tau(w)\ll Z^{1/60}\) is absorbed by taking \(K=Z^{1/30}\). This proves the first assertion.

## Uniform cubic Thue inequalities for the second bound

The integral binary form
\[
 G_{P,Q}(A,B)=(Q^6-4P^6)A^3+12P^4 Q A^2B+15P^2Q^2AB^2+4Q^3B^3
\]
takes the value \(108n\) at \((A,B)=(\rho,L)\). Indeed it is the previous lattice cubic after expanding. Its discriminant is
\[
 \Delta_{P,Q}=108Q^{12}(27P^6-4Q^6).
\]
The form is irreducible over \(\mathbb Q\) for every rational slope. Its two variables are an invertible rational linear change in \(Q_{P/Q}(r,m)\), up to an overall scalar. If \(Q_k(r,1)=0\), the endpoint with this \(r\) and \(m=1\) has three cubes summing to zero and \(x+y=r\ne0\). Fermat's theorem for exponent three forces \(z=-r\). Since \(z=1-3rk^2\), substitution gives \(r^3-3r+1=0\), impossible by the rational-root theorem. The cubic is monic so no root occurs at infinity. [Lean irreducibility for all rational slopes](mixed_terminal_global_thue.lean)

If \(n\) is cubefree, the greatest common divisor \(g\) of the binary inputs has \(g^3\mid108n\) and thus \(g\mid6\). It suffices to bound primitive pairs with nonzero form of absolute value at most \(108X\). The proof of Thunder's Lemma 2, pp. 241–242, bounds these by
\[
 O\big(\log^2(2X)+X^{2/3}|\Delta_{P,Q}|^{-1/6}\log(2X)\big)
\]
with an absolute constant. This estimate allows unrestricted coordinate heights. [Thunder, *The number of solutions to cubic Thue inequalities*](https://matwbn.icm.edu.pl/ksiazki/aa/aa66/aa6634.pdf)

The sum of \(|\Delta_{P,Q}|^{-1/6}\) in the rectangle is \(O(\log(2U+2V))\). Write \(c=(4/27)^{1/6}\). For fixed \(Q\) and \(0\le P\le2Q\), the nearest integer to \(cQ\) contributes \(O(Q^{-2})\) since \(27P^6-4Q^6\) is a nonzero integer. For the other integers use \(|27P^6-4Q^6|\gg Q^5 |P-cQ|\), and sum the sixth-root reciprocals, obtaining another \(O(Q^{-2})\). For \(P>2Q\), use \(|\Delta_{P,Q}|^{-1/6}\ll Q^{-2}/P\). Negative numerators double the bound. Summing over \(Q\) proves the rectangle assertion.

To remove the logarithmic loss at \(U=V=o(\sqrt X)\), assume first \(T\le\sqrt X\). Mark slopes with \(Q<X^{.49}\) or \(||P|-cQ|<X^{.1}\). Their number is \(O(X^{.99}+X^{.6})\); summing Thunder over these is \(o(X)\) by the preceding discriminant sum. Outside this set \(|\Delta|\gg Q^{17} ||P|-cQ|\gg X^{8.43}\). Akhtari's Theorem 1.1 for irreducible degree three bounds the primitive count by an absolute constant for \(108X\ll |\Delta|^{1/8-1/1000}\). The inequality holds here for sufficiently large \(X\). Consequently a square \(|P|,Q\le T\le\sqrt X\) covers \(O(T^2)+o(X)\) cubefree levels, uniformly. [Akhtari, *Representation of small integers by binary forms*, Theorem 1.1](https://doi.org/10.1093/qmath/hav026)

For any one fixed denominator \(Q\), an independent bound \(O_Q(X^{2/3}\log(2X))\) holds with unbounded \(P\) and unbounded coordinate heights. Apply the integral-slope proof to the monic pencil \(X^3-9P^2X+4Q^3\), after scaling the first Thue coordinate by \(Q\) and the value by \(Q^3\). The geometric group remains \(S_3\), since the cubic has no rational-function root and its discriminant has six simple roots. The three functions \(X,X-3P,X+3P\) now have product \(-4Q^3\). The finite denominators in the logarithmic balancing cost are consequently bounded by powers of the **fixed** \(4Q^3\). Every root has a Laurent expansion \(P y(1/P^3)\), so the same rotation argument makes each nonconstant convergent norm of degree at least three. The possible constant norms form a finite set of primitive values depending on \(Q\), which already suffices for counting. The constants in this approach have no asserted uniformity as \(Q\) varies. [Original integral-slope proof and its external height input](mixed_terminal_global_density.md)

## Conditional power saving without either height restriction

Assume Vojta's conjecture for rational points on smooth projective varieties over \(\mathbb Q\), with ordinary counting function, a reduced simple normal crossings divisor, and \(S=\{\infty\}\). Then for every \(\epsilon>0\), at most \(O_\epsilon(X^{8/9+\epsilon})\) cubefree hard positive levels up to \(X\) have a terminal triple with any rational chord slope. This conditional statement concerns the particular inverse equation. It does not restrict general integral triples. We use the conjecture only on one resolved surface and, to treat its exceptional locus, on smooth curves of positive genus. In counting-function form it asserts \(h_{K+D}\le N_D+\eta h_A+O(1)\) off a proper closed set, for any \(\eta>0\) and an ample height \(h_A\). [Vojta, *Diophantine approximation and Nevanlinna theory*, §24](https://math.berkeley.edu/~vojta/cime/cime.pdf)

Let \(Y\) be the inverse equation in \(\mathbb P^1_{P:Q}\times\mathbb P^2_{x:y:z}\). Its defining form has bidegree \((3,1)\). The three linear coefficients never vanish simultaneously, so \(Y\) is a smooth projective line bundle in the sense of a \(\mathbb P^1\)-bundle. Denote the two hyperplane pullbacks from \(\mathbb P^1,\mathbb P^2\) by \(f,H\). Adjunction gives \(K_Y=f-2H\). Write \(D\) for the pullback of the boundary Fermat cubic, so \(D\sim3H\). For finite \(k\), its fiber points have \(m\ne0\), and \(m=1\) gives the affine cubic curve \(r^3-9k^2r+4=0\). It is smooth by its two partial derivatives, and geometrically irreducible since a rational-function root over \(\mathbb C(k)\) would be a polynomial dividing 4. Over \(k=\infty\), the only boundary point is \(O=([1:0],[1:-1:0])\). The universal irreducibility above also shows that \(O\) is the only rational boundary point on \(Y\).

Take \(b=1/k\), \(v=z/x\) near \(O\). These are regular local coordinates by the inverse equation, whose coefficient of \(y\) is nonzero there. The three branches above \(b=0\) are unramified with parameter \(b\). The expansions follow by setting \(r=k y\) in \(Q_k(r,1)=0\), whence \(y^3-9y+4b^3=0\). On the central branch \(r=4b^2/9+O(b^5)\), so \(v=2b+O(b^2)\). On the two others \(r=\pm3/b+O(b^2)\) and \(x\sim\pm9/b^4\). The exact expression \(v+b=(br-1)/(2x)\) gives
\[
 v=-b+c_\pm b^4+O(b^5),\qquad c_+=1/9,\quad c_-=2/9.
\]
Thus the three branches are smooth; the two with tangent \(v=-b\) have contact order four. Blow up \(O\), followed by the three successive common points of these two strict transforms. At each of the last three centers the previous exceptional curve is transverse to the branches (\(b\) remains a local branch parameter). The first blowup separates the central branch and the fourth separates the other two, producing simple normal crossings on the resolved pair \((\widetilde Y,\widetilde D)\) with reduced total boundary. At each center the then-reduced boundary has total multiplicity three, counting the most recent exceptional after the first blowup. Thus, writing \(E_i^*\) for the total transform of the exceptional curve from step \(i\),
\[
 K_{\widetilde Y}+\widetilde D=\pi^*(K_Y+D)-\sum_{i=1}^4 E_i^*\sim\pi^*(H+f)-\sum E_i^*.
\]

For cubefree \(n\), the endpoint coordinates form a primitive triple. Their boundary counting function at finite places equals \(\log|n|+O(1)\). Reduced total boundary is bounded by \(\pi^*D\), hence its counting function has the same upper bound. A prime \(p>3\) dividing \(Q\) cannot divide \(n\). Indeed the lattice form modulo \(p\) gives \(108n\equiv-4P^6\rho^3\); if \(p\mid n\), then \(p\mid\rho\) and the lattice form gives \(p^3\mid108n\). Each \(E_i^*\) is bounded by both pullbacks \(\pi^*D\) and \(\pi^*(k=\infty)\), because all centers lie on the strict boundary and over infinity. Functoriality of local heights therefore bounds the finite-place contribution of \(E_i^*\) by \(\sum_p\min(v_p(n),v_p(Q))\log p+O(1)=O(1)\). This also controls the two small primes since \(v_p(n)\le2\). At the real place every individual exceptional contribution is at most \(\log^+ |k|+O(1)\) by comparison to the base fiber. On the region where \(|k|\) is large and the first blown-up coordinate \(v/b\) stays a fixed positive distance from \(-1\) near the central branch, the last three exceptional contributions are bounded absolutely. One may take an ample height \(h_A\ll h_H+h_f+O(1)\) away from the boundary, by taking a sufficiently high pullback of \(H+f\) and subtracting effective exceptional divisors with suitable positive coefficients.

Use the first unconditional estimate for \(|m|\le X^{4/9}\). Otherwise \(4n/m^3=O(X^{-1/3})\). On bounded \(|k|\), the rescaled identity \((r/m)^3-9k^2(r/m)+4=4n/m^3\) keeps \(|r/m|\) bounded above and away from zero, uniformly on any fixed compact interval of slopes. Therefore \(h_H=\log|m|+O(1)\) there, since \(r=x+y\) and all three coordinates are given by fixed-degree formulas in \(r,m,k\). There is no unbounded exceptional correction. Also \(|r|\ge Q^2/3\) by the lattice. Vojta's inequality yields
\[
 |m|T\ll_\epsilon X^{1+\epsilon},\qquad Q^3\ll_\epsilon X^{1+\epsilon}.
\]

For large \(|k|\), the three rescaled real roots have separations \(\gg |k|\). One is central; its normalized ratio \(\lambda=rk^2/m\) is arbitrarily close to \(4/9\) as the fixed lower cutoff on \(|k|\), and then \(X\), increase. This follows from the distance product, giving distance \(O((X/|m|^3)|k|^{-2})\) from the nearest root. On that branch
\[
 x/(mk)=-3/2+3\lambda+O(|k|^{-3}),\qquad z/m=1-3\lambda.
\]
Thus \(|x|\asymp|m k|\), and \(v/b\) stays near 2. Only the first exceptional term costs \(\log|k|+O(1)\). Consequently \(h_H+h_f-\sum h_{E_i^*}\ge\log(|m|T)-O(1)\). Also \(|m|\gg |r| k^2\gg P^2\), giving \(|m|T\gg Q^3\). On each outer branch \(|r|\asymp |m k|\), \(|x|\asymp |m||k|^4\); this follows from \(x=(r-3mk)/2+3rk^3\). Subtract all four possible \(\log|k|\) losses and obtain the same lower bound. Here \(|m|T\asymp |r|Q\gg Q^3\). In both cases \(h_H+h_f\ll\log(|m|T)+O(1)\), so \(\eta h_A\) can be absorbed for arbitrarily small \(\eta\). This proves the two displayed size estimates on all three branches, outside Vojta's exceptional set.

For \(|m|>X^{4/9}\), these estimates give \(|P|\le T\ll_\epsilon X^{5/9+\epsilon}\) and \(Q\ll_\epsilon X^{1/3+\epsilon}\). Apply the rectangular Thue estimate. Together with the small-\(m\) contribution \(O(X^{8/9}\log^2(2X))\), this yields the specified power saving off the exceptional locus.

**Exceptional curves.** Its image in \(Y\) consists of finitely many curves and points. Ignore curves on the boundary, and components lacking a geometrically irreducible rationally defined component, which contribute at most finitely many rational points through intersections. The map \(Y\to\mathbb P^2\) is finite, since no projective endpoint makes the inverse cubic identically zero in \((P,Q)\). On a fixed rational curve with a rational point on the normalization, write its endpoint as three integral binary forms of degree \(d\ge1\) with no common geometric zero. Their gcd on coprime parameter pairs divides a fixed integer by the homogeneous Bézout identity. Thus the degree-\(3d\) boundary form \(G\) takes values \(e^3n\) with \(e\) in a fixed finite set. If \(G\) has at least three distinct geometric roots, its squarefree part \(J\) satisfies \(0<|J|\ll |G|\) at each pair, by taking primitive integral irreducible factors. The fixed nonzero-discriminant binary-form estimate counts \(O(X^{2/\deg J})\) parameter pairs, including when \(J\) is reducible. If two roots are quadratic conjugates, their multiplicities are equal and divisible by three since their sum is \(3d\). This permits only finitely many cubefree values up to the fixed scalars. Any rational root must map to the singularity \(O\), and its local intersection multiplicity is at least three since \(D\) has multiplicity three at \(O\). If all roots are rational and there are at most two, cubefreeness bounds each nonzero linear factor independently, giving finitely many values. [Stewart and Xiao, Lemma 2.1](https://arxiv.org/pdf/1605.03427)

For a fixed positive-genus normalized curve \(C\) with a rational base point, the reduced pullback \(D_C\) of the boundary support is nonempty. It satisfies \(N_{D_C}\le\log X+O(1)\) by functoriality. The divisor \(K_C+D_C\) has positive degree. Choose it as the ample divisor in Vojta's inequality on the curve. This bounds an ample height by \(O(\log X)\) up to finitely many exceptional points. Under the Abel–Jacobi embedding the canonical height is likewise \(O(\log X)\); the Mordell–Weil lattice therefore gives \(O((1+\log X)^{r/2})\) points for its fixed rank \(r\). Curves with no rational point on the normalization contribute at most finitely many singular points. This handles the full exceptional set and completes the conditional deduction.
