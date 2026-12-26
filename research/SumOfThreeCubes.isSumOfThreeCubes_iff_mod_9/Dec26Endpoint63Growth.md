# Growth of denominators under forward multiplication on a pair-sum plane

Fix \(0\ne n\in\mathbb Z\) and bounds \(C,G>0\). Let
\[
       P=(a,b,c)/D,\qquad a^3+b^3+c^3=nD^3
\]
run over rational points in primitive integral coordinates with \(D>0\), \(|a|,|b|,|c|\le CD\). Put \(S=a+b,\ W=a-b,\ g=\gcd(S,D)\). Assume \(g\le G,\ W\ne0\) and \(S(4nD^3-S^3)\ne0\). The pair sum is fixed along each individual orbit and varies with \(P\). Write \(D_m=D([m]P)\) in the pair-sum group, considering only affine outputs. Then for every fixed \(m\ge3\),
\[
                  D_m/D\longrightarrow\infty
                      \qquad(D\to\infty).
\]
The input \(W=0\) is two-torsion and would invalidate the assertion at odd indices. For \(m=2\), if \(c_2\) denotes the rational third coordinate of the doubled triple,
\[
             (D_2/D)^2(1+|c_2|)\gg_{n,C,G} D .
\]
For bounded outputs one can dispense with any bound on the multiplier. Writing \(c_m\) for the actual third coordinate, there is a constant \(c_0>0\) depending only on \(n,C,G\) such that
\[
          D_m(1+|c_m|)\ \ge\ (c_0 D)^{m^2/3}
                               \qquad\text{for every }m\ge2 .
\]
In particular bounded inputs and bounded outputs with denominator contraction force bounded initial denominator, even when the multiplier is allowed to vary freely. The theorem does not assume that the initial denominators are prime. The boundedness of \(g\) means that the denominator of the pair sum captures the common denominator up to a bounded factor.

The [prescribed old-prime deletions](Dec26Endpoint63LocalCube.md) can in fact be chosen with
\[
              D_m\asymp q^{(3m^2-1)/2}
                         \qquad(m\mid L)
\]
as the fresh prime \(q\) tends to infinity. Thus exact erasure of the selected old factors on those marks comes with large new factors. The implicit constants here depend on the fixed choices in the construction.

These are paper proofs. Lean checks the [denominator clearing, common factor bounds, tripling identity, exceptional cubic and discriminant](Dec26Endpoint63Growth.lean). We use division polynomials, Roth's rational approximation theorem, and Siegel's finiteness theorem for integral points on affine curves of positive genus.

## A pair of primitive arguments for the division forms

Put
\[
 J=4nD^3-S^3=3SW^2+4c^3,\quad
 \sigma=\gcd(c^3,J),\quad A=c^3/\sigma,\quad B=J/\sigma,\quad
 H=\max(|A|,|B|).
\]
Then \((A,B)=1\) and
\[
  \gcd(S,\sigma)\le |n|g^3,\qquad
  \sigma\le3|n|g^3 W^2,\qquad H\gg_{n,C,G}D .
\]
Indeed \(\gcd(S,c^3)\mid nD^3\), and \(\sigma\mid3SW^2\), proving the first two bounds. If \(|S|\ge D\), use \(\sigma(B-4A)=3SW^2\) and the second bound. If \(|S|<D\), use \(|J|\ge3D^3\) and \(|W|\le2CD\).

Use the short model after adjoining \(\sqrt S\),
\[
     \xi=-12c,\qquad \upsilon=36\sqrt S W,\qquad
     \upsilon^2=\xi^3+\beta,\qquad \beta=432J.
\]
For the triple scaled to level \(nD^3\) the pair sum is \(S\). Under this pointed isomorphism the output coordinates in that scale are \(S\), \(\upsilon_m/(36\sqrt S)\), \(-\xi_m/12\) for the sum, difference and third entry. Divide by \(D\) to recover the original scale.

Recall the [standard polynomials](https://ocw.mit.edu/courses/18-783-elliptic-curves-fall-2025/mit18_783_f25_lec05.pdf#page=10)
\[
               \xi_m=\phi_m/\psi_m^2,\qquad
               \upsilon_m=\omega_m/\psi_m^3.
\]
For weights \((1,3/2,3)\) on \((\xi,\upsilon,\beta)\) their weights are \(m^2,(m^2-1)/2,3m^2/2\) for \(\phi_m,\psi_m,\omega_m\) respectively, by the recurrences. The polynomials are reduced to degree at most one in \(\upsilon\). For odd \(m\), write \(\omega_m=\upsilon\eta_m\). For even \(m\), write \(\psi_m=\upsilon h_m\). The univariate polynomials \(\psi_m\) in the odd case and \(h_m\) in the even case have leading coefficients \(m\), of degrees \((m^2-1)/2\) and \((m^2-4)/2\) respectively in \(\xi\). For \(\beta\ne0\), their roots are simple, the distinct abscissas of nonzero \(m\)-torsion modulo sign, omitting two-torsion in the even case. At a zero of the full \(\psi_m\), both \(\omega_m\) and \(\phi_m\) are nonzero, since multiplication maps to infinity with poles of orders three and two there, respectively. Equivalently, these facts follow by separability of multiplication and the degree and leading coefficient formulas. [Division polynomial properties](https://www.numdam.org/item/JTNB_2014__26_3_595_0.pdf#page=4)

We use two elementary consequences for binary forms.

* Two fixed integral homogeneous binary forms with no common projective zero have values of bounded gcd at primitive integer arguments. Apply the one-variable Bézout resultants in both affine charts.
* For a nonzero binary form \(U\) of degree \(k\) over \(\mathbb Q\) with root multiplicities at most \(e\), at all primitive pairs with \(U(A,B)\ne0\) one has
  \[
                      |U(A,B)|\gg_{U,\epsilon} H^{k-2e-\epsilon}.
  \]
  Away from small real neighborhoods of the roots use compactness after dividing by \(H^k\). Near a real root work in a chart with denominator comparable to \(H\). A rational root has distance at least a constant times \(1/H\), and an irrational root at least a constant times \(H^{-2-\epsilon/e}\) by [Roth's theorem](https://www.math.brown.edu/dabramov/MA/s1516/254/MA254.pdf#page=3). The remaining factors stay bounded away from zero.

## A size bound uniform in the multiplier

Over \(\overline{\mathbb Q}\) transport the short model by \((\xi,\upsilon)\mapsto(\xi/\beta^{1/3},\upsilon/\beta^{1/2})=Q\) to \(v^2=u^3+1\). Now
\[
       u(Q)^3=-4A/B,\qquad
       u([m]Q)^3=\frac{-4c_m^3}{4n-(S/D)^3}.
\]
Use absolute logarithmic heights. The first identity gives \(h(u(Q))\ge(\log H-\log 4)/3\). For the second, both \(D_m c_m\) and \(D_m S/D\) are integers, and \(|S/D|\) is bounded. Hence
\[
              h(u([m]Q))\le\log(D_m(1+|c_m|))+O_{n,C}(1).
\]
The [canonical height comparison on the fixed curve](https://www.math.brown.edu/johsilve/AECHome.html) gives \(h(u([m]Q))=m^2 h(u(Q))+O(m^2)\) with an absolute constant. Since \(H\gg D\), these inequalities give the claimed uniform estimate. For fixed multipliers at least three the rest of the argument removes the dependence on the real size of the output.

## Odd multipliers

Set \(t=(m^2-1)/2\). Both \(\psi_m^3,\eta_m\) are weighted polynomials of weight \(3t\) in \(\xi,\beta\). Thus they are homogeneous degree \(t\) forms in \(\xi^3,\beta\). Write
\[
                 \psi_m^3=\sigma^t U(A,B),\qquad
                 \eta_m=\sigma^t V(A,B).
\]
The constants \(-12\) and \(432\) have been included in \(U,V\). These forms have no common projective zero. For \(\beta\ne0\) this follows from the torsion calculation, since \(\upsilon\ne0\) at nontrivial odd torsion. At \(\beta=0\) the leading term of \(\psi_m\) is nonzero when \(\xi\ne0\). The multiplicities of the roots of \(U\) are at most three, by the simple-root statement before cubing. Passing from \(\xi\) to \(\xi^3\) at zero can only decrease the multiplicity.

The output pair has sum \(S/D\) and difference \(W V/(D U)\). Thus
\[
             \frac{D_m}{D}\ge
             \frac{|U|}{\gcd(g U,W V)}
             \gg_m\frac{|U|}{g\gcd(U,W)}.
\]
This follows by clearing both rational numbers with a common denominator. It follows that \(D_m\gg H^{t-6-\epsilon}\) when \(m\ge5\). Since \(t\ge12\), this proves the assertion for those indices.

### The borderline index three

Now \(\psi_3=3\xi(\xi^3+4\beta)\), so \(U\) is a nonzero constant times \(A(B-A)^3\). Suppose \(D_3/D\) stayed bounded along a sequence with \(D\to\infty\). Then
\[
             D\ll H\ll |U|\ll\gcd(U,W)\le |W|\ll D.
\]
Here \(A\ne0,\ B-A\ne0\) are integers because the output is affine. The product bound forces \(|A|\asymp D\) and \(B-A=O(1)\): if \(|A|<H/2\), then \(|B-A|\ge H/2\), contradicting \(|U|\ll D\). Thus \(B-A\) lies in a fixed finite set of nonzero integers. The two quotients by \(\gcd(U,W)\) are bounded integers, so \(W/A\) belongs to a fixed finite subset of \(\mathbb Q^\times\).

We also have \(\sigma\asymp D^2\). Indeed \(\max(|J|,|c|^3)\gg D^3\) by the same two cases \(|S|<D\) and \(|S|\ge D\) used above, now using \(|W|\asymp D\). Hence \(W^2/\sigma\) is bounded above and below by positive constants and has bounded denominator since \(\sigma\mid3SW^2\) and \(\gcd(\sigma,S)\) is bounded. This is another finite set. It follows that \(\lambda=c/W\) belongs to a finite set by cubing, since \(\lambda^3=A\sigma/W^3\). So does the nonzero number
\[
               \delta=S+\lambda^3 W
                      =\frac{\sigma(B-A)}{3W^2}.
\]
Write \(u=\lambda^3\). Substitution gives
\[
      4n D^3=(\delta-uW)^3+3\delta W^2+uW^3 .
\]
The binary cubic obtained by homogenizing the right side has discriminant \(-108\delta^6(4u^2+1)\ne0\). This includes \(u=\pm1\) when the dehomogenized polynomial is quadratic. Thus the projective plane cubic is smooth and has genus one. [Siegel's theorem](https://www.math.brown.edu/dabramov/MA/s1516/254/MA254.pdf#page=3) gives only finitely many integer pairs \(D,W\) for each of the finite choices. This contradiction proves the assertion for three.

## Even multipliers

Let \(T=36^4 S^2 W^3 h_m^3\). Now the output difference is \(\omega_m/(D T)\). We use the two forms
\[
       27 T^2=S\sigma^{m^2-1} U(A,B),\qquad
       27\omega_m^2=\sigma^{m^2} V(A,B).
\]
Indeed \(U=36^8(B-4A)^3\) times the degree-\((m^2-4)\) form given by \(h_m^6\), since \(\sigma(B-4A)=3S W^2\). The two forms have no common projective root by the same torsion and leading-term tests. The factor \(B-4A\) corresponds to two-torsion and has multiplicity three. The other factors have multiplicities at most six, by the simple roots of \(h_m\). Clearing the pair gives
\[
  \left(\frac{D_m}{D}\right)^2
     \ge \frac{T^2}{g^2\gcd(T^2,\omega_m^2)}
     =\frac{|S U|}{g^2\gcd(S U,\sigma V)}
     \gg_m \frac{|U|}{g^2\sigma}.
\]
Consequently \(D_m^2\gg H^{m^2-13-\epsilon}\) for \(m\ge4\), since \(\sigma\ll D^2\). At four the exponent is \(3-\epsilon\), which suffices.

For \(m=2\) use \(\gcd(S,\sigma V)\ll1\). In fact \(S/\gcd(S,\sigma)\) divides \(B-4A\), which is coprime to \(V\) up to a bounded resultant. Thus \(\gcd(S U,\sigma V)\ll |U|\) and \((D_2/D)^2\gg |S|\). When \(|S|\le\delta D\) for a sufficiently small positive constant \(\delta=\delta(n,C)\), we have \(|c|\asymp D\) from the level equation. The duplication formula
\[
          \xi_2=\frac{9\xi^4}{4\upsilon^2}-2\xi
\]
then gives \(|\xi_2|\gg D^2/|S|\): the first term has at least that size and dominates the second for small enough \(\delta\). Hence \(|c_2|\gg D/|S|\). When \(|S|>\delta D\) the first estimate suffices. This proves the stated alternative.

## Sharp size for the tangent construction

In the [local cube construction](Dec26Endpoint63LocalCube.md) impose one more open condition on the center. Its tangent plane must miss the three geometric affine points with \(a=b,\ c=0\) on the fixed surface. The criterion is the nonvanishing of three nonzero polynomials in the center, so the same generic selection works. Now \(a,b,c,D\) denote the four binary cubics parametrizing this tangent. For any \(m\mid L\) use the odd formulas. After multiplication by fixed constants, homogeneous coordinates of the image are
\[
       \left((S\psi_m^3+W\eta_m)/2,\
       (S\psi_m^3-W\eta_m)/2,\
       -\phi_m\psi_m/12,\ D\psi_m^3\right).
\]
They have degree \(3(1+3t)\) and no common geometric zero.

* At \(D=0\) the boundary point is nontorsion by the center choice. It has \(S\ne0\), and \(\psi_m\ne0\).
* At \(D\ne0\) a common zero requires \(\psi_m=0\). If \(J=0\), this forces \(c=0\), hence \(W=0\) since \(S\ne0\). This is the new exclusion. If \(J\ne0\), at odd torsion we have \(W\eta_m\ne0\).

Thus at primitive integer parameters the common content is bounded by a fixed resultant. In the prime-producing lattice the original binary parameter pair is primitive, since it is primitive at the fixed lattice primes and the remaining substitutions are unimodular locally, with a prime cubic value. Choose the limiting real ray to avoid the finitely many roots of the displayed fourth coordinates for all \(m\mid L\). Indeed replacing the second basis vector by itself plus an integer multiple of the first varies the ray through infinitely many choices while retaining the local prescriptions. At parameter height \(T_0\), the fourth coordinate has size \(\asymp T_0^{3(1+3t)}\), while \(q\asymp T_0^3\). This proves the claimed size \(D_m\asymp q^{1+3t}\).
