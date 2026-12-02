# Division by three in the sum of three cubes

Let \(F(x,y,z)=x^3+y^3+z^3\) and let \(C_q(n)\) count ordered triples modulo \(q\) satisfying \(F=n\pmod q\). For \(q=3^k\), including \(q=1\), there is an exact identity

\[
C_{27q}(27n)=729\big(C_q(n)+2q^2\big).
\]

Exactly \(729 C_q(n)\) of those triples have all three coordinates divisible by three. Thus at every depth \(27q\ge3^5\) and every \(n\not\equiv 4,5\pmod 9\), the fraction of divisible triples is at least \(1/7\). It is exactly \(1/7\) at every such depth for \(n\equiv 3,6\pmod9\).

## Counting the triples

Write each coordinate as \(r+3t\), with \(r\in\{0,1,2\}\). Then

\[
(r+3t)^3=r^3+9(r^2t+3rt^2+3t^3).
\]

When \(r\ne0\), the polynomial in parentheses permutes the residues modulo every power of three. The difference of two values is the difference of their inputs times a factor congruent to \(r^2\pmod 3\). With one such coordinate fixed as the freely invertible one, every permitted target occurs equally often. At modulus \(9q\), every triple of initial digits other than \((0,0,0)\) that has the prescribed cube sum modulo nine has precisely \(27q^2\) lifts. The counts of such digit triples in classes \(0,1,\ldots,8\) are

\[
b=(6,6,3,1,0,0,1,3,6).
\]

For the target \(27n\) at modulus \(27q\), these primitive triples contribute \(6\cdot27(3q)^2=1458q^2\). For each solution at modulus \(q\) for \(n\), each of its three coordinates has nine choices after dividing out the common factor of three. This contributes the remaining \(9^3 C_q(n)\) triples. At any \(q=3^{k+2}\), an admissible \(n\) has \(3C_q(n)\ge q^2\) from a single digit triple. For \(n\equiv 3,6\pmod9\), there is exactly one digit triple and the excluded zero triple cannot contribute. Substituting gives the stated sharp proportion.

## The missing global assertion

Let \(N_n(H)\) count triples in \([-H,H]^3\) with **exact** cube sum \(n\). At height \(3H\), the number of exact triples for \(27n\) with three coordinates divisible by three is exactly \(N_n(H)\), by coordinatewise division. Thus a counterexample to the division implication in the reduction would have at least one integer triple for \(27n\), yet every such triple would miss a set occupying at least one seventh of the congruence solutions at every depth above. The finite-count calculation supplies no bound on their actual distribution.

There is also an adelic compatibility check. For every admissible nonzero \(n\), the integral adelic points on \(F=n\) include a point orthogonal to the Brauer group. Multiplication of the coordinates by three sends this point to \(F=27n\) with all three coordinates in \(3\mathbb Z_3\). The map is an isomorphism over \(\mathbb Q\) with integral inverse at every prime other than three, so it preserves Brauer–Manin orthogonality. It remains open whether the integer points meet this particular adelic condition in general. [Colliot-Thélène and Wittenberg, Theorem 4.1(a)](https://arxiv.org/abs/0911.3539)

## Exact density for a fixed target

Write a nonzero target as \(n=27^e m\) where \(27\nmid m\). At every \(q=3^h\) with \(h\ge 3+3e\), the normalized count and the divisible fraction are given by

\[
\frac{C_q(n)}{q^2}=2e+\frac{b_{m\bmod9}}3,\qquad
\frac{\#\{\text{divisible triples for }27n\bmod 27q\}}{C_{27q}(27n)}
=\frac{6e+b_{m\bmod9}}{6e+b_{m\bmod9}+6}.
\]

Indeed, at modulus at least 27 the zero digit triple contributes nothing to the count for \(m\). The primitive count gives the formula for \(e=0\), and each multiplication by 27 adds two to the normalized count. At target zero the normalized count at \(q=27^e\) is exactly \(1+2e\).

The Lean modules `CancellationCounts`, `PrimitiveCubeCounts`, `TernaryCancellationMass`, `SharpThreeCancellation`, and `ThreeAdicCubeDensity` prove the finite counts, the one-seventh inequality, its equality cases, and the stabilized formula.
