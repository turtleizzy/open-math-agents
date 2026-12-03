# A bounded rational return on every hard level

For every integer \(k\) prime to three, there exist integers \(D,a,b,c\) such that
\[
 3\nmid D,\quad a^3+b^3+c^3=3kD^3,\quad
 |D|\le 10^{462}(1+|k|)^{23},\quad
 \max(|a|,|b|,|c|)\le10^{462}(1+|k|)^{24}.
\]
In particular \((a/D,b/D,c/D)\) is an ordinary rational representation of the prescribed level. The explicit bound allows other primes in its denominator. The theorem `ThreeCubesResearch.BoundedThreeReturn.hard` proves the four simultaneous witness bounds in Lean. Its corollary `exists_positive` uses a positive denominator and the formal conjecture's own integer representation predicate. [Bounded return](BoundedThreeReturn.lean)

Negation lets us assume \(k\equiv1\pmod3\). Choose \(u\) from \(1,13,19,31\) so that \(k'=u^3k\not\equiv1\pmod{27}\), and so that \(k'\equiv3\pmod4\) whenever \(k\) is odd. The four charts below cover every possible \(k'\).

| \(k'\) | Mordell multiple used to generate the chart |
| --- | --- |
| \(4+9t\) | 3 |
| \(7+9t\) | 3 |
| \(10+27t\) | 9 |
| \(19+27t\) | 9 |

Each chart consists of integer polynomials \((d,a,b,c)\) of respective degrees \((23,22,24,24)\) satisfying the polynomial identity \(a^3+b^3+c^3=3k'd^3\). In each denominator all nonconstant coefficients vanish modulo three, while its constant coefficient is a unit. The sum of absolute coefficients of each polynomial is at most \(10^{352}\). Lean checks all 388 coefficients by polynomial convolution in the kernel. Substituting the integer \(t\) and clearing the rescaling gives the new denominator \(ud(t)\). The coefficient bound, \(u\le31\), and \(1+|t|\le30000(1+|k|)\) yield the stated bounds. The construction includes \(k=\pm1\) through the same rescaling. [Polynomial certificates](BoundedThreeReturnCharts.lean) · [Evaluation and coefficient bounds](BoundedThreeReturnPolynomial.lean)

To regenerate the coefficients directly from the two quadratic chords, run `python3 verify_bounded_three_return.py` with PARI/GP installed. An optional argument gives the path to the GP executable. The script computes the Mordell multiple, carries out both chords symbolically in \(\mathbb Q(\sqrt{-6})(t)\), cancels common content, checks the rational-function identity and compares every coefficient to the Lean source. The Lean proof uses integer arithmetic alone. [Coefficient replay](verify_bounded_three_return.py) · [Geometric derivation](cubic_trace_quadratic_return.md)

## Odd hard levels

When \(k\) is odd, the same four tables give a common denominator coprime to six with the same bounds. The condition \(k'\equiv3\pmod4\) puts \(t\equiv3,0,3,0\pmod4\), respectively, in the order of the table above. Write \(t=s+4v\) in the corresponding class. For each chart, every coefficient of each of the four polynomials evaluated at \(s+4v\) is divisible by \(2^{22}\). The constant coefficient of the denominator is \(2^{22}\bmod 2^{23}\) and all its other coefficients vanish modulo \(2^{23}\). Cancelling \(2^{22}\) from all four coordinates gives an odd denominator. The denominator stays prime to three because \(2^{22}\) is a unit modulo three. Rescaling by the odd \(u\) preserves both conditions. The Lean theorem `ThreeCubesResearch.BoundedThreeReturnParity.odd` checks the shifted polynomial coefficients, their divisibility for every integer input, and the resulting size bounds. [Parity certificates](BoundedThreeReturnParity.lean)

The theorem `ThreeCubesResearch.BoundedThreeReturnParity.rational` states the result directly for three ordinary rationals. It bounds each reduced denominator and proves that three divides none of them. If \(k\) is odd, two divides none of the same denominators. Every displayed Lean theorem uses only `propext`, `Classical.choice` and `Quot.sound`.
