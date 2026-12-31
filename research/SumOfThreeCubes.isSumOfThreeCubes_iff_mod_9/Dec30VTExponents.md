# Restrictions on the exponents of successful quartic Pell rows

Let \(d>0\), \(b\mid d\), and
\(e=x+y\sqrt d\) be a unit of norm one with \(x>1\).
Write \(e^j=X_j+Y_j\sqrt d\). For \(m>0\), suppose
\[
                         b^2Y_m\text{ is a cube}.                 \tag{1}
\]
This is necessary to recover integer cubes in the [quartic family](Dec30VTQuartic.md).

**Lean results.** None of \(7,8,9,13\) divides \(m\). If \(4\mid m\), the fourth-power test
applied to \(e^{m/4}\) forces \(3\mid X_{m/4}\).
Consequently \(4\nmid m\) whenever \(3\mid d\).
The Lean statements are for a unit raised to the indicated power.
Taking an arbitrary positive power as that unit gives the exclusion
for its multiples, subject to the stated condition in the fourth-power case.

**Further paper result.** Counting multiplicity, \(m\) has at most
one prime factor \(1\bmod6\) and at most four prime factors
\(5\bmod6\). Hence \(\Omega(m)\le8\). The analytic estimate and the
counting argument below have not been formalized. None of these
results asserts that a successful exponent exists.

## Odd powers

Suppose \(m=ch\) with \(c=2k+1\). Write \(X=X_h,\ Y=Y_h\),
\(U_i=Y_{hi}/Y\). Then
\[
 U_0=0,\quad U_{i+1}=X_{hi}+XU_i,\quad
 U_{k+1}^2-2XU_{k+1}U_k+U_k^2=1.
\]
The two factors \(F_\sigma=U_{k+1}+\sigma U_k\) for
\(\sigma=\pm1\) satisfy
\[
 \gcd(F_+,F_-)=1,\quad Y_m=Y F_+ F_-,\quad F_+ F_-\equiv c\bmod dY.
\]
Indeed the quadratic identity equals
\(F_-^2+(1-X)U_{k+1}(F_+-F_-)\), proving coprimality.
The congruence follows from \(X^2\equiv1\bmod dY\),
\(X_{hi}\equiv X^i\bmod dY\) and \(U_i\equiv i X^{i-1}\bmod dY\)
for \(i\ge1\). [Odd.needed](Dec30VTOdd.lean) formalizes the
factorization, the congruence, and the consequence that for prime
\(c\) at least one factor is a cube. Indeed one factor is coprime
to \(c\) and therefore to \(bY\).

The same conclusion holds for a composite \(c\) if there is a single
\(\tau\in\{\pm1\}\) such that \(X_m\equiv\tau\bmod p\) for every
\(p\mid c\) with \(X_m^2\equiv1\bmod p\).
For if a prime divides \(F_{-\tau}\) and \(bY\), then \(p\mid c\)
and \(X^2\equiv1\bmod p\). Since \(c\) is odd,
\(X_m\equiv X^c\equiv X\equiv\tau\bmod p\). But then
\(F_{-\tau}\equiv X^k\not\equiv0\bmod p\), a contradiction.
In particular \(F_{-\tau}\) is coprime to \(bY\) and is a cube by (1).

For \(c=7\) the factors are
\(r^3-2r\pm(r^2-1)\) at \(r=2X\ge4\). Each lies strictly between
consecutive cubes. See [Seven.seventh](Dec30VTSeven.lean).
For \(c=13\) the two factors are
\[
 F_\sigma=r^6-5r^4+6r^2-1+\sigma(r^5-4r^3+3r).
\]
Put \(M_\sigma=9r^2+3\sigma r-16\). Expanding the differences in
powers of \(r-4\) gives
\[
             (M_\sigma-1)^3<729F_\sigma<(M_\sigma+1)^3.
\]
If \(F_\sigma\) were a cube, \(M_\sigma\) would be divisible by nine,
yet it is one modulo three.
See [Thirteen.thirteenth](Dec30VTThirteen.lean).

## Fourth and eighth powers

Take \(e\) with \(3\nmid x\). Since \(Y_4=2X_2Y_2\) and
\(X_2=2x^2-1\) is odd and coprime to \(dY_2\), condition (1) at
\(m=4\) would give \(X_2=r^3\) with \(r>1\). Hence
\[
             (r+1)(r^2-r+1)=2x^2.
\]
The factors are coprime since a common prime must be three.
The second is odd, so it would be a square, although it lies
strictly between \((r-1)^2\) and \(r^2\).
Now \(3\nmid 2x^2-1\) for every integer \(x\). Applying this
argument to \(e^2\) excludes eighth powers without a restriction
at three. See [Eight.fourth and Eight.eighth](Dec30VTEight.lean).
The [ninth power exclusion](Dec30VTNine.lean) uses the two factors
\(2X_3\pm1\).

## A trace approximation for longer odd powers

The rest of this note is a paper proof. Suppose \(c=6s+1\),
\(s\ge1\) and \(h\ge2s\). Replacing the unit by its inverse
if needed, put \(\lambda=e^h>1\). Then \(X_h\ge2\) and
\(\lambda\ge(2+\sqrt3)^h\). Direct summation gives
\[
 F_\sigma=\lambda^{3s}\frac{1-z^{6s+1}}{1-z},
                   \qquad z=\sigma/\lambda .
\]
For \(|z|<1\) write \((1-z)^{-1/3}=\sum_{j\ge0}a_j z^j\), with
\[
 a_0=1,\qquad a_{j+1}=\frac{3j+1}{3(j+1)}a_j .
\]
These coefficients are positive and at most one. Their 3-adic
valuations strictly decrease. Also \(3^{2j-1}a_j\) is integral
for \(j\ge1\). To see this, compare degree \(j\) in the cube of
the series with that in \((1-z)^{-1}\). Apart from \(3a_j\),
each product has at least two positive indices summing to \(j\).
By induction their denominators divide \(3^{2j-2}\).

Approximate the cube root by
\[
 R=\sum_{j=0}^{s-1}\sigma^j a_j
       (\lambda^{s-j}+\lambda^{j-s})+\sigma^s a_s.
\]
All traces in parentheses are integers. The final summand has strictly
smaller 3-adic valuation than the others, so \(R\) is nonintegral.
Its distance from every integer is at least \(3^{1-2s}\).

The discarded tail of \(\lambda^s(1-z)^{-1/3}\) is at most
\(1/(\lambda-1)\) in absolute value. The added conjugates have
the same bound. The factor \((1-z^{6s+1})^{1/3}\) contributes at
most \(\lambda^{-5s}/(\lambda-1)\), using
\(|(1-u)^{1/3}-1|\le |u|\) for real \(u<1\). Thus
\[
 \left|\sqrt[3]{F_\sigma}-R\right|<
 \frac3{\lambda-1}<3^{1-2s},
\]
where \(\lambda\ge(2+\sqrt3)^{2s}>1+9^s\).
Neither factor can be a cube. This contradicts (1) whenever the
odd-power criterion above applies.

## Counting prime factors

If two prime factors \(p\le q\) of \(m\) are \(1\bmod6\), choose
\(c=p\). Then \(h=m/p\ge q\ge p>(p-1)/3\). The trace argument
excludes this.

If there are five prime factors \(p_1\le\cdots\le p_5\) congruent
to five modulo six, assign a sign to each by \(X_m\bmod p_i\)
when it is \(1\) or \(-1\), and an arbitrary sign otherwise.
Two of the first three share a sign. Use their product as \(c\),
counting repeated factors. Then \(c\equiv1\bmod6\),
\(m/c\ge p_4p_5\ge c\), and the composite criterion applies.
This too contradicts the trace estimate.

Finally \(8\nmid m\) and \(9\nmid m\), giving at most
\(2+1+1+4=8\) prime factors with multiplicity. This concerns the
auxiliary Pell rows only. It imposes no restriction on solutions
of the signed three-cubes problem outside that family.
