# The divisible row after the Brauer–Manin condition

Fix a nonzero integer \(n\not\equiv\pm4\pmod9\), and write
\(X_a:x^3+y^3+z^3=a\) for the affine surface. At each finite prime \(p\),
give \(X_{27n}(\mathbf Z_p)\) its Leray measure normalized to probability.
One can use the absolute value of the form \(dx\wedge dy/(3z^2)\) where
\(z\ne0\), and its cyclic versions on the other charts. The underlying
surface is smooth over \(\mathbf Q_p\), and the integral locus is compact
with positive measure. Take the product of these finite-place probabilities.
If a real component is included, choose a measurable real region of finite
positive Leray measure and normalize its restriction separately.

**Corollary of Colliot-Thélène and Wittenberg.** Suppose some prime
\(q\ne3\) satisfies \(v_q(n)\in\{1,2\}\). Under the stated probability,
the adelic points orthogonal to the full Brauer group have measure exactly
\(1/3\). Conditioning on this orthogonality preserves the marginal
distribution at 3. In particular, the conditional probability that all
three coordinates are divisible by 3 is at least \(1/7\), and is exactly
\(1/7\) if \(n\equiv\pm3\pmod9\).

The equal-measure assertion is an inference from the proof of Lemma 4.4
and Proposition 4.6 in the cited paper. The valuation assumption excludes
cube targets, and the quotient of the affine Brauer group by constants is
cyclic of order three. At \(q\), its generator evaluates through reduction
to the smooth projective Fermat boundary \(E(\mathbf F_q)\), followed by
a translate of a surjective group homomorphism to \(\mathbf Z/3\). The
three fibers have the same cardinality. Every integral \(q\)-adic point has
some unit coordinate because \(q^3\nmid27n\). Each projective boundary
direction has exactly \(q-1\) nonzero affine representatives. The cubic
has a unit partial derivative at each representative. Consequently each
representative has \(q^{2(k-1)}\) lifts modulo \(q^k\), and the corresponding
integral residue disks all have equal Leray measure. These facts make the
three values of the local invariant equiprobable. [Colliot-Thélène and
Wittenberg, Propositions 2.1, 3.1 and 4.6 and the proof of Lemma
4.4](https://arxiv.org/pdf/0911.3539#page=11)

Fix all components except \(q\). The invariant sum involves only finitely
many places and specifies exactly one value at \(q\). Integrating first
therefore gives probability \(1/3\) for orthogonality even after restricting
to any event independent of \(q\), in particular any condition at 3.
At 3, normalized Leray proportions are the limits of the proportions of
solutions modulo \(3^k\). This follows by the local implicit function
theorem on the compact integral locus of the smooth generic fiber. The
finite-level bound holds at every depth \(k\ge5\), with equality at all
these depths for \(n\equiv\pm3\pmod9\). [Lean proof of the finite
counts](SharpThreeCancellation.lean)

For every nonzero admissible \(n\), even without the valuation assumption,
the divisible row contains a Brauer–Manin orthogonal integral adele.
Multiplication by 3 identifies \(X_n\) and \(X_{27n}\) over the rationals.
It identifies their integral loci away from 3 and has image the divisible
row at 3. Functoriality transports the adelic existence theorem to this
row. For integer points of maximum coordinate height at most \(B\), the
count on that row equals the count on \(X_n\) at height
\(\lfloor B/3\rfloor\). A lower bound giving even one integer point on the
row for an arbitrary prescribed \(n\) remains open. [Colliot-Thélène and
Wittenberg, Theorem 4.1(a)](https://arxiv.org/pdf/0911.3539#page=9)
