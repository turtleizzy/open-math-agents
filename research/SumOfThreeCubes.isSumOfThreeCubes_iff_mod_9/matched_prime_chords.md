# Common factors of chords between prime-denominator points

Let \(n\) be admissible modulo nine and suppose it has no representation by three integer cubes. Fix \(h\ge1\) and a cutoff \(K\). At arbitrarily large \(P=2^j\), there is one squarefree \(q\) with all prime factors above \(K\) such that \(m=nq^3\) is unrepresented. In \((P,2P]\) there are \(h\) disjoint pairs of primes of the same pair sum. Each prime is the exact denominator of a rational point on this same surface. The pairs lie together in an interval of length at most \(P/(j+1)^2\). A prime \(\ell\) satisfying
\[
 \ell>\frac{2^{\lfloor j/2\rfloor}}{768hB^2(j+1)^2}
\]
divides the coordinate differences of the two rational points at each pair, interpreted modulo \(\ell\). Here \(B\) depends only on the original counterexample and cutoff. For each pair, **all four homogeneous coordinates of its ordinary third intersection are divisible by \(\ell^3\)**, and the third point is finite. [Common points and matching](MatchedPrimeChords.lean) · [Magnitude, finiteness and denominator bound](MatchedChordSeparation.lean)

To see where the size comes from, the common multiplier construction supplies arbitrarily large windows with at least \(P/(B(j+1))\) prime witnesses. Affine triples solving \(x^3+y^3+z^3=m\) modulo \(\ell\) occupy at most \(3\ell^2\) colors, by fixing \(x,y\) and counting roots in \(z\). If \(N\) points have \(M\) colors and \(U\) is the number of unordered matching pairs, Cauchy–Schwarz gives \(N^2\le M(2U+N)\). Grouping such pairs by their sum forces \(h\) disjoint pairs in an interval of length \(384h\ell^2 B^2(j+1)^2\) once this length fits inside the window. Each pair matches internally. The auxiliary prime can be chosen by Bertrand's theorem after fixing the window and all its witnesses. [Pair count](ColoredMatchingPairs.lean) · [Dyadic interval](DyadicMatchingPairs.lean) · [Finite-field count](FiniteCubicPointColors.lean) · [Auxiliary prime bounds](SquareRootChordModuli.lean)

Write a point as \(U=(P_0,P_1,P_2,d)\), a second point as \(W=(Q_0,Q_1,Q_2,e)\), and \(R\) for their ordinary homogeneous chord. Let \(L=eU-dW\), \(F(L)=\sum_{i<3}L_i^3\), and \(H=\sum_{i<3}P_iL_i^2\). The key identity for every coordinate is
\[
  3d^2e^2 R_i=eF(L)U_i+(F(L)-3eH)L_i .
\]
If \(g\) divides each \(L_i\) and is coprime to \(3de\), then \(g^3\mid R_i\) for all four \(i\). To exclude a third point at infinity for distinct prime denominators, Fermat's theorem for exponent three forces a zero direction coordinate. The equal-level equations then identify the two rational triples up to permutation on a noncube level. That contradicts their distinct exact denominators. Consequently, with \(\delta\) the least positive denominator on \(m\), the guaranteed cancellation gives \(\delta\ell^3\le |R_3|\). [Coordinate identity](CloseChordContent.lean) · [Finiteness and cancellation](FinitePrimeChords.lean)

## The prime three

A second selection of pairs gives common factors entirely at three. For fixed \(n\ne0\), the number of triples at level \(n\) modulo \(3^b\) is at most \(C_n 3^{2b}\), uniformly in \(b\). The local recurrence gives the actual constant after the first finitely many depths. The running product \(q\) can avoid three, so multiplying the rational witnesses by \(q^{-1}\) identifies their local level with \(n\). Thus at all the preceding dense scales, for every \(b\ge1\) such that \(128hC_n3^{2b}B^2(j+1)^2\le2^j\), there are \(h\) disjoint equal-sum pairs congruent in all affine coordinates modulo \(3^b\). The four raw chord coordinates are all divisible by \(3^{3b-1}\). The interval length is bounded by the same expression used in the selection condition. [Local counts and unit scaling](ModularCubePointColors.lean) · [Common three-adic factors](ThreeAdicMatchedChords.lean)

## Which remaining prime powers cancel

For any two actual prime-denominator witnesses \(P/p,Q/r\) on an unrepresented \(m\), write \(rP-pQ=gV\) with \(V\) primitive. Then \(\gcd(g,pr)=1\). There is an integral tuple \(A\) on the same projective surface such that \(g^3 A=3R\) and \(F(V)=prA_3\), with \(A_3\ne0\). For **every** divisor \(k\) of \(A_3\) coprime to \(pr\),
\[
  k\mid A_0,A_1,A_2 \quad\Longleftrightarrow\quad
  k\mid 3\sum_{i<3}P_i V_i^2 .
\]
Indeed, writing \(H_P=\sum P_i V_i^2\), the exact identity is
\[
 p^2r A_i=prA_3 P_i+(gp A_3-3H_P)V_i,\qquad i=0,1,2 .
\]
A Bézout combination of \(V_0,V_1,V_2\) equal to one recovers \(3H_P\) from these congruences. If \(A_3\) is coprime to \(pr\) and divides \(3H_P\), dividing the integral tuple by \(A_3\) gives three integer cubes for \(m\). For the counterexample argument the missing step is to force this divisibility, or a sufficiently small reduced denominator, for at least one available chord. [Integer coordinate identities](PrimitiveChordCoordinates.lean) · [Test for arbitrary supplied prime points](PrimeChordPolarTest.lean)
