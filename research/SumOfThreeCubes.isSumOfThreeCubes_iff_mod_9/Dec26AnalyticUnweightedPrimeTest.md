# An unweighted one-prime criterion on the full integer level

There is an absolute fixed exponent \(A\) with the following property for every integer \(n\). Form the finite list below using \(H=1,2,\dots\), put \(P=16(4H^2)^2,\ X=P^A\), and define
\[
 T_n(H)=
 \frac{\displaystyle\sum_{X/2<p\le X}(\log p)\sum_{v\in\mathcal R_n(H)}(v/p)}
      {\displaystyle\sum_{X/2<p\le X}\log p}.
\]
Then
\[
     n=x^3+y^3+z^3\text{ for some }x,y,z\in\mathbb Z
                   \quad\Longleftrightarrow\quad
                        \limsup_{H\to\infty}T_n(H)>1/2.
\]
In fact on every sufficiently large box the statistic is at most the box's square indicator plus \(1/20\). On infinitely many box sizes, independent of \(n\), it differs from that indicator by less than \(1/20\). At a particular large box an optional, observable bias correction below determines the indicator within \(1/4\) without waiting for this subsequence. The proof is unconditional. Obtaining the required lower bound on this one-prime mean at every admissible \(n\) is open.

## The list and its reconstruction

For each \(|x|\le H,\ 0<|d|\le2H\), keep the integers \(0\le v\le4H^2\) satisfying
\[
                3dv=4(n-x^3)-d^3,\qquad v\equiv d^2\bmod4.
\]
Replace a retained zero by \(1\). Also include \(1\) if \(n=x^3\) with \(|x|\le H\). Partition these positive integers by \(v\sim w\) when \(vw\) is a square and retain one representative of each class to obtain \(\mathcal R_n(H)\). Construction needs only divisor tests and equality of squareclasses; it does not require labeling the class of any representative as trivial.

Before replacing a retained zero, a square \(v=u^2\) yields \(x,(d+u)/2,(d-u)/2\), all integral by the congruence. The displayed equation gives their cube sum \(n\), and their height is at most \(2H\). Conversely any triple of height \(H\) gives \(d=y+z,\ v=(y-z)^2\) satisfying these conditions; if \(d=0\), the axis rule catches \(n=x^3\). Thus the apparent indicator \(R_n(H)\) that the list contains a square is a zero or one and is eventually the indicator of integer representability. The lists before deduplication grow with \(H\). For the parallel squarefree-pair-sum formulation, [Lean checks the square-to-integer implication and its converse](Dec26AnalyticSquareReturn.lean).

## Aggregate error on distinct squareclasses

Use Montgomery and Vaughan's effective version of Gallagher's theorem, with exactly the dyadic specialization and exceptional-zero conventions recorded in [the prime calibration proof](Dec26AnalyticPrimeCalibration.md). Here \(N=4H^2\) bounds the entries, \(X=P^A\), and
\(\Delta=1\) or \((1-\beta)\log P\) in the presence of an exceptional real primitive character \(\xi\) of conductor at most \(P\) with exceptional zero \(\beta\). The total absolute error over all primitive characters of conductor at most \(P\), divided by the interval length, is \(O(\Delta e^{-c_3 A})\). The main term for a nonprincipal character is zero except for \(\xi\), whose term is negative. [Montgomery and Vaughan, Lemmas 4.1 and 4.3](https://matwbn.icm.edu.pl/ksiazki/aa/aa27/aa27126.pdf#page=3)

Let \(\mu\) be the measure on the interval giving each prime probability proportional to \(\log p\). Every representative gives the even primitive quadratic character of its squarefree kernel, of conductor at most \(4N\); the trivial class gives the principal character. All the characters in the sum are distinct. Thus the error in their *sum* is \(O(\Delta e^{-c_3 A})\) after normalization, independent of the number of representatives. The exceptional term, if it occurs in the list, is
\[
              -\frac{\sum_{X/2<m\le X}m^{\beta-1}}
                      {\sum_{X/2<p\le X}\log p}.
\]
The denominator is comparable to \(X\). The principal character has normalized mean one exactly. It follows that \(T_n(H)\le R_n(H)+1/20\) uniformly for all sufficiently large \(H\), after fixing \(A\) sufficiently large. On any scale with \((1-\beta)\log P\ge c_1/2\) the absolute exceptional term is \(O(e^{-c_1 A/2})\), with \(c_1\) the constant of Lemma 4.1.

Here are infinitely many such scales, counting absence of the exceptional character as good. If only finitely many primitive real characters of conductor \(q\) have a zero with \((1-\beta)\log q<c_1/2\), then eventually no character is strongly exceptional at scale \(P\). Fixed real primitive Dirichlet characters have nonzero value at one. Otherwise let \(q\) range over the unbounded conductors having such a zero, and choose integer \(H\) with \(q/3\le P(H)\le q/2\), possible for all sufficiently large \(q\). A different character of conductor at most \(P(H)\) with \((1-\beta')\log P(H)<c_1/2\) would have \((1-\beta')\log q<c_1\). Both characters would then be in Lemma 4.1's uniqueness window for conductors at most \(q\), a contradiction. Enlarging \(A\) once absorbs the weak exceptional term as well. The resulting two-sided estimate on these scales and the all-scale upper bound imply the criterion.

## Optional single-box correction

For every representative \(v\), compute \(m_v=\mathbb E_\mu(v/p)\) in the same interval. If all \(m_v\ge-1/8\), then \(|T_n(H)-R_n(H)|<1/4\). All nonprincipal nonexceptional means have *total* absolute value \(O(\Delta e^{-c_3 A})\), and the only possible large negative mean is bounded by the test. If there is a mean below \(-1/8\), its character is uniquely \(\xi\). Give equal mass to the two cells where its sign is positive or negative, retaining logarithmic weights within each. This empirical correction uses neither an exceptional-zero computation nor an optimization over weights.

Each sign cell has original probability \(\gg\Delta\), as follows from the two main terms: the smaller unnormalized main term is half the sum of \(1-m^{\beta-1}\) over the interval, which is \(\gg X\Delta\). For each other nonprincipal representative \(\eta\), the two character sums involved in the conditioning belong to \(\eta,\eta\xi\), both nonprincipal and nonexceptional. Since \(\xi\) came from the list, every resulting primitive conductor is at most \((4N)^2=P\). Multiplication by \(\xi\) is injective, so summing their absolute errors still costs only \(O(\Delta e^{-c_3A})\). After conditioning the total absolute error is \(O(e^{-c_3A})\); the exceptional character itself has mean zero. The corrected statistic is within \(1/4\) of \(R_n(H)\) for all sufficiently large \(H\). Both the corrected and uncorrected formulations are analytic restatements, not lower bounds on a prescribed level.
