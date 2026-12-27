# Cubic roots with prescribed size and controlled prime divisors

## Two fixed primes suffice

Let \(n\) be any signed integer that is not a cube. Fix two distinct primes \(p,q\equiv2\bmod3\) not dividing \(n\). Let \(m>0\) be coprime to \(pq\), \(b\in\mathbb Z\), \(l,N\) nonnegative integers, and \(u<v\) real numbers. There are \(i,j\ge N\), \(c=p^i q^j\) and \(S\in\mathbb Z\) such that
\[
 c\equiv1\bmod m,\quad S\equiv b\bmod m,\qquad
 (pq)^l c\mid S^3-n,\quad u<S/c<v .
\]
The Lean proof of [two_prime_roots](Dec27IDSmooth.lean) checks this for arbitrary real endpoints, including intervals near zero. It holds more generally for coprime bases \(p,q>1\) admitting cube roots of \(n\) modulo all their powers. The only restriction on \(m\) besides positivity is coprimality to \(pq\).

Here is one application to three cubes. If \(3c\mid S^3-n\), let
\[
 e=S-c,\qquad
 K=(c-2S)^2-4\frac{S^3-n}{3c},\qquad
 4(n-e^3)=c(c^2+3K).
\]
If \(K=A^2\) for an integer \(A\), then \(A\equiv c\bmod2\), so
\[
 n=e^3+\big((c+A)/2\big)^3+\big((c-A)/2\big)^3 .
\]
If \(p,q>3\), \(3\mid m\), \(b\equiv n\bmod3\), and \(l,N\ge1\), the theorem makes \(K\) integral and \(K\equiv4S^2\bmod pq\). This gives a nonzero square residue at both primes dividing \(c\). Lifting these simple square roots gives a square root modulo **every power of \(c\)**.

There is also control away from \(pq\). Take \(m=3M\), and suppose \(n\equiv x^3+(1-x)^3+z^3\bmod m\). Set \(b=1+z\). Then \(K\equiv(2x-1)^2\bmod M\) by the identity for \(4(n-e^3)\). For any prescribed admissible \(n\) one can use the [local theorem on unit pair sums](QuadraticIntegralPairFibers.lean) after negating \(n\) if its chosen pair sum is \(-1\). Reducing the local points modulo the prime powers of \(3M\) and applying CRT supplies \(x,z\). The hypothesis \(3M\) coprime to \(pq\) still applies. Thus one can simultaneously arrange square roots modulo \(M c^r\) for every \(r\ge1\), with the same \(S,c\), in any prescribed interval for \(S/c\). These deductions from the two-prime theorem are on paper.

For example \(0<u<v<1/10\) puts \(0<K<c^2\) for sufficiently large \(c\). Indeed
\[
 K/c^2=1-4t+4t^2-4t^3/3+4n/(3c^3),\qquad t=S/c .
\]
A square root modulo all powers of \(c\) does not imply an integer square root. For an exact solution it would suffice, for instance, to put \(c\sqrt{1-4t+4t^2-4t^3/3}\) within \(1/(4c)\) of an integer for sufficiently large \(c\) in this interval. Then \(K\) would differ from an integer square by less than one. The inverse-orbit proof gives no such shrinking estimate. The series of these widths for two fixed primes converges.

### Proof of the two-prime theorem

The proof uses the topological idea of [Furstenberg's multiplication theorem](https://math.huji.ac.il/~mhochman/courses/TD2022/notes-v3.pdf#page=91). All the topology and arithmetic needed below are proved in Lean. In particular there is no equidistribution hypothesis.

* [Lift the roots](Dec27IDLift.lean) at \(p,q\) and combine them by CRT. Take \(k=\varphi(m)\), \(P=p^k,\ Q=q^k,\ R=(pq)^l\). Put \(D=RP^i Q^j\). The set \(F_{ij}\) of all \(S/(mD)\) with \(S^3\equiv n\bmod D,\ S\equiv b\bmod m\) is nonempty and periodic with period one. Multiplication by \(P\) takes \(F_{i+1,j}\) into \(F_{ij}\), with the analogous property for \(Q\).
* Take the intersection \(E\) of the closures of the unions over \(i,j\ge N\), for all \(N\). Then \(E\) is [nonempty, closed, periodic and invariant](Dec27IDTower.lean) under both multipliers.
* Any such set contains a rational number. In brief, for coprime \(P,Q>1\) the ratios of pairs of elements of the multiplicative semigroup come arbitrarily close to one from above, by pigeonholing \(P^i/Q^{\lfloor\log_Q P^i\rfloor}\). A close pair \(A>B>1\) yields arbitrarily fine multiplicative meshes \(A^j B^{k-j}\), \(0\le j\le k\), across \([B^k,B^{k+1}]\) for all large \(k\). This proves the [expansion lemma](Dec27IDPowers.lean). A set containing an irrational element therefore has [every real difference](Dec27IDDifferences.lean), since there are arbitrarily small positive differences and the difference set is closed. If all elements were irrational, take an arbitrarily large \(d\) coprime to \(PQ\) and pass to the multipliers \(P^{\varphi(d)},Q^{\varphi(d)}\). Intersecting repeatedly with the translate by \(1/d\) preserves nonemptiness and invariance. This gives [full progressions of step \(1/d\)](Dec27IDProgression.lean) in \(E\), forcing \(0\in E\).
* Pass to a forward image of a rational element and positive powers of \(P,Q\) that [fix the image \(a\) modulo one](Dec27IDAnchor.lean). If \(a=z/d\), \(d>0\), then
  \[
      D \le |dS-zmD|^3+|d^3 n|
  \]
  by [divisibility and the noncube hypothesis](Dec27IDRepel.lean). Consequently \(P^i Q^j|S/(mD)-a|\) tends to infinity as \(i,j\to\infty\), uniformly over the indicated roots.
* Fix a small annulus \(\eta\le |x-a|\le\delta\), with \(\eta\) less than \(\delta\) divided by both new multipliers. Start arbitrarily close to \(a\) far out in the two indices. Multiply the deviation in either available direction, compensating by an integer translation at each step. The growth just proved guarantees [entry into the annulus](Dec27IDEscape.lean) before exhausting both indices, even if a prescribed lower bound is kept on both. Compactness gives a point of \(E\) in each such annulus. There are arbitrarily small deviations of one sign. Expansion and periodicity now give [\(E=\mathbb R\)](Dec27IDDense.lean).
* [Apply the abstract result](Dec27IDRootTower.lean) to \(F_{ij}\) and the interval \((u/(mR),v/(mR))\). Absorb the exponent \(k\) into both indices. Euler's theorem gives \(c\equiv1\bmod m\).

## Primes as totals of the four-cube conics

A separate family supplies **prime** \(c\). [small_cube_root_mod](Dec27IDSource.lean) gives, for every positive \(n\), arbitrarily large \(S\) in any prescribed arithmetic progression and primes \(c\) with \(c\mid S^3-n,\ c>RS\) for any fixed \(R\). For the proof choose \(b>n\) in the progression modulo \(D\), put \(\delta=b^3-n,\ \alpha=3n\delta D,\ a=\alpha\delta\), and take \(S_i=b+a(N+i)\) for \(0\le i<N\). Then \(A_i=(S_i^3-n)/\delta\) are integers, prime to \(3na\), with \(N^3\le A_i\le(LN)^3\) for a fixed \(L\) also large enough to bound \(RS_i/N\).

At a prime \(p\), group the indices with \(p\mid A_i\) by \(S_i\bmod p\). In each group remove an index \(j\) maximizing \(v_p(A_j)\). For the rest, \(v_p(A_i)\le v_p(i-j)\), since the other factor in the difference of the cubes is a unit at \(p\). Their sum is at most \(v_p(N!)\), by the [product of distances](Dec27IDPeak.lean). The [number of groups](Dec27IDRoot.lean) is at most three and is at most one if \(p\equiv2\bmod3\). If all primes in the product were at most \(LN\), then summing the valuation bounds against \(\log p\) and using \(\prod A_i\ge(N!)^3\) would give
\[
 N\sum_{\substack{p\le N\\p\equiv2\bmod3}}\frac{\log p}{p}
 \le 3\pi(LN)\log((LN)^3).
\]
Here \(2v_p(N!)\ge N/p\) for \(p\le N\). See the [logarithmic comparison](Dec27IDLog.lean). [Dirichlet divergence and Chebyshev's estimate](Dec27IDMass.lean) rule this out for large \(N\).

For prime \(c>10S,\ S>n,\ S\equiv n\bmod3\) one obtains \(0<K<c^2\) and \(K\equiv1\bmod4\). Choose \(p+q=c,\ p,q\ge c/3,\ pq\equiv2\bmod4\), for instance \(p=4\lfloor c/8\rfloor+2\). Then the conic
\[
             pX^2+qY^2=c(K+pq)
\]
has an integral point exactly when \(K\) is a square. Indeed \(X\equiv\pm Y\bmod c\), giving \(K+pq=A^2+pq\,m^2\) for integral \(A,m\). Reduction modulo four forces \(m\) odd, and \(K<8pq\) forces \(m=\pm1\). The bound is sharp at \(p=2,\ q=9,\ K=145\). See [mark_gap](Dec27IDMark.lean) and the [application to three cubes](Dec27IDGlobal.lean). Varying \(p\) in this range leaves the same square condition. One limitation of prime supply alone is that a square would require \((S^3-n)/(3c)\ge c-2S-1\), by the gap between consecutive odd squares.

A variant avoids roots that are too small compared with the modulus. For \(n>0,\ L\ge2,\ k>0\) the [scaled_roots theorem](Dec27IDScaled.lean) gives a fixed \(H\equiv1\bmod L\) working for every prescribed class of \(S\bmod L\). There are arbitrarily large primes \(r\) with \(Hr\mid S^3-n\) and \(r<|S|<Hr/k\). To see how the bounded factor works, the two residues \(\pm3nt-72n^3t^4\) cube to \(n\) modulo \(1+1728n^4t^6\). Taking \(t\) a multiple of \(L\) and previous moduli builds a [list of translations](Dec27IDShifts.lean) whose forward differences carry one root to another. Pigeonholing these translations after multiplying by the inverse of \(Lr\) gives a [short nonzero shift](Dec27IDWindow.lean). The resulting modulus need not be prime.

All named Lean conclusions use only the standard mathematical axioms. The existence of an integral point on a suitable conic for every admissible input remains open.
