# Long periods at primes in the class one

Let \(F(j)\) be any sequence of positive integers for \(j\ge1\)
with \(F(j)\le B^j\). For each pair of integers \(L>0,C\ge0\)
there are arbitrarily large primes \(p\equiv1\bmod L\) for which
\[
   j\mid p-1,\quad p\mid F(j) \quad\Longrightarrow\quad j^2>C^2p .
\]
This is [Sieve.sequence_prime](Dec30SieveSequence.lean).
It applies simultaneously to any fixed finite list of sequences by
taking the product. The application to the
[Pell grid](Dec30PellGridInfinite.md) uses a Lucas sequence.

## The two estimates

A relation \(E(p,j)\) has [cost](Dec30SieveExceptional.lean) \(J\)
if the sum of \(\log p\) over any finite set of primes with a witness
\(1\le j\le D\) is at most \(JD^2\). For \(p\mid F(j)\) this follows
from the product of the first \(D\) terms with \(J=\log B\).
[Long divisors](Dec30SieveSupply.lean) works for any such relation.

Fix a finite set \(S\) of primes larger than \(L+4\), and write
\(Q=\prod_{q\in S}q\), \(\rho=\prod_{q\in S}(1-1/q)\).
Take the residue classes of primes \(p\) satisfying
\[
  p\equiv1\bmod L,\qquad p\not\equiv0,1\bmod q\quad(q\in S).
\]
Their proportion among reduced residues modulo \(LQ\) is
\[
 \frac1{\varphi(L)}\prod_{q\in S}\frac{q-2}{q-1}
 \ \ge\ \frac{\rho}{2\varphi(L)} .
\]
Indeed the extra [loss factors](Dec30SieveLoss.lean) are
\(1-1/(q-1)^2\) and the sum of their defects is at most \(1/2\).
The [pole estimate](Dec30SievePole.lean) for each class uses
Mathlib's Dirichlet series bound and removes prime powers of
exponent at least two. [Partial summation](Dec30SievePartial.lean)
and [comparison at sixteenth powers](Dec30SieveScale.lean)
show that an eventual upper bound of \(W R^{16}\) for the sum of
\(\log p\) in those classes up to \(R^{16}\) forces their proportion
to be at most \(65536 W\). The constant covers interpolation between
consecutive powers.

Suppose all sufficiently large primes in those classes have
witnesses \(j\mid p-1\) with \(j^2\le C^2p\). Fix \(K\ge1\).
Below \(R^{16}\) the witnesses \(j\le R^8/K\) cost at most
\(JR^{16}/K^2\). Larger witnesses yield pairs
\[
 a=j,\quad b=(p-1)/j,\quad a<(C+1)R^8,\quad b<KR^8,\quad (ab,Q)=1.
\]
It suffices to bound the weight of pairs for which \(ab+1\) is prime
and exceeds \(R\). Smaller primes cost at most \(R^2\).

## The rectangle

On pairs modulo a prime \(r\), set
\[
 W_r(a,b)=1/r-c_r\,\mathbf1_{r\mid ab+1},\qquad
 c_r=\begin{cases}(r-1)/r&r\in S,\\ r/(r-1)&r\notin S.\end{cases}
\]
Restrict to nonzero \(a,b\) when \(r\in S\). The conditional mean
is zero because \(ab+1=0\) has exactly \(r-1\) solutions.
The [second moment](Dec30SieveVariance.lean) is at most
\((1+1/(r(r-1)))/r\).
For squarefree \(d\le R\), put \(W_d=\prod_{r\mid d}W_r\),
with \(W_1=1\). After multiplication by the indicator of
\((ab,Q)=1\), [CRT](Dec30SieveCRT.lean) gives a complete-period
mean of zero for \(W_dW_{d'}\) if \(d\ne d'\), and at most
\(3\rho^2/d\) on the diagonal.

On the required pairs each \(W_d=1/d\), so the square of the sum
of these weights equals \(H^2\) where \(H=\sum_{d\le R,\ \mathrm{sf}}1/d\).
The [harmonic estimate](Dec30SieveHarmonic.lean) gives
\(H\ge(\log R)/4\). Expanding the square over a box of dimensions
\(m,n\), each term has period at most \(QR^2\) and magnitude at
most \(R^2\). Summing the two incomplete edge strips over all terms
gives an [upper bound](Dec30SieveEnergy.lean)
\[
 3\rho^2 mnH + (m+n)QR^6 .
\]
Divide by \(H^2\) and use \(\log p\le16\log R\). The rectangle
contributes at most \(192(C+1)K\rho^2R^{16}+O_{C,K,Q}(R^{14})\).

## Choosing the parameters

For fixed \(S,K\) absorb the lower powers into \(\rho^2 R^{16}\).
The [comparison](Dec30SieveCompare.lean) now implies
\[
 \frac{\rho}{2\varphi(L)}
 \le 65536\left(J/K^2+192(C+1)K\rho^2+\rho^2\right).
\]
Choose a small constant \(t>0\), take \(\rho\) sufficiently small
by divergence of the reciprocal prime sum, and put
\(K=\lceil t/\rho\rceil\). After division by \(\rho\) the first
and last terms can be made arbitrarily small and the middle term
is bounded by \(384(C+1)t\). The [explicit choices](Dec30SieveTune.lean)
contradict the displayed inequality. All limiting arguments keep
\(S,K\) fixed while \(R\) grows.
