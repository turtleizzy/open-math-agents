# A wholly split difference from a cube at every level

**[Lean theorem wholly_split](Dec27CRWhole.lean)** in the namespace
\(\texttt{ThreeCubesResearch.CRSplit.Whole}\).
For any integer \(n\), any \(M\ge0\) and any \(L\), there are integers
\(W\) and \(\sigma=\pm1\) with \(\sigma W>L,\ \sigma(W^3-n)>L\)
such that

* every prime divisor of \(W^3-n\) exceeds \(M\) and is \(1\bmod3\),
* \(W\) and \(n\) have opposite parity, and \((W,n)=1\) when \(n\ne0\),
* if \(n\ne4,5\bmod9\), then \(\sigma(W^3-n)\equiv1,-2\bmod9\).

The full residual is covered even at the primes dividing the level.
This extends the [earlier split construction](Dec27CRSplit.md), which
retains a factor \(n/3\) on levels of 3-adic valuation one.
The earlier [primitive norm argument](Dec26Primitive.md) assumes local
norm inputs. The proof here uses no local hypotheses on \(n\).

## Source of the primes

For \(n=0\) take \(W\) a large prime \(1\bmod18\). Otherwise orient
\(b=\sigma n\) in classes \(0,2,3,5,8\bmod9\) and set
\[
 (m,h)=(1,1) \text{ if }3\mid b,\qquad (m,h)=(27,9) \text{ otherwise}.
\]
We take \(W=\sigma h z\), with \(z=1\bmod3\). Then
\(m^2-b=1\bmod3\), \((m,b)=1\), \(m^2=h^3\), and
\(\sigma(W^3-n)=m^2z^3-b\). See [WholeScale](Dec27CRWholeScale.lean).

The general construction works for any \(m>0,\ b\ne0\) coprime with
\(m^2-b\equiv1\bmod3\). In particular \(m^2=b\) and \(m^2+8b=0\)
are excluded by the same congruence.
[WholeBase](Dec27CRWholeBase.lean) uses Dirichlet's theorem to choose a
large prime
\[
 H=m^2-b+3mu,\quad u>0,\quad b(m^2+8b)\mid u .
\]
The common divisor of the residue and the modulus
\(3m(b(m^2+8b))^2\) is one, since the difference between \(m^2+8b\)
and \(m^2-b\) is \(9b\).
Put \(K=H+3u^2,\ B=m^2K^3-bH^3\).
Then \(B\) is odd, \(H,K,B\) are one modulo three, and \(BH\)
is coprime to \(mK\). For the last assertion use
\(K\equiv m^2\bmod b\), and \(H>m,u,3\).
[WholeSeed](Dec27CRWholeSeed.lean) applies
\[
           4B=H^2(H+m^2-b)^2+3m^2u^2(H+2K)^2 .
\]
Any inert prime divisor of \(B\) must be odd and must annihilate
both norm coordinates. It follows in the residue field that
\(H=-2u^2,\ m^2-b=2u^2,\ 3m=-4u\). In deriving the last equation
one can divide by \(u\), since \(u=0\) would give \(2H=0\).
Hence \(m^2+8b=0\) and so \(u=0\), a contradiction.

## The variable cube

Put \(D=4BH,\ C=m^2K^4+8bKH^3\). With \(j^2=-3\bmod BH\), take
\[
     t=mK^2\bmod4,\qquad t=jmK^2\bmod B,\qquad
     3t=jmK^2\bmod H,\qquad z=(C+3t^2)/D .
\]
The square root exists by [SplitPrime](Dec27CRSplitPrime.lean).
[WholeChart](Dec27CRWholeChart.lean) proves integrality, including
the parity calculation when \(b\) is even.
The parameters vary by
\[
             (t,z)\longmapsto(t+Dr,\ z+6tr+3Dr^2).
\]
[WholeIdentity](Dec27CRWholeIdentity.lean) proves the norm formula
\[
         4BH^3(m^2z^3-b)=(2B+3m^2 K^2(Hz-K))^2
                        +3(mt(Hz-K))^2 .
\]
Any inert prime dividing the residual is odd and must divide \(t\).
Thus it divides the fixed integer \(m^2 C^3-bD^3\), one modulo three.
At each prime \(p>3\) the parameter polynomial is nonconstant since
\((t,BH)=1\). The residual polynomial is nonzero because \((m,b)=1\).
Its degree is at most six. For \(p\ge7\) a nonroot exists, and at five
one can use injectivity of cubing. At two and three the residual is
already a unit. These are [WholeLocal](Dec27CRWholeLocal.lean) and
[WholeResidual](Dec27CRWholeResidual.lean). The Chinese remainder theorem
excludes all possible inert prime divisors and any prescribed finite
set on a single progression of \(r\). Taking the bound at least
\(|n|\) gives the coprimality with \(n\) in the theorem.

## Arbitrary eligible prime powers

For \(n\ne0\), call \(d>0\) eligible if every prime \(p\mid d\) is split,
\(p\nmid n\) and \(n\) is a cube modulo \(p\).
[WholePrescribe](Dec27CRWholePrescribe.lean) gives, for any \(J>0\) with
\(d\mid J\) and the same prime support and any unit \(u\bmod J\),
\[
         \sigma(W^3-n)=dA,\qquad A\equiv u\bmod J,\qquad(d,A)=1.
\]
Here \(\sigma W,A\) are arbitrarily large with the same parity,
coprimality and residue conditions on \(W\) as above. All primes of
\(A\) are split and greater than an arbitrary bound. The exponents in
\(d,J\) are unrestricted.

Fix a marked prime and a root \(a\) of \(m^2a^3-b\bmod p\).
Use the first progression to [renew the seed](Dec27CRWholeSelect.lean)
with \(H=1,\ B=m^2K^3-b\), avoiding the roots of
\[
                   (m^2K^3-b)(K^2-2Ka-2a^2).
\]
The polynomial in \(r\) has degree at most ten, and at seven the
second factor cannot vanish. Put \(T=K^2-2Ka-2a^2\). Then
\(Da-C=-m^2T^2\bmod p\). For either \(j^2=-3\bmod p\) take
\(3t=jmT\bmod p\). [Lift](Dec27CRWholeBranch.lean) first the residual
to any multiple of \(p\) to any prescribed finite precision, then
\(3t^2=Dz-C\). Both derivatives are units. Combine by
[CRT](Dec27CRWholeDirection.lean). This controls even the
[exact order](Dec27CRWholeAllocation.lean) carried by a chosen
conjugate in the norm identity. For the prescribed cofactor impose
\(m^2z^3-b=du\bmod dJ\) at the primes of \(d\).
See [WholeCofactor](Dec27CRWholeCofactor.lean).

## The remaining equation

For \(F=\sigma(W^3-n)>0\), suppose \(F=dA\) with \(d,A>0\).
If \(4A=d^2+3v^2\), with \(v\equiv d\bmod2\), the desired triple is
\[
              W,\quad -\sigma(d+v)/2,\quad -\sigma(d-v)/2.
\]
The theorem controls the prime divisors of \(F\). A proof that some
choice of \(W,d,A\) achieves this equality is still required.
