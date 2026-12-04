# Restricting the prime factors of a represented multiple

Write \(I(m)\) if \(m\) is a sum of three integer cubes. For every integer \(h\) and every positive \(M\), there is a positive \(d\) coprime to \(M\) such that
\[
 I(72h\,d^6),\qquad
 \text{\(h\) is a cube modulo every prime \(p\mid d\).}
\]
Consequently, in the sixth-power reduction on multiples of 72, prime cancellation need only be proved when the normalized level \(h\) is a cube modulo the good prime being removed. For \(p\equiv1\bmod3\) this excludes both noncube classes. Removing the fixed cube \(6^3\) at admissible targets and proving the restricted prime cancellation remain open. [Supply with arbitrary prime exclusions](CubicResidueSixthSupply.lean) · [Equivalence with the original conjecture](CubicResidueSixthTransfer.lean)

## The cube condition without extra scaling

Use the identity \(I(72h[a(h-a^3)]^6)\) with \(a=-h-b^3\), and write \(k=h-a^3\). A prime dividing \(a\) gives \(h\equiv(-b)^3\), and one dividing \(k\) gives \(h\equiv a^3\). At any odd prescribed prime \(p\), one of \(b=0,1,-1\) makes both factors units. When \(h=0\bmod p\), use \(b=1\). Otherwise \(b=0\) works unless \(h^2=-1\bmod p\). In this last case \(a\) is a unit for either sign, and the two values of \(k\) are \(3h-2,3h+2\bmod p\). Their difference is four. These local choices combine by CRT.

At two, require \(b\) odd for even \(h\), giving \(a,k\) odd. For odd \(h\), require \(b\) even. Then \(a\equiv-h\bmod4\) and \(k\equiv2\bmod4\). The halved identity gives \(I(72h[ak/2]^6)\) with \(ak/2\) odd. In the cancellation argument take \(M\) divisible by all primes below the cutoff and by all prime divisors of the level. At the intermediate level \(72q^6h\), a root \(h\equiv x^3\bmod p\) gives \(q^6h\equiv(q^2x)^3\bmod p\). [Integral identities](SquareAvoidAt72.lean) · [Prime-factor descent](RoughSixthPowerTransfer.lean)

## Removing the fixed factor of two at odd targets

The three numerators in the halved identity are all even. For odd \(h=a^3+2j\) this gives \(I(9h(aj)^6)\). The coordinates are
\[
 j^3+6a^3j^2+9a^6j+3a^9,\qquad
 -6a^3j^2-9a^6j-3a^9,\qquad -j^3-6a^3j^2-3a^6j.
\]
The same local choices make \(aj\) coprime to \(M\) and \(h\) a cube modulo each of its primes. Combining odd \(h\) with the earlier construction for \(8\mid h\) gives the supply at \(9h\) whenever \(h\) is odd or divisible by eight. In the latter case write \(h=8u\) and double a cube root of \(u\) modulo each prime. This condition on \(h\) persists under multiplication by a sixth power.

Define \(s(n)\) to contain a factor of two exactly if \(2\mid n\) and \(8\nmid n\), and a factor of three exactly if \(9\nmid n\). Thus \(s(n)\in\{1,2,3,6\}\). The original conjecture is equivalent to the conjunction of the following claims.

1. For each admissible \(n\), \(I(s(n)^3 n)\) implies \(I(n)\).
2. At levels \(9h\) with \(h\) odd or divisible by eight, cancel \(p^{6e}\) for every sufficiently large good prime \(p\) at which \(h\) is a cube.

Indeed \(s(n)^3 n=9h\) with \(h\) in the stated classes. At every odd admissible target the fixed multiplier in the first claim is \(27\) if \(9\nmid n\), and \(1\) otherwise. Both the construction at odd levels and this equivalence have Lean proofs. [Parity-sensitive reduction](ParitySixthTransfer.lean)

At a remaining prime \(p>3\) coprime to \(9h\), a cube root of \(h\bmod p\) lifts by Hensel's lemma to \(t\in\mathbb Z_p^\times\). The explicit point \((2t,t,0)\) then lies on \(x^3+y^3+z^3=9h\). The corresponding line has a rational point on this affine surface exactly when \(h\) is a rational cube, since its intersection equation is \(t^3=h\). Prime cancellation still requires a global integral point for the noncube levels.

## Powers of any prescribed order divisible by three

Let \(N\ge1\), \(r=3N\), and \(c_r=(1-2^r)\bigl(1-(1-2^r)^r\bigr)\), a nonzero integer. Whenever \(c_r\mid H\), one can obtain \(I(72H d^6)\) with \(d>0\) coprime to any prescribed positive modulus and with \(H\) an \(r\)-th power modulo every \(p\mid d\). Set \(b=H-t^r\), \(a=b^N\), \(k=H-b^r\). Each factor of \(ak\) gives the required residue. At \(p\mid H\), take \(t=1\). For \(H\ne0\bmod p\), take \(t=0\) unless \(H^r=H\bmod p\). In that case \(t=2H\) gives
\[
 b=(1-2^r)H,\qquad k=\bigl(1-(1-2^r)^r\bigr)H \pmod p .
\]
Both are units since \(p\nmid c_r\). Apply CRT and the same integer identity. [Lean proof](PowerResidueSixthSupply.lean)

For each \(N\), the original conjecture is therefore equivalent to the conjunction of these two statements.

1. At every admissible \(n\), \(I((6c_r^N)^3 n)\) implies \(I(n)\).
2. For all sufficiently large primes \(p\), all \(e\ge0\) and all integers \(H\) divisible by \(c_r\), if \(p\nmid72H\) and \(H\) is an \(r\)-th power modulo \(p\), then \(I(p^{6Ne}72H)\) implies \(I(72H)\).

Indeed \(H=3c_r^r n\) gives \(72H=(6c_r^N)^3n\). Scaling the three coordinates of a represented sixth-power multiple first gives \(I(72H d^{6N})\). Removing whole prime powers preserves the residue condition since \(q^{6N}=(q^2)^r\). Both implications above are open. [Lean equivalence for every positive \(N\)](PowerResidueSixthTransfer.lean)

## Keeping the starting level fixed

There is a related construction at the original \(72h\) for every \(h\), with an explicit fixed set of primes. Put \(a=(h-1)^N\) and \(k=h-(h-1)^{3N}\). This gives \(I(72h[(h-1)^Nk]^6)\). Given positive integers \(R,M\), choose \(N=R\,M!\). The factor \(k\) is coprime to \(M\). Indeed if \(p\mid M\) divides \(h-1\) then \(k=1\bmod p\). In the other case Fermat's theorem gives \(k=h-1\ne0\bmod p\). Each prime of \((h-1)^Nk\) makes \(h\) an \(R\)-th power modulo \(p\), either because \(h=1\bmod p\) or because \(h=(h-1)^{3N}\bmod p\). Thus only primes of the single fixed integer \(h-1\) can reappear from a prescribed exclusion set. When \(6\mid h\), every prime of the multiplier is also coprime to \(72h\), since modulo a prime dividing \(h\) both factors are units. Setting \(h=24n\) gives \(72h=12^3 n\) at every target. [Fixed-level construction and exclusion theorem](NeighborPowerCofactor.lean)

## How small the permitted set of primes can be

For every fixed nonzero \(n\) and every \(\epsilon>0\), one can choose \(N\) in the arbitrary-exclusion construction so that the primes permitted in \(d\) at \(H=3c_r^r n\) lie in a set of natural density below \(\epsilon\) among all primes. The fixed scaling depends on \(N\). A different application to the fixed level \(h=24n\) uses the preceding construction and keeps the explicit possible exceptional factors of \(h-1\).

To see the density assertion, let \(v\) be a nonzero integer with \(s=v_3(v)>0\), as for \(v=3n\) or \(24n\). Let \(L\) be the product of any finite set of primes \(\ell\ge5\) not dividing \(s\). The primes at which \(v\) is an \(L\)-th power have density exactly
\[
                       \prod_{\ell\mid L}(1-1/\ell).
\]
Indeed \(3\) is unramified in \(\mathbb Q(\zeta_L)\). Above any prime over \(3\), adjoining \(\alpha\) with \(\alpha^L=v\) forces a ramification index \(e\) divisible by \(L\) because \(L\mid es\). Thus the splitting field of \(X^L-v\) has degree \(L\varphi(L)\). On the exponents of its \(L\) roots its Galois group is the full group of maps \(i\mapsto ai+b\bmod L\) with \(a\) invertible, by the degree and the faithful action. Modulo each \(\ell\mid L\), exactly \((\ell-1)^2\) of the \(\ell(\ell-1)\) maps have a fixed point. CRT and Chebotarev's theorem give the displayed product. By divergence of the reciprocal sum of primes these products tend to zero even after the finite exclusions. Set \(N=L\) in the arbitrary-exclusion theorem and use \(M\) divisible by \(c_r\) in absolute value. At \(p\nmid c_r\), an \(r\)-th power residue of \(H\) makes \(3n\) an \(L\)-th power residue. For the fixed-level version take \(R=L\). This density argument is a written application of Chebotarev's theorem. [Serre, *Lectures on \(N_X(p)\)*, §3.2](https://www.college-de-france.fr/media/jean-pierre-serre/UPL9140953003901187132_14___Lectures_on_N_X.pdf#page=26)

There is also a single density-zero set at a fixed level. Take \(h=24n\ne0\) and use the fixed-level construction successively with \(R=j!\) and \(M\) divisible by all previous \(\lvert k_i\rvert\). Choose \(N_j\) increasing, which is possible by replacing \(R\) by a sufficiently large multiple. Then the \(k_j=h-(h-1)^{3N_j}\) have pairwise coprime absolute values greater than one and are all coprime to \(6h(h-1)\). Let \(S\) be the union of their prime factors. For **each** positive integer \(L\), all but finitely many \(p\in S\) make \(h\) an \(L\)-th power modulo \(p\), because \(L\mid j!\) once \(j\ge L\). Applying the preceding density calculation to increasing products \(L\) proves that \(S\) has upper natural density zero among primes.

These primes occur in actual reduced denominators. With \(a_j=(h-1)^{N_j}\), the exact common denominator on \(72h\) is \((a_j k_j)^2\) because the first numerator is \(k_j^3\bmod p\) for \(p\mid a_j\) and \(24a_j^9\bmod p\) for \(p\mid k_j\). Both are units since \(a_j,k_j\) are coprime and are units at 2 and 3. Dividing the coordinates by \(12\) gives distinct rational representations of \(n\), whose reduced denominators retain every prime from \(k_j\). [Integer coordinates in the identity](SquareAvoidAt72.lean)

If \(72h\) is unrepresented, either some \(72h(h-1)^{6N_j}\) is represented, or one obtains infinitely many distinct failed prime cancellations from \(S\). In the first case factor removal toward \(72h\) gives a failed step at a prime dividing \(h-1\). In the second case, for each \(j\) start at the unrepresented \(72h(h-1)^{6N_j}\) and adjoin the entire sixth powers of the prime factors of \(k_j\), counted with their valuations. The final level is represented, so at least one step fails to cancel. Pairwise coprimality makes the witnessing primes distinct. Establishing cancellation in these two cases remains open.
