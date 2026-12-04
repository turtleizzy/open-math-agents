# How many primes must fail sixth-power cancellation?

Write \(I(m)\) when the integer \(m\) is a sum of three integer cubes. Fix \(m=72h\). Let \(E_m\) be the set of primes \(p\nmid m\) for which there is a positive squarefree \(q\), coprime to \(m\), with at most nine prime factors, each strictly smaller than \(p\), such that
\[
                 \neg I(mq^6),\qquad I(mq^6p^6).
\]
The choice \(q=1\) is allowed. Write \(E_m(T)=\#\{p\in E_m:p\le T\}\). Then
\[
 I(m)\quad\Longleftrightarrow\quad
 E_m(T)=o\!\left(\frac{T^{1/3}}{(\log T)^2}\right).
\]
If \(I(m)\) holds then \(E_m\) is empty by scaling the original triple. If \(I(m)\) fails then in every sufficiently large window \(Y<p\le Y^C\) there are \(\gg_m Y/(\log Y)^2\) distinct such primes for which **every** prime in the witnessing \(q\) also exceeds \(Y\). One may take \(C\) absolute. The constants and starting scales in the lower counts can depend on \(m\).

Consequently the prime-cancellation half of the general reduction would follow from a pointwise upper bound \(E_{72h}(T)=O_h(T^{1/3-\epsilon_h})\) with any \(\epsilon_h>0\) for every fixed \(h\). Proving these bounds for unclassified levels and removing the fixed factor \(6^3\) from admissible targets remain open. [Lean-verified equivalence for the fixed and prime transfers](rough_sixth_power_transfer.md)

## Constructing the represented multiples

Suppose \(\neg I(m)\). Then \(h\) is nonzero and is not a rational cube. Indeed an integer that is a rational cube is an integer cube, and \(72b^3=(4b)^3+(2b)^3+0^3\). If \(h\) is odd, negate \(h\) if necessary to obtain \(h\equiv1\bmod4\). Simultaneous negation of the three coordinates preserves all statements about multipliers. For an integer \(a\), put \(k=h-a^3\). The identity for multiples of 72 gives \(I(72h(ak)^6)\). If \(h\) is odd and \(a\equiv-1\bmod4\), then \(v_2(k)=1\). Dividing the three integer coordinates in the identity by four gives \(I(72h(ak/2)^6)\). [Integer identities and parity calculation](SquareAvoidAt72.lean)

Choose a fixed progression \(a=a_0+M u\) with \(4\mid M\), so the relevant positive multiplier is
\[
             D(u)=|G(u)|,\qquad G(u)=a(h-a^3)/e,
             \qquad e=1\ \text{for even }h,\quad e=2\ \text{for odd }h .
\]
At two take odd \(a\) for even \(h\) and the class above for odd \(h\). At each odd prime dividing \(72h\) require both \(a\) and \(k\) to be units. For \(p=3\) a unit class different from \(h\bmod3\) suffices. For \(p\ge5\) there are at most four forbidden residues. Take \(M\) to have exactly these prime divisors. The quartic \(G\) has integral coefficients, has no fixed prime divisor, and has two distinct irreducible factors over \(\mathbb Q\), of degrees one and three. Here \(h\ne0\) separates the factors and the noncube condition makes the cubic irreducible. The progression is invertible at all other primes, so the quartic has at most four roots there.

Booker and Browning's Theorem 1.1 and Table 1, together with the roughness condition in their proof, supply constants \(c_h>0\) and \(0<\delta<1\) such that, for all large \(X\), at least \(c_h X/(\log X)^2\) indices \(1\le u\le X\) give squarefree \(D(u)>1\) with at most ten prime factors, all exceeding \(X^\delta\). The degree and number of irreducible factors fix an allowable \(\delta\). Each \(D(u)\) is coprime to \(m\) and satisfies \(I(mD(u)^6)\). Each of its prime factors divides one of the two integer factors \(a\) and \(k\), so the largest is at most \(C_h X^3\). The exponent three here uses the sizes of the individual factors. [Booker and Browning, Theorem 1.1, Table 1 and the proof in §§1 and 3](https://arxiv.org/pdf/1511.00601#page=2)

## Extracting and counting the primes

For each successful \(u\), take the least divisor \(d\mid D(u)\) with \(I(md^6)\). Since \(I(m)\) fails, \(d>1\). Every proper divisor of \(d\) gives an unrepresented multiple of \(m\). Take the largest prime \(p\mid d\) and put \(q=d/p\). Squarefreeness gives \(p\nmid q\), and \(q\) has at most nine prime factors, all strictly between \(X^\delta\) and \(p\). Thus \(p\in E_m\). In fact every prime of the same minimal \(d\) witnesses a simultaneous failed cancellation, with the order requirement on \(q\) applying to the largest one. [Lean proofs of minimality, the smaller-factor bound and the finite residue count](MinimalSixthTwists.lean)

Since \(p\mid G(u)\), the same \(p\) can account for at most \(4(1+X/p)\) indices. Taking \(Y=X^\delta\), this is \(O(X/Y)\) per prime, giving the asserted lower count in the window. For arbitrary large \(Y\) one may take real \(X=Y^{1/\delta}\). Replacing \(C_h X^3\) by \(Y^{4/\delta}\) absorbs its fixed coefficient.

For the global counting criterion suppose, to the contrary, that \(E_m(T)=o(T^{1/3}/(\log T)^2)\). In particular \(E_m(t)=O_m(t^{1/3})\), so dyadic summation gives \(\sum_{p\in E_m,\,p>Y}1/p=O_m(Y^{-2/3})\). Summing \(4(1+X/p)\) over all possible witnessing primes now bounds the number of successful indices by
\[
              4E_m(C_h X^3)+O_m(X^{1-2\delta/3})
                 =o_m(X/(\log X)^2).
\]
This contradicts the lower count. The sieve application and the asymptotic arguments are written proofs. Lean checks the representation at cube cofactors, the deductions from a supplied finite set of factors, and the bound on the size of a cover by four residue classes per modulus.

## Odd multiples of nine

The same counting equivalence and window estimate hold for every odd \(m=9h\), using the same definition of \(E_m\). If \(h=b^3\) then \(9h=(2b)^3+b^3+0^3\). Otherwise take \(a\equiv-h\bmod4\) and \(j=(h-a^3)/2\), both odd. The identity \(I(9h(aj)^6)\) makes \(D=|a(h-a^3)/2|\) a usable multiplier directly at \(9h\). At the odd primes dividing \(9h\) choose the same unit classes as above. The quartic on the resulting progression has the same two irreducible factors, no fixed prime divisor, and the same \(O_h(X^3)\) bound for every individual prime factor. The proof from Booker and Browning's lower count through the residue-class covering bound therefore applies in full. This counting theorem uses its own progression of multipliers. [Lean identity at \(9h\)](CubicResidueSixthSupply.lean) · [Fixed scaling for arbitrary targets](ParitySixthTransfer.lean)
