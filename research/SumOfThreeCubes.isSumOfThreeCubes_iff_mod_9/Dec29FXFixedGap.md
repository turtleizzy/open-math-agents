# An arbitrary gap after the unique locally possible small pair sum

For a level \(n\), write \(\mathcal A_n(h)\) for the property
in [FixedCoefficient](Dec29FXFixedCoefficient.md). A representation
with pair sum \(h\) necessarily satisfies this property.

**Theorem.** For every \(H\ge5\) there exists a negative integer
\(n\equiv6\bmod9\), with \(\log |n|\ll H\), such that

* \(\mathcal A_n(1)\) holds, including the quantitative and
  simultaneous approximation statements of
  [FixedOne](Dec29FXFixedOne.md).
* There is no rational solution of \(x^3+y^3+z^3=n,\ x+y=1\).
* For every nonzero integer \(h\) all of whose prime factors
  are at most \(H\), \(\mathcal A_n(h)\) implies \(h=1\).

Thus for every integral solution at this level each of the
three pair sums has a prime factor greater than \(H\).
There are arbitrarily large such \(|n|\). Negation gives
positive levels with distinguished pair sum \(-1\).
In particular the need for a prime factor \(\gg\log |n|\)
in each pair sum occurs on an unbounded sequence of admissible
levels. No assumption on representability is used. This
does not establish that these levels admit representations,
or that any one of them fails to do so.

## Construction

Choose a prime \(P>2\) and put
\[
                      n=(1-P^2)/4 .
\]
Require \(P\equiv2\bmod9,\ P\equiv5\bmod32\), so that
\(n\equiv6\bmod9,\ n\equiv2\bmod8\). For every prime
\(5\le q\le H\), choose \(c_q\) a nonzero residue modulo \(q\)
which is not three times a square. Impose also
\[
                 P\equiv1-2q^2c_q\pmod{q^3}.
\]
This forces \(n\equiv q^2c_q\bmod q^3\).
All the conditions on \(P\) form one reduced class modulo
\(288\prod_{5\le q\le H}q^3\), with the product over primes.
By [Linnik's theorem](https://www.impan.pl/shop/en/publication/transaction/download/product/83078#page=1)
there is a prime in this class bounded by a fixed power of
the modulus times an absolute constant. The elementary
Chebyshev estimate gives \(\log P\ll H\). On increasing \(H\)
the resulting levels have unbounded absolute value, since
all these \(q^2\) divide the nonzero integer \(n\).

The prime \(P\equiv2\bmod9,\ P>2\) is not a sum of two
rational cubes by the classical theorem recalled by
[Dasgupta and Voight, §1.1](https://sites.math.duke.edu/~dasgupta/papers/Sylvester.pdf#page=1).
A rational triple at level \(n\) with \(x+y=1\) would give
\[
      -4z^3=P^2+3(x-y)^2,\qquad
      \left(\frac{P+x-y}{-2z}\right)^3+
      \left(\frac{P-x+y}{-2z}\right)^3=P .
\]
The first identity gives \(z\ne0\). The second is impossible.
On the other hand, \(\mathcal A_n(1)\) follows directly from
the sign choice in [FixedOne](Dec29FXFixedOne.md).

## Elimination of the remaining small primes

Suppose \(\mathcal A_n(h)\). At every prime there are
integral local solutions with pair sum exactly \(h\), by
compactness. Equivalently for the checks below one can use
a single sufficiently high congruence. At 3, cubic residues
\(0,1,-1\bmod9\) show that all three entries are \(-1\bmod3\),
so \(h\equiv1\bmod3\). At 2, if \(h\) is even then \(z\) is
even and \(x,y\) have the same parity. The two cannot both
be even since \(n\equiv2\bmod8\). Thus \(x^3+y^3\equiv x+y\)
modulo 8, giving \(h\equiv2\bmod8\).

For any prime \(5\le q\le H\) dividing \(h\), use
\(n=z^3+hQ(x+\omega(h-x))\). Then \(q\mid z\) and
\(v_q(n-z^3)=2\). Hence \(v_q(h)\le2\). If \(v_q(h)=1\)
then \(Q(x+\omega(h-x))\equiv3x^2\bmod q\) must vanish.
This forces both \(x,y\) divisible by \(q\), making the norm
divisible by \(q^2\), impossible. Thus the exponent is two.

Now assume all prime factors of \(h\) are at most \(H\).
An even \(h\) must be \(\pm2r^2\) with \(r\) odd and
\(3\nmid r\). Its residue modulo 3 requires the negative sign,
but then it is \(6\bmod8\), a contradiction. An odd \(h\)
is a positive square \(r^2\) by its residue modulo 3. If any
\(q\ge5\) divides \(h\), reduction after division by \(q^2\)
gives
\[
                   c_q\equiv3\big((r/q)x\big)^2\pmod q ,
\]
excluded by construction. Consequently \(h=1\). No pair sum
can be zero by the residue modulo 3. This proves the theorem.


## A represented level with the same rational obstruction

The distinction between approximation and a rational solution
at a prescribed pair sum already occurs at \(P=11,\ n=-30\).
Here \(\mathcal A_{-30}(1)\) holds, but no rational triple
has pair sum 1, by exactly the two-cube argument above.
Nevertheless the level is represented. Directly,
\[
       -30=(-2220422932)^3+2218888517^3+283059965^3 .
\]
For each nonzero integer \(a\), scaling gives a represented
level \(-30a^3\) satisfying \(\mathcal A_{-30a^3}(a)\)
with no rational triple at pair sum \(a\). For the
approximation, multiply the integral row at modulus \(m\)
by \(a\), scaling the coefficient from 1 to \(a\). For
the obstruction, divide a proposed rational triple by \(a\).
This last sequence concerns one specified pair sum at each
level. It makes no assertion about excluding all smooth
pair sums on the represented sequence.

## Formal scope

[FixedGap](Dec29FXFixedGap.lean) checks the rational
implication to a sum of two cubes, the prime-class identity,
the residue computations modulo 8 and 9, the valuation-two
lemma for an integral row, the square-coefficient contradiction
as a divisibility statement, and the integer example above.
Its printed axioms are restricted to \(\mathrm{propext}\),
\(\mathrm{Classical.choice}\) and \(\mathrm{Quot.sound}\).
The theorem, the passage to local witnesses and the prime
and rational two-cube inputs are on paper.
