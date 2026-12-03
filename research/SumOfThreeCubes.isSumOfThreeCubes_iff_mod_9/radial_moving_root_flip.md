# Moving radial switches with both root signs at every fixed level

Fix any nonzero integer \(n\). In **every nonempty positive real interval of rational switch ratios**, and after imposing arbitrary finitely many nonempty open conditions on those ratios in \(\mathbb P^1(\mathbb Q_p)\), there are infinitely many distinct rational switches of each root sign on the actual level \(n\). More precisely each sign occurs for \(\gg X^2\) primitive argument pairs of height at most \(X\), with the constant depending on the fixed data. In particular, at the same fixed \(n\), negative root number is compatible with an arbitrarily small ratio and with old and new planes simultaneously integral-soluble at three when \(n\equiv\pm12\bmod27\). Under Mordell–Weil parity the negative-sign members furnish actual global switches with that exact denominator ratio on arbitrarily deep formal multiples. The fixed-target sign and local approximation assertions use a published squarefree sieve and no parity hypothesis. There is also a separate unconditional construction of large denominator contractions by tangents on different elliptic curves. [Polynomial identities checked in Lean](RadialMovingRootFlip.lean) · [Tangent construction](fiber_ratio_tangent_contraction.md)

Write \(u=a/b\) with \(a,b>0\) coprime and define
\[
 Q=3u^4-5u^2+3,\quad L=4uQ,\qquad
 J=\frac{(u^2+u-1)(3u^6-3u^5+5u^3-3u-3)}L,\quad
 I=\frac{(u^2-u-1)(3u^6+3u^5-5u^3+3u-3)}L.
\]
They satisfy \(u^6+4I^3=1+4J^3\). These formulas come from doubling the Fermat mark with initial coefficients \((u^2+u-1)/2,(1+u-u^2)/2\). As before, the new triple has pair sum \(s\), pair difference \(w\), and third coordinate \(Js\); on the old side these become \(u^2s,w/u,Is\). The common elliptic curve has short coefficient \(-432n^2(1+4J^3)\), up to a sixth power.

Use the following forms, homogenized to the indicated degrees when evaluated at \((a,b)\):
\[
\begin{aligned}
G &=3u^6-3u^5-6u^4+17u^3-6u^2-3u+3,\\
A &=6u^9+3u^8-12u^7+u^6+9u^5-9u^4-u^3+12u^2-3u-6,\\
B &=-3u^8-6u^7+3u^6+7u^5+7u^4+3u^3-6u^2-3u,\\
H &=(A^2+3B^2)/4.
\end{aligned}
\]
Give \(B\) homogeneous degree nine, so its highest affine term has degree eight. The form \(H\) has integral coefficients and degree eighteen. The polynomial identity in the certificate gives
\[
 1+4J^3=\frac{G(u)H(u)}{16u^3Q(u)^3}.
\]
Consequently we can take the integral short coefficient to be
\[
             C(a,b)=-1728n^2\big(abQ(a,b)\big)^3G(a,b)H(a,b).
\]
The scaling from the original coefficient is the sixth power of \(2ab^2Q(a,b)\).

The Lean module verifies Bézout identities with right-hand sides 288 for \((A,B)\), 248832 for \((G,4H)\), 192 for \((G,uQ)\), and 8160 for \((G,G')\). These suffice to exclude common roots and multiple roots at every prime used below. For comparison, the Euclidean algorithm on the displayed univariate polynomials gives the full discriminant and resultants. The discriminant of \(G\) is \(2^{20}3^6\cdot5\cdot17\). The absolute resultants of \((A,B),(G,H),(G,uQ)\) are respectively \(2^{32}3^9,2^{42}3^{26},2^{16}3^5\). Thus outside a fixed finite set, a primitive parameter pair with \(p\mid H(a,b)\) necessarily satisfies \(p\equiv1\bmod3\), since its nontrivial norm-zero residue puts \(\sqrt{-3}\) in the prime field. At projective infinity \(A(1,0)=6\), \(G(1,0)=3\), so primes of degree drops may be included in the same finite set. The forms \(G,H,abQ\) have disjoint support as needed for primes of \(G\) on such pairs.

Let \(S\) contain \(2,3\), every prime dividing \(n\), the finite exceptional primes above, and the primes of all prescribed local conditions. At each \(p\in S\), choose a primitive local parameter satisfying the given open condition, avoiding the finitely many zeros and poles of the displayed forms. Fix it to sufficiently high finite precision to determine the valuation of \(C\), its unit part modulo 4 at two and modulo 9 at three, and all tame signs there. Shrink the real interval to an open subinterval on which the sign of \(C\) is constant and all forms are nonzero.

There is a fresh large prime \(q\equiv2\bmod3\) with a simple affine root of \(G\). Enlarge an arbitrary finite exclusion set by every prime up to 31 and all the elements of \(S\). Choose a large positive integer \(x\equiv1\bmod3\) and \(x\equiv0\) at all excluded primes above three. Then \(G(x)>0\), \(G(x)\equiv2\bmod3\), \(G(x)\) is odd, and \(G(x)\equiv3\) at the excluded primes above three. Some new \(q\equiv2\bmod3\) divides \(G(x)\). Its root is simple by the discriminant and avoids \(abQH\) by the resultants. Choose two primitive local classes at \(q\), the first avoiding all roots of \(abQGH\) and the second giving \(v_q(G)=2\) exactly and unit \(abQH\). The latter exists by lifting the simple affine root and fixing a residue modulo \(q^3\). Taking \(q\) arbitrarily large ensures enough residues for the first choice.

Apply the binary squarefree sieve to \(G\) outside the finite modulus \(M\) of these local prescriptions, separately for the two \(q\)-classes. The form is primitive and squarefree and all irreducible factors have degree at most six. To implement the real condition take two primitive rays in the subinterval forming a unimodular pair, for instance two consecutive convergents to an irrational in its interior far enough along. Their positive cone lies in the interval, and their linear transformation sends the positive square of sieve parameters into that cone. Pull back the prescribed residue classes by the unimodular inverse; this preserves their primitivity and the fixed-divisor tests. At each prime outside \(M\) there is a unit value modulo \(p\) by using \(G(1,0)=3\). The sieve yields a positive area term in each class. The original argument pair is primitive, since a prime outside the fixed modulus dividing both coordinates would divide \(G\) to order at least six. Distinct primitive positive pairs have distinct ratios. [Várilly-Alvarado, Theorem 5.3, using Greaves’s binary-form sieve](https://msp.org/ant/2011/5-5/ant-v5-n5-p.pdf#page=110)

For \(p>3\) compare the local root sign with \(({-1}/p)^{v_p(C)}\). The two agree at every valuation if \(p\equiv1\bmod3\). At the inert primes they agree for valuations divisible by three and for valuations one. Hence outside \(S\cup\{q\}\) they agree on every surviving pair: an inert prime either divides \(abQ\) to a cubed exponent, or divides the squarefree part \(G\) exactly once, or has valuation zero. The total product of the comparison symbols for all \(p>3\) is the character modulo four of the positive odd part of \(|C|\) after also removing the powers of three. This is fixed by the sign chamber, the local units at two, and \(v_3(C)\). The correction factors at \(S\) are fixed. At \(q\) the corrections are opposite because exponent two has true sign \(({-3}/q)=-1\) while its comparison sign is one. The two sets of parameters therefore have opposite global signs. [Várilly-Alvarado, Lemma 4.1 and Propositions 4.3–4.4](https://msp.org/ant/2011/5-5/ant-v5-n5-p.pdf#page=104)

For the additional local example impose \(u\equiv1\bmod3\). Direct substitution for \(u=1,4,7\bmod9\) gives \(J\equiv2\bmod9\), with the denominator a 3-adic unit. At the repeated-coordinate point \(x=y=1\) the cube sum is therefore \(12\bmod27\), and scaling by 3-adic unit cubes and negating covers precisely the indicated \(\pm12\bmod27\) levels. The old and new pair transformations are invertible over \(\mathbb Z_3\) and \(I\) is integral there. This proves simultaneous local access. It leaves open whether an arbitrary negative-sign member has a rational point in this specific open 3-adic set.

Under Mordell–Weil parity choose a rational point of infinite order on a negative-sign member. Take multiples arbitrarily close to the identity at all primes dividing \(ab\) simultaneously. There \(s\) tends to zero and \(w\) has an arbitrarily deep pole, so even if \(I,J\) have denominators the pair differences determine the spatial denominator once the local points are sufficiently deep. The ratios of old to new local denominator orders are precisely dictated by multiplying the rational denominator by \(p^{v_p(u)}\). Away from \(ab\) the pair transformation is invertible over the local integers, including at two when \(u\) is a dyadic unit. The identity \(I^3-J^3=(1-u^6)/4\) is integral at every such prime, so either both slopes are integral there or they have identical negative valuation. Their third coordinates therefore give the same extra denominator. Accordingly
\[
                         D_{\mathrm{old}}/D_{\mathrm{new}}=a/b
\]
for all the chosen formal multiples. Allowing ratios in \((0,1/R)\) gives a same-level contraction by any prescribed factor \(R\) on selected inputs. Equivalently the two denominators are exactly \(ah,bh\) with the same positive integer \(h\). The input denominator and \(h\) may both be arbitrarily large.
