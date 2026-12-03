# Integral cube traces and the discriminant on a prescribed sum plane

Fix a nonzero admissible integer \(n\) and any finite set \(P\) of primes. One can choose an integer sum \(S\) for which the following statements hold.

* There are infinitely many cubic fields \(C\) with normal closure of group \(S_3\), containing an algebraic integer \(\gamma\) with \(\operatorname{Tr}(\gamma)=S\) and \(\operatorname{Tr}(\gamma^3)=n\). All primes of \(P\) split completely in the normal closure. One may choose either signature of \(C\).
* The fundamental discriminant \(D\) of \(C\) has at most four prime factors. There are \(\gg_{n,S,P} X^{1/3}/\log X\) distinct such \(D\) of either sign with \(0<|D|\le X\). The group of ideal classes of \(\mathbb Q(\sqrt D)\), even after inverting all primes of \(P\), has a quotient of order three. One can successively choose normal closures linearly disjoint from all earlier ones.
* There is an explicit congruence condition on an integer coefficient \(w\) such that a square value of an associated cubic \(\Delta(w)\) gives an **ordinary integer triple at the prescribed \(n\)**. In a suitable arithmetic progression the normalized equation \(v^2=F(t)\) has integral local points at every prime. Finding an integer point on it for an appropriate \(S\) remains open.

The cubic fields and the ordinary integer test use the same polynomial. Varying a coefficient gives the fields. The discriminant must become a square at a coefficient satisfying the local condition to give an ordinary integer triple by this route. [Lean identities and the local square theorem](FixedTotalCubicDiscriminants.lean) · [All-prime local sums](total_sum_local_progression.md)

## The complementary pair sums

Choose \(S\) in the locally soluble progression modulo 1890. Reduction at three gives \(K=(S^3-n)/3\in\mathbb Z\). Put \(u=2S\) and \(L=u^3-27K=9n-S^3\), excluding the finitely many totals with \(KL=0\). The three complementary pair sums \(a=S-x,b=S-y,c=S-z\) have sum \(u\) and product \(K\). Their monic polynomial and its discriminant are
\[
 g_w(T)=T^3-uT^2+wT-K,\qquad
 \Delta(w)=-4w^3+u^2w^2+18uKw-4u^3K-27K^2 .
\]
Conversely the three roots \(\theta_i\) of \(g_w\) supply \(x_i=S-\theta_i\) with the required sum and cube sum. The discriminant of the cubic \(\Delta\), in \(w\), is \(16K L^3\).

For all but finitely many of these \(S\), the cubic \(\Delta\) is irreducible. A rational root \(w\) gives a repeated root \(a\) of \(g_w\), necessarily rational since any repeated root of a rational cubic has degree one. This yields a symmetric rational triple on the plane. Its equal coordinate \(A/B\) satisfies \(6(A/B)(S-A/B)^2=S^3-n\), forcing \(B^3\mid6\) in lowest terms and hence \(B=1\). The equation \(2x^3+y^3=n\) has finitely many integral solutions by Thue's theorem for the irreducible form \(2X^3+Y^3\). A reducible cubic has a rational root, which proves the assertion. Such an \(S\) can be found by testing irreducibility along the progression. [Symmetric integrality proof](fixed_level_total_isogenies.md)

## The local condition for an integer triple

For \(w\in\mathbb Z\) with \(\Delta(w)\ne0\) a square, it suffices that \(g_w\) have a root over \(\mathbb Q_p\) for every prime \(p\mid L\). Indeed, an irreducible cubic of square discriminant defines a cyclic cubic field. Every ramified prime is totally ramified, so its three conjugate roots have the same reduction. Their reduction is a triple root \(a\), whence \(u=3a\), \(K=a^3\bmod p\), and \(p\mid L\). A rational local root at such a prime contradicts total ramification. Minkowski's discriminant bound excludes a nontrivial cubic field unramified at every finite prime. Thus the polynomial is reducible, and its square discriminant makes all three roots rational. Monicity makes them integers. Conversely a split polynomial with distinct integer roots passes every test. In this criterion one need only inspect \(3\) and primes \(p\equiv1\bmod3\) among the factors of \(L\), since tame cyclic cubic ramification requires \(3\mid p-1\). Repeated roots are already covered by symmetric integrality. [Discriminant proof for a cyclic division witness](ramified_fiber_saturation.md) · [Tame conductor criterion for a specified third](total_third_conductor.md)

To enforce this condition by a progression, enlarge \(P\) to \(B=P\cup\{p:p\mid 6L\}\). At each \(p\in B\) the local sum plane has an integral point. It is smooth over \(\mathbb Q_p\) since \(KL\ne0\), so it has infinitely many integral points near that point by the implicit function theorem. Only finitely many have two equal coordinates. A selected point with distinct coordinates gives a coefficient \(w_p\in\mathbb Z_p\) where \(g_{w_p}\) splits with three distinct roots. Splitting persists on an open neighborhood by Hensel's lemma. Put \(b=\prod_{p\in B}p^{v_p(\Delta(w_p))/2}\). Each exponent is integral by the Vandermonde identity. Choose by CRT \(w=w_0+Mt\), with \(M\) supported on \(B\) and sufficiently divisible there, such that all these polynomials split locally and
\[
 F(t)=\Delta(w_0+Mt)/b^2\in\mathbb Z[t]
\]
is a square unit at every \(p\in B\) for every \(t\in\mathbb Z_p\). At two its value is \(1\bmod8\). Increasing the valuations of \(M\) makes each nonconstant coefficient integral. At \(p\notin B\), take a local integral triple of the original plane. Its coefficient \(w\) gives \(t=(w-w_0)/M\in\mathbb Z_p\) and a square value of \(F\). The real cubic also takes positive values. This establishes the local assertion on the normalized equation. Every integral square value on this progression gives the integral triple above.

## Cubic fields of fundamental discriminant

The cubic \(F\) is irreducible whenever \(\Delta\) is, and has no fixed prime divisor. At \(p\in B\) its values are units. At other primes its leading coefficient \(-4M^3/b^2\) is nonzero modulo \(p\), and \(p>3\). Choose the sign of \(M\) to select the desired discriminant sign for large positive \(t\). The theorem of Booker and Browning for one irreducible cubic gives \(\gg T/\log T\) parameters \(t\le T\) for which \(D=F(t)\) is squarefree with at most four prime factors. For large \(t\) these integers are distinct by monotonicity, and have magnitude \(O(T^3)\). Their congruence at two makes \(D\) the fundamental discriminant of \(\mathbb Q(\sqrt{\Delta(w)})\). [Booker and Browning, Theorem 1.1 and Table 1](https://arxiv.org/pdf/1511.00601#page=2)

The cubic \(g_w\) is irreducible for all but finitely many \(w\), independently of the sieve. An integer root would divide \(K\), and each nonzero divisor \(a\) specifies the single parameter \(w=K/a+ua-a^2\). For the selected large parameters the splitting field \(H\) is therefore \(S_3\) with quadratic field \(\mathbb Q(\sqrt D)\). At \(p\in B\) it splits. Outside \(B\), the polynomial discriminant has valuation zero or one, so ramification is at worst a transposition. The resulting cubic field has discriminant \(D\) itself: outside \(B\) the polynomial has squarefree discriminant locally and inside \(B\) the field splits. Over the quadratic field the extension \(H/\mathbb Q(\sqrt D)\) is cyclic of degree three and unramified. For \(D>0\) every real place splits as the cubic has three real roots. The primes above \(P\) split as well, so their ideal classes map to zero in the corresponding order-three quotient of the class group. Including all previously ramified primes in \(P\) at each stage gives successively linearly disjoint normal closures, since their intersection would be unramified over \(\mathbb Q\) at all finite places. The local lifting, sieve and class-field deductions in this section are written proofs. [Bhargava, Shankar and Tsimerman, correspondence for nowhere totally ramified cubic fields](https://www.math.toronto.edu/~ila/BST.pdf#page=43)

## A square on an everywhere locally soluble plane

Let \(S=15+19845j\) and \(n=S^3+24\). For every integer \(j\) the plane of total \(S\) has integral points everywhere locally and has no integer point. In fact \(K=-8\), so each of the three hypothetical integer pair sums has absolute value at most eight, whereas \(|2S|>24\). At \(w=4(S-3)\) one nevertheless has
\[
 \Delta(w)=\bigl(8(S^2-3S+9)\bigr)^2 .
\]
The cubic at this coefficient, after \(T\mapsto T+3\), has constant coefficient \(-6S-1\equiv7\bmod49\) and both intermediate coefficients divisible by seven. It has no root modulo 49. At \(j=0\) this reads \(T^3-21T^2-105T-91\). The prime seven divides \(9n-S^3\), as the criterion predicts.

For the original plane, the small-prime conditions are \(S\equiv n\bmod2,\ S\equiv0\bmod5,\ S\equiv1\bmod7\). At three start from the triple \((8,14,S-22)\). Its cube sum agrees with \(n\) modulo 81, while \((14-(S-22))/3\) and \(14+(S-22)\) are both units there. The quadratic lifting lemma gives the exact level. All \(p\ge11\) follow from the existing uniform lifting theorem. Negation gives the corresponding obstruction on the opposite hard residue class. This excludes the prescribed total and coefficient test in this family. The original equation at these levels permits other totals. [Local theorem, global bound and modulo-49 certificate](FixedTotalSquareNearCube.lean)
