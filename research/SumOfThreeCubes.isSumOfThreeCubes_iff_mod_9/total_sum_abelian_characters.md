# Two unit characters decide integrality on one sum plane

Fix \(S,n\in\mathbb Z\) with \(K=(S^3-n)/3\) a nonzero integer and \(9n\ne S^3\). On the smooth affine plane \(U\) defined by \(x+y+z=S,\ x^3+y^3+z^3=n\), use the complementary pair sums
\[
      A=S-x,\quad B=S-y,\quad C=S-z.
\]
They satisfy \(A+B+C=2S,\ ABC=K\). There exists a computable prime \(\ell\) and a faithful character \(\chi\) of \(\mathrm{Gal}(\mathbb Q(\zeta_\ell)/\mathbb Q)\) such that \(U\) has an integral point if and only if it has an adelic point integral at every finite place and orthogonal to the two cyclic classes \((\chi,A),(\chi,B)\). One may take
\[
 \ell\ll \tau_3(|K|)\log(2+|K|+|S|),
\]
where \(\tau_3(k)\) counts ordered factorizations into three positive factors. Nevertheless, on **each fixed admissible noncube level**, for every fixed finite abelian field \(L/\mathbb Q\), an entire progression of integral sums on one real half-line has integral adelic points passing all tests of this kind over \(L\). The prime detecting integrality can depend on the plane.

## A prime that distinguishes the signed divisor triples

List the finitely many signed triples \(a b c=K\). For each with \(a+b+c\ne2S\), record the nonzero difference \(a+b+c-2S\). Choose an odd prime \(\ell\) dividing neither \(K\) nor any recorded difference. This choice works whether or not an integral triple exists. The number of signed triples is \(4\tau_3(|K|)\), and each difference has size at most \(3|K|+2|S|\). The logarithm of the product of their nonzero absolute values times \(2|K|\) is bounded by a constant times the displayed bound for \(\ell\). Chebyshev's lower estimate for \(\sum_{p\le y}\log p\) supplies a prime of the asserted size.

Given an integral adele \((P_v)\), set
\[
 a=\operatorname{sgn}(A(P_\infty))\prod_p p^{v_p(A(P_p))},
 \qquad
 b=\operatorname{sgn}(B(P_\infty))\prod_p p^{v_p(B(P_p))}.
\]
Define \(c\) in the same way. The factors are integers and \(abc=K\), by integrality, the product identity and its real sign. The quotient of each local unit value by its corresponding signed integer is a local unit at every finite place and is positive at infinity. For \(p\ne\ell\) its image under reciprocity in \(\mathbb Q(\zeta_\ell)\) is trivial. At \(\ell\) the image is its reduction modulo \(\ell\), up to inversion. Comparing with the principal idèle of the signed integer by global reciprocity, orthogonality to the first two classes gives \(A(P_\ell)\equiv a,\ B(P_\ell)\equiv b\bmod\ell\). Since all three are units at \(\ell\), the product forces the same congruence for \(C,c\). The sum now gives \(a+b+c=2S\bmod\ell\). Our choice of prime forces equality in \(\mathbb Z\), and the required triple is \((S-a,S-b,S-c)\). Conversely an integer point supplies a diagonal adele annihilating both classes. The Lean module checks the integer recovery bound and the signed prime-factor enumeration used below. [Integral factorization equivalence](RamifiedTotalSum.lean) · [Arithmetic certificate](TotalSumDivisorCharacters.lean) · [Local and global reciprocity](https://kskedlaya.org/cft/sec_connection.html)

These classes test all rational affine units once arbitrary finite abelian characters are allowed. In the projective model \(A+B+C=2S W,\ ABC=K W^3\) the boundary consists of \(O_A,O_B,O_C\), with \(A,B,C\), respectively, zero there. The divisor of the affine \(A/W\) is \(2O_A-O_B-O_C\), and likewise cyclically. The divisors of the first two units generate an index-three sublattice in the degree-zero boundary divisors. The difference between two distinct boundary points is nonprincipal on a smooth genus-one curve, and its triple is principal by the displayed divisors. Hence the principal boundary divisors are exactly that sublattice. Every rational affine unit is therefore a rational constant times \(A^i B^j\).

## An arithmetic progression passing every preassigned unit-character test

Fix admissible noncube \(n\) and a finite abelian field \(L\), and choose \(M\) with \(L\subset\mathbb Q(\zeta_M)\). Start with one integer \(S_*\) in the locally soluble progression, with \(S_*^3\ne n,9n\). Let \(T\) contain all primes of \(6nM\) and all primes up to seven. At each \(p\in T\) take an integral point on that sum plane. Its pair sums \(A_p,B_p,C_p\) are nonzero. Smoothness of the exact fiber over \(\mathbb Q_p\) provides a local analytic section of the total-sum map near this point. Thus for \(S\) sufficiently close to \(S_*\) we can keep all three valuations fixed and their unit parts arbitrarily close to those of \(A_p,B_p,C_p\). Smoothness over \(\mathbb Q_p\) suffices even at bad reduction. [All-prime progression, proved in Lean](TotalSumLocalProgression.lean)

We prescribe two global factors. Put \(a_0=\prod_{p\in T}p^{v_p(A_p)}\) and likewise \(b_0\). Choose \(a=\epsilon_1 a_0 q_1,\ b=\epsilon_2 b_0 q_2\) for distinct primes \(q_i\notin T\), demanding that \(a/A_p,b/B_p\) be as close to one as necessary at every \(p\in T\). For \(a\), this is one invertible congruence class for \(q_1\) by CRT. Either sign can be used before requiring \(q_1\equiv2\bmod3\). Exactly one sign makes this condition compatible with the prescribed 3-adic unit. Dirichlet supplies the primes in the resulting class, independently for \(a,b\). Cubing is bijective modulo \(q_i\), and \(q_i\nmid3n\). Prescribe \(v_{q_i}(S^3-n)=1\) by a suitable residue modulo \(q_i^2\). Combine these two residues with sufficiently close agreement with \(S_*\) at \(T\), keeping \(S\) in the original locally soluble progression. The resulting \(S\)'s form an arithmetic progression. For all of them \(c=K/(ab)\) is an integer, and its valuations and unit parts at \(T\) match the local values to the prescribed precision.

Away from \(T\), construct integral points with the valuations of \(a,b,c\) coordinatewise. If \(p\nmid K\), all three are units both globally and at any available local integral point. If \(p\mid K\), exactly one of the global factors has positive \(p\)-valuation. It is \(a\) at \(q_1\), \(b\) at \(q_2\) and \(c\) elsewhere. Here \(p\nmid n\), \(p\ge11\), and \(S\) is a unit. Put the factor that should have positive valuation equal to zero modulo \(p\), and choose two nonzero residues for the others with sum \(2S\). Fix one of these units and lift the other by Hensel's lemma in the product equation. For example if \(C\) should be small and \(B\) is varied, the derivative of \(AB(2S-A-B)\) at \(C=0\) is \(-AB\ne0\bmod p\). The lifted small factor then has exactly \(v_p(K)\), as required.

Choose a real half-line on which \(K\) has the sign of \(S\) and the three assigned global factors do not all have that sign. This is possible by selecting the sign of \(S\) opposite to that of \(a,b\) when those have the same sign. For opposite signs of \(a,b\) either half-line works. For large positive \(S\) with the resulting pattern, two factors are negative. The triple \((-u,-u,2S+2u)\) with \(u>0\) runs through every positive product, and a permutation assigns the required signs. Negation covers the other half-line.

At every value of \(S\) in this progression on the chosen half-line, omitting singular fibers, we have thus built one integral adele with exactly the valuations and signs of the global factors. At \(p\mid M\), the factors have the same local unit parts modulo \(p^{v_p(M)}\). At \(p\nmid M\) every local-unit quotient acts trivially on \(L\). Global reciprocity proves orthogonality simultaneously for every character factoring through \(L\) and every rational affine unit. The proof provides integral adeles, while an integer representation still requires equality of the three global factors' sum with \(2S\).

## A positive-rank example from the 114 handoff

The supplied rational half has integral total \(S=-6961842\). Its sum plane is smooth, and the marked affine point is nontorsion since every affine rational torsion point on a smooth integral sum plane is integral. It furnishes local integral points away from 2. At 2, residues \((1,0,1)\) have the required even total and cube sum, and fixing the total leaves an odd partial derivative, so the solution lifts. Nevertheless this plane has no integer point. Its product is
\[
 K=-2\cdot308597\cdot69880621\cdot2607791.
\]
No signed triple with this product has sum \(2S\) even modulo 53. The certificate proves the exact impossibility in Lean by checking the prime factors and all signed allocations. Thus the two characters over \(\mathbb Q(\zeta_{53})\) already detect the failure on this positive-rank plane. [Lean certificate](TotalSumDivisorCharacters.lean) · [Torsion theorem](total_sum_torsion_integrality.md) · [Marked point](HalfPointRadialPlanes.lean)
