# A genus-four obstruction for quadratic pair sums on a moving target

If \(x,y,z\in\mathbb Q[t]\) satisfy \(x^3+y^3+z^3=t\) and the sum of the two dominant polynomial summands has degree two, rescaling brings that pair sum to
\[
 S_q(t)=q^2t(1-t)/3,\qquad q\in\mathbb Q^\times.
\]
For all \(q\) outside a thin subset of the parameter line there is no triple of even rational functions with this pair sum. In particular this holds whenever \(q\) is a 5-adic unit and is an 11-adic unit with \(q^6\equiv3\pmod{11}\), for instance \(q=3\). The criterion treats representations generically in the target \(t\). An integer triple on a single fiber need not come from a generic section.

To obtain the normalization, Vaserstein's Lemma 5 gives \(z(0)=0\), hence \(x(0)=-y(0)=a\). Differentiating the identity at zero gives \(3a^2 S'(0)=1\). The other root of \(S\) is rational and nonzero, and evaluating there shows it equals \(r^3\) with rational \(r\ne0\). Replace the old argument by \(r^3t\), divide all three entries by \(r\), and take \(q=r/a\). [Vaserstein, Lemma 5](https://doi.org/10.1090/S0025-5718-1991-1052104-3)

## Two-descent

Put \(S=S_q\), \(F=t-S^3/4\). The smooth completion of \(C:v^3=F(t)\) is a cyclic cubic cover geometrically with six simple finite branch points and three geometric points at infinity, hence has genus four. A multiple zero away from 0 would require \(t=2/5\) and \(q^6=3125=5^5\), impossible over the rationals. The associated elliptic curve over \(K=\mathbb Q(t)\) is
\[
 E:Y^2=X^3+27S^3F,\qquad X=-3Sz,\quad Y=9S^2(x-y)/2.
\]
There is no rational 2-torsion as \(F\) has simple zeros. Complete 2-descent sends a finite point to the class of \(\delta=X+3Sv\) in \(\mathbb Q(C)^*/\mathbb Q(C)^{*2}\). Its norm is \(Y^2\) and the kernel is \(2E(K)\). [Gillibert, Hallouin and Levin, complete 2-descent](https://arxiv.org/abs/2306.11353)

Let \(O=(0,0)\), \(P=(1,1)\), and let \(Q\) denote the closed degree-two point over \(t=1\) whose two geometric ordinates are the nontrivial cube roots of unity. Every place of \(\delta\) outside \(Q\) has even valuation. At zeros of \(F\) the cubic extension is totally ramified with residue degree one. At infinity the leading coefficient of \(F\) is \(q^6/108=(q^2/3)^3/4\), a rational noncube. There is a single unramified place of residue degree three. In each case the square norm forces even valuation. Above \(t=1\) the norm forces the valuation at \(P\) even. Any remaining finite base place has unit \(3S\) and unit \(F\), with separable residue cubic. A pole of \(X\) has even order by the Weierstrass equation. For integral \(X\), a zero of \(\delta\) can only lie at the simple rational residue root \(-X/(3S)\), and the square norm gives even order there.

If \(\operatorname{ord}_Q\delta\) is odd, write \(\operatorname{div}(\delta)=2D+Q\). Since \(\operatorname{div}((t-1)/t)=P+Q-3O\), this implies \(2[D+O]=[P-O]\) in \(J(\mathbb Q)\), where \(J=\operatorname{Jac}(C)\). If every valuation is even, the half-divisor class has order dividing two. If \(J(\mathbb Q)[2]=0\), the half-divisor is principal over \(\mathbb Q\) and \(\delta=d h^2\) for \(d\in\mathbb Q^*\). The norm makes \(d^3\) a square in \(\mathbb Q(t)\), so \(d\) is a rational square. Thus
\[
 J(\mathbb Q)[2]=0,\quad [P-O]\notin2J(\mathbb Q)
 \quad\Longrightarrow\quad E(K)=2E(K).
\]
The surface has a simple zero of its short coefficient at each root of \(F\) away from \(0\). Such a fiber is type II in characteristic zero. Its additive connected group, trivial component group, and torsion-free formal group preclude geometric torsion. The finite nonconstant sextic twist has zero constant trace (also implied by additive reduction), so Lang–Néron gives finite generation. Therefore \(E(K)=0\).

## Finite-place certificates and thinness

For an 11-adic unit with \(q^6=3\bmod11\), the genus-four curve has good reduction because \(5^5=1\bmod11\). Put \(h=3+10t+6t^2\). Exactly in \(\mathbb F_{11}[t]\),
\[
 h^3-F=3^3(1+6t+9t^2+7t^3)^2 .
\]
The function \(f=v-h\) then has everywhere even divisor. Over finite places any coincidence \(v=h\) is on the unique branch with that coordinate except possibly at \(h=F=0\). Such a common root would be simple in \(h^3-F\) by squarefreeness of \(F\), impossible. The degree of \(h^3-F\) is six, so there is no leading cancellation at any point at infinity and every pole has order two. Weil reciprocity therefore makes \(f(P)/f(O)\) a square if \([P-O]\) doubles a rational divisor class. To see this directly, move a degree-zero rational divisor representing the half away from the supports of \(f,P,O\), and evaluate a principal relation \(P-O=2D+\operatorname{div}(g)\) using \(f(\operatorname{div} g)=g(\operatorname{div} f)\). The curve has a rational point, ensuring rational divisor representatives. In this example the ratio is 6, a nonsquare modulo 11. Properness of the good Jacobian gives the same exclusion over \(\mathbb Q\). [QuadraticMovingPair.lean](QuadraticMovingPair.lean)

For every 5-adic unit, \(q^6\bmod5\) is 1 or 4. Both fibers are smooth. In characteristic five, differentiating \(t^2(1-t)^3\) gives \(2t(1-t)^2\), which never vanishes at a root of \(108-q^6t^2(1-t)^3\). The point counts for extension degrees one through four are
\[
\begin{array}{c|rrrr|r}
q^6&N_1&N_2&N_3&N_4&\#J(\mathbb F_5)\\\hline
1&6&24&126&564&585\\
4&6&34&126&574&725 .
\end{array}
\]
For odd extension degree the cube map is bijective and the cover has one rational infinity. The even-degree counts enumerate \(\mathbb F_{625}=\mathbb F_5[s]/(s^4-2)\) and \(\mathbb F_{25}=\mathbb F_5(s^2)\), including cube roots of the leading coefficient at infinity. The polynomial \(s^4-2\) is irreducible since 2 is a nonsquare mod 5, and a square root \(u\) of 2 in \(\mathbb F_{25}\) has \(u^{12}=2^6=-1\). For the genus-four zeta numerator \(1+a_1T+\cdots+5^4T^8\), the Newton identities give \((a_1,a_2,a_3,a_4)=(0,-1,0,-15)\) or \((0,4,0,-5)\), and the functional equation gives the indicated values at 1. The odd orders preclude rational 2-torsion in the good Jacobian. [QuadraticMovingPairCounts.lean](QuadraticMovingPairCounts.lean)

Over the parameter line with the six geometric exceptions \(q^6=3125\), zero and infinity removed, the curves give a smooth projective family with two rational sections and an abelian scheme of Jacobians. The nonzero 2-torsion and the preimages of \([P-O]\) under multiplication by 2 give two finite étale covers. Neither has a degree-one component over \(\mathbb Q\), as a rational generic section extends across this normal base by finiteness and would specialize to a point above \(q=3\), contrary to the two respective modular obstructions. Hence the exceptional parameters for either condition form a thin subset of the rational line. This step uses the usual definition of thin sets. It yields no individual conclusion for an exceptional \(q\) without a further test. The mod-11 identities and finite-field enumeration are the Lean portions. The divisor, descent, and thin-set arguments are mathematical deductions. [Serre, *Topics in Galois Theory*, §3](https://indico.math.cnrs.fr/event/11410/attachments/4760/7351/SerreTopicsGaloisTheory.pdf)
