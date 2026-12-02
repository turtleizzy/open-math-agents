# A small prime companion with small overlap at every source

Fix a nonzero admissible noncube \(n\), a reduced prime progression, and \(\epsilon>0\). For every affine rational point \(A\) on \(X_n\) of sufficiently large exact denominator \(d\), there is an ordinary chord through \(A\) with distinct affine rational companions \(B,C\) such that
\[
 \begin{gathered}
 D(B)=q\ \text{is prime in the prescribed progression},\qquad
 q\nmid d D(C),\\
 q\ll_{n,m,r,\epsilon}(\log d)^{3+\epsilon},\qquad
 \gcd(d,D(C))\ll_{n,m,r,\epsilon}(\log d)^{c}
 \end{gathered}
\]
for a fixed \(c=c(n,m,r,\epsilon)\). The estimate is uniform in the three incoming numerators and places no conditions on the exponents or number of prime factors of \(d\). For instance one may obtain an exponent 6 for the prime bound without optimizing the parameters. The remaining denominator itself only has the bound \(D(C)\ll H(A)^2q^2\), with \(H(A)\) the primitive projective height, from the degree of the polar. Thus the estimates jointly make one entire child and the portion retained from the old denominator small. They do not yet control the new factors in the other child.

## Prime parameters and counts at old prime powers

Use a fixed nodal chart and its six numerator permutations, on the fixed Heath-Brown–Moroz shrinking boxes of parameter height \(O(X)\), area \(V\gg X^2/(\log X)^{C_0}\) and \(\gg V/\log X\) distinct prime values \(q\asymp X^3\). A fixed integral transformation or translation of the box changes geometric constants only. Keep one parameter per distinct prime. The underlying integer binary parameters have bounded common content, since the cubic input has value a fixed scalar times a prime and their common content cubed divides this value. Each resulting point has primitive coordinates \(O(X^3)\). After excluding a fixed finite number of primes the six-permutation argument gives at least two choices satisfying \(\mu(B,A)\ne0\bmod q\) for each \(q\nmid d\). Because \(q\) is then a unit in \(A\)'s denominator and divides \(B\)'s denominator, this guarantees a nonzero fourth coordinate modulo \(q\) for the residual, as well as \(q\nmid D(C)\). Select one such permutation, separately for each candidate. For an upper bound on bad candidate counts we sum over all six fixed charts. [Source prime chart and sieve estimates](nodal_torus_prime_source_factorization.md) · [Prime polar and six permutations](fixed_prime_companion_menu.md)

At an old prime power \(p^k\mid d\), if it also divides the raw residual denominator, then
\(\mu(A,B)\equiv0\bmod p^k\), because \(q\nmid d\). The implication also holds when it divides the reduced denominator. Write \(\Phi(u,v)\) for the fixed cubic normalization of the chosen permutation, with integral coefficients after a fixed scaling. The raw \(\Phi\) is an integer multiple of the primitive \(B\), up to sign, so the parameter satisfies the integral binary cubic congruence
\[
                 f_A(u,v)=\mu(A,\Phi(u,v))\equiv0\bmod p^k.
\]
For all good old primes, \(f_A\) has a unit coefficient. This follows since the primitive squared numerator vector of \(A\) cuts a nonzero linear form on the chart's plane modulo \(p\); that plane has nonzero fourth-coordinate coefficient, and its reduced image spans it. At a fixed bad prime there is a constant \(b_p\) such that either \(v_p(d)\le b_p\) or the coefficient content of \(f_A\) has valuation at most \(b_p\). Indeed at every point of the projective \(p\)-adic boundary the restriction of its tangent form to the chart is nonzero in characteristic zero. The minimum coefficient valuation after primitive local normalization is bounded on a neighborhood of this compact boundary. Away from that neighborhood the valuation of \(d\) is bounded. A maximum over the six charts suffices. The bounded parameter content at this prime can also be absorbed in \(b_p\), as the form is cubic. Put \(b_p=0\) elsewhere, enlarging the fixed bad set for any parameter-lattice index. All depths \(k\le b_p\) contribute at most a fixed constant to the logarithm of any gcd. This argument works even if, at a different source of bounded \(p\)-denominator depth, the restricted polar is identically zero.

For \(k>b_p\), the eligible primitive parameters belong to at most three projective direction classes modulo
\[
                        m=p^e,\qquad e=\lceil(k-b_p)/3\rceil.
\]
Here is the interpolation proof. Divide the binary cubic by its coefficient \(p\)-content and use primitive local parameter representatives. If four different directions modulo \(p^e\) satisfied the congruence, interpolate the homogeneous cubic over \(\mathbb Q_p\) through these four representative vectors \(v_i\). The basis polynomial for \(v_i\) is
\(\prod_{j\ne i}\det(x,v_j)/\prod_{j\ne i}\det(v_i,v_j)\). Each determinant in the denominator has valuation at most \(e-1\), as the directions are distinct and primitive. The numerator coefficients are integral, and the interpolation coefficient (the value at \(v_i\)) has valuation at least \(k-b_p>3(e-1)\). Every coefficient of the primitive cubic would be divisible by \(p\), a contradiction. Each class corresponds to the index-\(m\) lattice \(\det(x,v_i)\equiv0\bmod m\). It contains all original bounded-content parameter pairs whose primitive directions are in the class.

Within the entire box of height \(O(X)\), each class contains at most \(O(1+X^2/m)\) parameter pairs of bounded common content. Order primitive representatives on the real projective circle. For distinct directions their determinant is a nonzero multiple of \(m\); their angular separation is consequently at least a constant times \(m/X^2\) when two such directions exist. Multiplying primitive representatives by any of the bounded integer contents costs a fixed factor. This estimate is uniform in \(m,p,A\), and the represented direction. [Root-lattice counting context](squarefree_cubic_slope_lattices.md)

## Weighted upper sieve and the choice of the box

Fix \(0<\alpha<1\) and choose a fixed positive \(\gamma\) so \(\alpha+\gamma<1\). For each above lattice of index \(m\le X^\alpha\), the upper-bound sieve for prime values of the chart cubic gives a main upper bound \(O(V/(m\log X))\), with the following total error estimate. Intersect its lattice with the chart's fixed scalar congruence condition, which is either empty or has index \(\gg m\) in the ambient integer parameter plane. Outside the fixed chart primes and \(p\), CRT gives the usual prime-root densities of the irreducible cubic \(F\). At a good prime \(l\) the excluded fraction is \((1+(l-1)r_F(l))/l^2\), where \(r_F(l)\) is the number of projective roots. Prime-ideal Mertens in its cubic field gives the dimension-one upper sieve. Omitting \(p\) costs a bounded factor independent of \(p\). Use squarefree sieve level \(X^\gamma\) and sifting range \(X^{\gamma/s_0}\) for a sufficiently large fixed \(s_0\). At squarefree sieving index \(j\) the counting remainder per direction class is \(O(j^{o(1)}(X+mj))\), allowing a fixed constant for the chart. Indeed the direction lattice has exactly \(m\) residue pairs modulo \(m\), and a good \(l\mid j\) permits at most \(3l\) pairs where \(F\equiv0\bmod l\). CRT gives at most a fixed multiple of \(mj3^{\omega(j)}\) residue pairs of scalar period a fixed multiple of \(mj\). Each contributes its expected area plus \(O(X/(mj)+1)\), by counting a fixed square lattice in the box or its fixed linear image. The product of these two bounds gives the stated remainder. Each \(m=p^e\) occurs for at most three depths \(k>b_p\), with at most three classes per chart. Summing the remainders for \(m\le X^\alpha,\ j\le X^\gamma\), including weights \(\log p\) and any divisor-power weights for upper-sieve coefficients, gives
\[
 O\!\left(X^{o(1)}(X^{1+\alpha+\gamma}+X^{2\alpha+2\gamma})\right)
                         =o(V/\log X).
\]
No prime-value lower bound in a growing modulus is being assumed here. The old lattices are used only for upper estimates. [Fixed-chart upper-sieve calculation and references](nodal_torus_prime_source_factorization.md)

The small-\(m\) contribution to the sum of candidate logarithmic gcds is at most
\[
 O\left(\frac{V}{\log X}\sum_{p\mid d}\sum_{e\ge1}\frac{\log p}{p^e}\right)
       +o(V/\log X)
             \ll \frac{V}{\log X}\,(1+\log\log d).
\]
For the final inequality, use prime Mertens up to \(\log d\). Above \(\log d\), the sum of \(\log p/p\) over divisors is \(O(1)\) from \(\sum_{p\mid d}\log p\le\log d\). For all \(m>X^\alpha\), the elementary angular count gives total contribution
\[
     O\left(\log d+X^{2-\alpha}\log d\right),
\]
since \(\sum_{p^k\mid d,\ k\ge1}\log p=\log d\). This bound includes all the moving prime-power exponents, with no dependence on the size of the numerators.

Take \(X=(\log d)^L\) with fixed \(L>1,\ L\alpha>1\). The last bound is \(o(V/\log X)\). Removing the at most \(\omega(d)\le\log d/\log2\) prime values dividing \(d\) leaves \(\gg V/\log X\) candidates. Dividing the weighted bound by this count shows that at least one actual \(q\)-good candidate has logarithmic gcd \(O(1+\log\log d)\). The constants are independent of the source. For sufficiently large \(d\) the bound is less than \(\log d\), which excludes a tangent at the old point, and the nonzero new-prime polar excludes a tangent at the companion. The residual is affine by its nonzero denominator modulo \(q\). For \(L=2,\alpha=2/3,\gamma=1/12\) this proves the exponent 6. Given \(\epsilon>0\), choose \(L\in(1,1+\epsilon/3)\) and \(\alpha\in(1/L,1)\) to obtain the claimed \(3+\epsilon\).

## A smaller companion and the elementary common divisor calculation

If one prefers \(q\ll(\log d)^{3/2+\epsilon}\), using just the determinant-spacing bound at *all* powers and \(X=(\log d)^{1/2+\epsilon/4}\) gives
\[
 \log\gcd(d,D(C))\ll 1+(\log\log d)^{C_0+2}
\]
by the same averaging. Indeed the total before division by the prime count is \(O(\log d+X^2(1+\log\log d))\). This version dispenses with the upper sieve beyond the original prime-value input. The exponent \(C_0\) here is any fixed exponent valid in the shrinking-box area bound above.

There is also a direct all-old-primes criterion for denominators with \(s=\omega(d)\) and least prime factor \(>c_\epsilon(s+2)^{18+\epsilon}\). In that case both gcds are exactly one with \(q\ll_\epsilon(s+2)^{3/2+\epsilon}\), with implied constants allowed to depend on the fixed chart. To see the uniform size, the mutual geometric exclusions for constructing each new six-permutation prime block in the companion-menu note remove only \(O(1)\) chart parameters per previous block, by intersecting a bounded number of fixed-point tangent lines with the degree-three chart. The initial within-block exclusions are fixed and finite. Thus \(2s+1\) blocks of projected coefficient height \(\ll Q\) can be selected in a single fixed HBM box, where \(Q\ll_\delta(s+2)^{3/2+\delta}\), using the shrinking-box area bound and taking \(\delta>0\) arbitrarily small. For two different projected anchors \(V_i,V_j\), the nonzero dual sextic value on their joining line
\[
                  \Delta_{ij}=F_{\rm dual}(V_i\times V_j)
\]
has absolute value \(\ll Q^{12}\). Every prime larger than this bound preserves nontangency and distinctness for every pair; it also misses \(6n\) and all chosen \(q\) on increasing the constant. The finite-menu proof now applies with explicit threshold (take \(12\delta<\epsilon\)). [Geometric menu](fixed_prime_companion_menu.md)

For an exact check at prime powers, set \(U=(A_0^2,A_1^2,A_2^2)\). If \(p^k\mid d\) and it divides both raw residual denominators paired to \(V_i,V_j\) whose denominators are units at \(p\), then \(U\cdot V_i=U\cdot V_j=0\bmod p^k\). The cross-product identity gives \(U\times (V_i\times V_j)=0\). As one coordinate of \(U\) is a unit modulo \(p^k\), \(V_i\times V_j\) is a multiple of \(U\) in that ring. The polynomial \(F_{\rm dual}(A_0^2,A_1^2,A_2^2)\) is the product of four signed sums of the cubes of the \(A_i\), one of them \(nd^3\). Homogeneity therefore forces \(p^k\mid\Delta_{ij}\). This exact calculation bounds the gcd of the two common-overlap integers and directly explains the exponent 12 in the roughness cutoff. The ring factorization and common-power dual identity have a separate kernel certificate. The analytic bounds and interpolation estimates in this note are deductions on paper. [Dual-resultant identities](PrimeCompanionDualResultant.lean)

## Arbitrary prescribed support, including newly introduced primes

The avoidance integer may be chosen independently of the old denominator. For the chart and a geometric source \(A\in X_n\), consider the entire binary sextic
\[
 G_A(t)=\mu(\Phi(t),A)A_3-\mu(A,\Phi(t))\Phi_3(t).
\]
It is nonzero for **every** such \(A\). If \(A\) is affine, evaluate at all three directions above the chart boundary. Vanishing there would force the three numerators of \(A\) to be zero by the square-coordinate interpolation, contradicting \(nA_3^3\ne0\). If \(A\) is at infinity, the formula reduces to \(-\mu(A,\Phi(t))\Phi_3(t)\), and the nonzero linear form \(\mu(A,\cdot)\) cuts a plane different from the chart's. This works over the full algebraic closure. Consequently the seven homogeneous coefficient quadrics of \(G_A\) and the equation of the surface have no common projective zero. There is a fixed positive integer divisible by the gcd of the seven coefficients at **every** primitive integral source. Indeed homogeneous Nullstellensatz and clearing denominators put fixed integer multiples of some powers of each \(A_i\) in the ideal of the quadrics and surface equation. At each prime apply the identity at an \(A_i\) which is a unit. This includes affine points approaching any bad-reduction fiber and the finitely many permutations of the chart. [Boundary nonvanishing certificate](ArbitrarySourceCoprimeChords.lean)

For any \(m\ge1\) and any \(A\) of exact denominator \(d\), the preceding argument gives an ordinary chord with
\[
 q\nmid mdD(C),\qquad q\ll (1+\log(2md))^{3+\epsilon},\qquad
 \gcd(m,D(C))\ll(1+\log(2m))^c .
\]
All constants still depend only on the target, progression and \(\epsilon\). For \(md\) large take \(X=(\log(2md))^L\) as above, with a sufficiently large fixed lower cutoff for \(X\) taking care of bounded \(md\). To sum the logarithmic gcd with \(m\), simply use the unrestricted sextic \(G_A\) in place of the old-polar cubic. Divisibility of the actual denominator implies divisibility of the raw evaluation. The fixed coefficient and parameter contents affect only bounded depths at fixed primes. Interpolation at seven directions gives at most six projective classes modulo \(p^{\lceil(k-b_p)/6\rceil}\). Thus each modulus occurs for at most six depths, and the upper bounds with \(\log m\) in place of \(\log d\) follow as before. Removing \(q\mid md\) takes at most \(O(\log(2md))\) candidates. This proof actually keeps a positive proportion of all primes in the chosen box with the stated bounds, by increasing the fixed constant in the logarithmic-gcd bound and applying Markov's inequality to the one retained parameter per distinct prime.

For this extension one must ensure the result is ordinary even when \(m\) does not contain \(d\). The six permuted chart planes are distinct: the chosen center has numerator profile proportional to a permutation of \((2,1,0)\) modulo a fresh prime larger than three, so its three squared coefficients are distinct. They have the same nonzero fourth-coordinate coefficient. At most one chart plane can therefore equal the tangent plane of \(A\). At least two permutations are available at \(q\), so choose one outside any such chart. For each of the other five or six charts its intersection with the tangent plane of \(A\) removes at most three further parameters, uniformly in \(A\). A tangent at the varying endpoint and an infinite residual are already excluded by the new-prime polar.

If the bound on \(q\) is omitted there is a uniform \(K\), independent of \(A,m\), such that \(\gcd(m,D(C))\mid K\) and \(q\nmid mdD(C)\) for infinitely many distinct prime companions for every \(A,m\). At good \(p\mid m\), \(G_A\bmod p\) is a nonzero sextic by the coefficient bound. Avoid its at most six projective roots together with the at most three of \(F\) at \(p>7\). At a fixed bad \(p\), use a nonempty prime-eligible \(p\)-adic parameter ball with \(p\)-integral affine companion as in the preceding note. For each projective \(A\) some parameter there has \(G_A\ne0\); compactness of the **whole** projective \(X_n(\mathbb Q_p)\) bounds the depth uniformly after choosing from a finite subcover. CRT and the translated prime theorem then apply. For fixed \(A\) the resultant with its new-prime polar excludes only finitely many \(q\). Pick a chart different from its tangent plane to obtain ordinary intersections. [Unrestricted-prime CRT and compactness](arbitrary_source_coprime_chords.md)

For a fixed incoming point this also controls the small prime factors of the moving residual, including those not occurring in \(d\). First preserve the bounded old gcd by fixed chart congruences as just described. At this fixed \(A\), every sufficiently large new prime has the new-polar property on the chart of choice. Given \(\eta>0\), there is \(\delta>0\) such that infinitely many of these prime companions \(q\asymp X^3\) give
\[
    \prod_{p\le X^\delta}p^{v_p(D(C))}\le X^\eta,\qquad
    \sum_{p>X^\delta}v_p(D(C))\le (6+o(1))/\delta .
\]
The second estimate follows from \(D(C)\le c_A X^6\). For the first, set
\[
    m_X=\prod_{p\le X^\delta}p^{\lfloor\log(c_A X^6)/\log p\rfloor}.
\]
This captures the entire contribution in question, and \(\log m_X=O_{A,\delta}(X^\delta)\) by the elementary prime-counting upper bound. Fix \(\alpha=1/3,\gamma=1/12\). For every fixed \(\delta<\alpha\) the large-modulus error divided by the number of primes is \(o(1)\). In the small-modulus main term use \(\sum_{p\le X^\delta}\log p/(p-1)\le C(1+\delta\log X)\), with the chart and sieve constants independent of \(\delta\). Take \(\delta\) sufficiently small relative to \(\eta\). The expected logarithmic smooth part is then less than \(\eta\log X/2\) for all sufficiently large \(X\); at least half the selected prime inputs satisfy the assertion. The factor of size \(X^\eta\) may still contain an unbounded number of distinct small prime factors.
