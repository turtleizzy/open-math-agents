# Selecting a single multiple on a pair-sum plane

This note gives a fixed-level consequence of [the pair-sum calculations](Dec26Endpoint63PairSum.md) and an independent review of the seven endpoint papers. The new [Lean file](Dec26EndReviewSelection.lean) proves the index bound and selection implications from explicit local hypotheses. The geometric and valuation arguments establishing those hypotheses are on paper.

## The first possible integral multiple

Take a rational affine point \(P=(x,y,z)\) at an integer level \(n\ne0\). Put \(s=x+y,\ \Delta=4n-s^3\) and assume \(s\Delta\ne0\). Use the unique point at infinity on this plane as origin. Suppose \(P\) has infinite order. Put \(D_i=D([i]P)\) for the positive common denominator, \(D=D_1\). We consider \(i\ge1\).

For every \(p\mid D\), write \(e=v_p(D)\). Either no multiple of \(P\) is integral at \(p\), or the indices integral at \(p\) are **precisely the odd multiples of one positive integer \(h_p\)**. In this second case
\[
     h_p\le p^e \quad(p\text{ odd}),\qquad h_2=3 \quad(p=2).
\]
In particular the least successful local index can be computed by testing these finitely many indices directly in the rational group. At two it suffices to test \([3]P\). A nonintegral \(s\) immediately excludes an integral endpoint.

If every initial prime can be cleared individually, form
\[
         \lambda=\mathop{\rm lcm}_{p\mid D} h_p,\qquad
         \lambda=1\ \text{for}\ D=1.
\]
Simultaneous clearing of all initial primes is possible exactly when the \(h_p\) have the same 2-adic valuation, with this condition vacuous for \(D=1\). For \(D>1\) and compatible valuations the simultaneous indices are precisely the odd multiples of \(\lambda\). For **every** \(k\) such that \((D_k,D)=1\),
\[
                 \lambda\mid k,\qquad D_\lambda\mid D_k .
\]
Thus there is an integral multiple if and only if \(D_\lambda=1\). If \(\lambda\) clears the initial primes and fails this test, **any one prime** of \(D_\lambda\) is a common obstruction for every multiple clearing those initial primes. In particular two multiples with coprime denominators, each separately coprime to \(D\), suffice to deduce integrality at \(\lambda\). A finite set witnessing failure always needs at most \(\omega(D)+1\) primes.

The bound is
\[
       \lambda\le D\quad\text{unless }v_2(D)=1,\qquad
       \lambda\le 3D/2\quad\text{always}.
\]
Whenever any integral multiple exists, the starting \(z\) is integral and
\[
   D^2 \prod_{p\mid D} p^{v_p(n)} \ \mid\ s ,
\]
with one extra factor of three on the left if \(3\mid D\). Consequently \(4\lambda^2\le9|s|\), independently of the height of \(P\). For squarefree integral \(|s|\) a point having any integral multiple must itself be integral.

This is a finite selection result in **one prescribed cyclic subgroup**. A choice of a subgroup passing the test for each \(n\) is still missing. In particular, independent points on varying planes do not furnish the two required multiples. The prime \(q\) from [the tangent construction](Dec26Endpoint63LocalCube.md#prime-values-on-the-final-tangent) is a pole of \(s\) and already fails the first test.

## Proof at odd primes

If \(s\) has a pole at \(p\), it persists. Otherwise use the notation \(a,j,g,b,\theta,U,V\) of [PairSum, lines 24–64](Dec26Endpoint63PairSum.md#odd-primes), with \(v_p(p)=1\) even in extensions. Here \(j=v_p(s), g=v_p(\Delta)\). On the good model write \(a=0\) off the formal subgroup, and take \(a\) to be formal depth on it. Both the formal filtration and reduction are compatible with multiplication. Positive depth strictly increases under \([p]\), by the integral formal series with linear coefficient \(p\). Multiplication by a \(p\)-adic unit preserves it. For the deeper logarithmic calculation below, [Silverman IV.6.4 and VII.2](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=150) give the isomorphism at every depth \(>1/(p-1)\).

If \(\theta\le0\), the denominator exponent is nondecreasing with formal depth, so the old pole persists. Let \(\theta>0\). A positive starting depth again precludes integrality, since then the exponent is at least \(3a+\theta>0\) at every multiple. At depth zero \(z\) is integral and
\[
                 e=\theta-v_p(V(P))>0.
\]
Integrality of a multiple is equivalent to reduction to a nonidentity point of order two and \(v_p(V)\ge\theta\). For such a reduction the doubled formal depth equals \(v_p(V)\), by the tangent formula also when this valuation is positive but below \(\theta\). The existence of an integral multiple implies \(v_p(n)=g\) and \(3\mid g\) by the cube computation at that multiple. Explicitly, \(j\ge g+1\) gives \(v_p(4n)=g\), and
\[
          n/z_i^3=(1+s^3/\Delta)/(1-B_i^2)
\]
is a unit at the integral multiple. Here \(B_i\) denotes the ordinate before the extra good-model substitution at three. For \(p\ge5\) the ratio is one modulo \(p\), and for three it is one modulo nine, proving the local cube assertion of PairSum.

First suppose \(v_p(V(P))>0\). The reduction of \(P\) has order two, so only odd multiples can be integral. For an odd index \(k\) the depth of \([2k]P\) depends only on \(v_p(k)\), by the unit calculation. Each additional multiplication by \(p\) raises that depth by **at least one**. Indeed the depths are strictly increasing and all belong to \(\theta+\mathbb Z\), since they equal \(v_p(V([k]P))=\theta+v_p(x_k-y_k)\). Thus the first successful power \(h_p=p^b\) has \(b\le e\), and the successful indices are exactly its odd multiples. This also covers every possibility at three, where \(\theta=(2j-2g-1)/4\) is never integral. The discrete step avoids assuming that the logarithm is isometric at initial depth \(1/4\). At three \(j\ge g+2e+1\), and elsewhere \(j\ge g+2e\).

In the remaining case \(p\ge5,\ v_p(V(P))=0,\ j=g+2e\). Suppose a successful index exists. Then \(g=3t\) as just shown. Write \(s=p^{3t+2e}u,\ \Delta=p^{3t}v\) with \(u,v\) units. Use the good model over the **original** local field
\[
 X=-12u z/p^t,\qquad Y=36u^2p^e(x-y),\qquad
                   Y^2=X^3+432u^3v .
\]
Direct substitution proves the equation. Over the extension in PairSum these coordinates differ from \(U,V\) by unit scalings, since \(\lambda_0^6=432\Delta\) gives \(v_p(\lambda_0)=t/2\) for the coordinate normalizer \(\lambda_0\). In particular the reduction order is unchanged, and is bounded by the group size over \(\mathbb F_p\).

The reduction of \(P\) must have even order \(2r\) to reach nonidentity two-torsion. The [Hasse bound](https://math.mit.edu/classes/18.783/2021/LectureNotes7.pdf#page=2) gives \(2r\le p+1+2\sqrt p<2p+2\), hence \(r\le p\). Exactly the odd multiples of \(r\) have order-two reduction. At \([r]P\) the depth of its double is an integer at least one. The same depth argument now gives \(h_p=r p^b,\ b\le e-1\), proving the bound. This step allows \(r\) even and \(r\) coprime to \(p\). In particular one cannot generally substitute \(D\) for \(\lambda\).

## Proof at two

For \(s\) integral use [PairSum, lines 66–85](Dec26Endpoint63PairSum.md#two). Unless \(j\ge1\) and \(1+\theta>0\) where \(\theta=(j-g)/2\), the denominator exponent is nondecreasing in depth. Assume a successful index exists in the exceptional case. Its depth is \(1/3\), with \(v_2(B)\ge 1+\theta>0\). Consequently \(g=2+3t\), \(v_2(n)=g-2\). At **every** positive depth,
\[
             2a=g/3-v_2(z_i)\in 2/3+\mathbb Z .
\]
In particular the smallest possible positive depth is \(1/3\). Higher depths cannot reach the required depth. For a point already at depth \(1/3\), even multiplication strictly increases depth. Odd multiplication preserves both depth and doubled depth. By the duplication formula the doubled depth is \(4/3+v_2(B)\) when \(v_2(B)>0\), and at most \(4/3\) when \(v_2(B)=0\). Thus odd multiplication at depth \(1/3\) preserves the integrality predicate. A successful multiple of a nonintegral point is possible only from initial depth zero.

At depth zero, \(v_2(U)=v_2(z)-g/3\ge0\) forces \(U\) to reduce to zero, as \(g/3\notin\mathbb Z\). On the good curve \(V^2+V=U^3\) both finite points over \(U=0\) are flexes of exact order three. Hence precisely the multiples of three are formal. Applying the preceding positive-depth argument to \([3]P\) proves that it must be integral, and exactly its odd multiples work. Also \(v_2(B(P))=0\) gives \(e=1+\theta\), so \(j=g+2e-2=v_2(n)+2e\). The initial \(z\) is integral.

## Global deduction and sharpness

The asserted valuation bounds at the initial denominator primes give the divisibility of \(s\) and integrality of \(z\). At every other prime the minimum law of PairSum applied to \(\lambda\mid k\) gives \(v_p(D_\lambda)\le v_p(D_k)\). At the initial primes this is immediate from \(h_p\mid\lambda\mid k\) and oddness of \(k/h_p\). Bounding the LCM by the product gives the stated size. The Lean hypotheses `Old` and `Stable` encode the initial-prime alternative and the other-prime monotonicity respectively. The proofs `half_order`, `size`, `divides`, `single_test` and `two_witnesses` check the numerical Hasse implication, size and global selection. The deterministic finite search `selected` takes only the function \(i\mapsto D_i\) as input. The theorems `recover`, `selected_iff`, `obstruction` and `pair_sum_bound` prove that this search suffices, establish the common-prime obstruction and turn the supplied valuation inequalities into the bound in terms of \(|s|\). These results leave construction of the local models to the written proof.

Both constants are attained on varying levels. For any odd \(d\) we can realize \(D=d,\lambda=d\), and for \((d,6)=1\) we can realize \(D=2d,\lambda=3d\). The level may be taken \(3\bmod9\) whenever \(3\nmid D\). To see this, freely approximate in the rational parameters \(s,w,z\), taking \(x=(s+w)/2,\ y=(s-w)/2,\ n=(s^3+3sw^2+4z^3)/4\) initially rational. At each odd \(p^e\Vert d\) use
\[
 (s,w,z)=(p^{2e+1},p^{-e},1)\quad(p\ge5),\qquad
 (s,w,z)=(3^{2e+3},3^{-e},1)\quad(p=3).
\]
These give \(n\) a unit, \(g=0\), and initial doubled depths \(1/2,5/4\) respectively. The formal logarithm is isometric at these depths and at all deeper depths, giving \(h_p=p^e\) exactly. When \(3\mid d\) one gets \(n\equiv1\bmod9\). If \(3\nmid d\), use \((2,0,1)\) at three, giving level three and a point of order two, fixed by the desired odd multiplier. At two for odd \(D\) use this same order-two point. For \(D=2d\) use \((4,1,2)\) at two. Its level is 27, its input is \((5/2,3/2,2)\), and direct addition on \(X=-12s z,\ Y=36s^2w\) gives
\[
                [3]P=(716/243,\ 256/243,\ 17/27).
\]
This has integral dyadic coordinates, and the pole of the input is simple. All these local conditions persist in small neighborhoods. For nontorsion even when \(d=1\), impose the same odd-prime condition with \(e=1\) at an auxiliary prime outside \(6D\). Its double has positive depth in the logarithm range. Choose also positive level over the reals.

After simultaneous rational approximation, scale all coordinates by a positive integer \(L\equiv1\bmod 9\) prime to \(2D\), clearing the denominators of the initial point, the selected multiple and the level at all remaining places. This is possible by CRT. Scaling is a pointed isomorphism between the old and rescaled curves, preserving each specified local test. The new level is the integer \(L^3 n\), the initial denominator is precisely \(D\), and the first integral index is the asserted \(\lambda\). Extra such scalings give unbounded levels. This construction varies the target and permits cube factors.

## Independent review of the seven papers

Locations refer to the source lines of the copies reviewed. I found two scope clarifications and one useful elementary qualification. They leave the main estimates and constructions intact.

* [LocalCube, lines 5–10](Dec26Endpoint63LocalCube.md). The extra demand \(q\equiv2\bmod3\) applies when compatible with the fixed progression. For \(M_0=3,\ r=1\), the stated progression permits no such prime. One may impose the extra demand when \(3\nmid M_0\) by CRT, or when \(3\mid M_0,\ r\equiv2\bmod3\). The same caveat applies to [AllDepths, line 3](Dec26Endpoint63AllDepths.md). In the compatible case discarding the finite primes of \(n\) is sufficient by Hensel.
* [Cofactors, lines 3, 14–16 and 68–85](Dec26Endpoint63Cofactors.md). Keep \(M>0\) in “arbitrary modulus” and \(r_3\) a unit **lift** compatible with the full 3-part of \(M\). At negative \(n\) all three signs reverse. The flexible real locations refer to neighborhoods of **positive** points sharing a third coordinate. The choice of \(h\) approximates an arbitrary ratio with \(0<z_0<1\) because its CRT modulus is independent of \(L\). Exact equality to prescribed real positions would be false for irrational ratios. The proof at lines 72–85 already has the right interpretation. Normalization is by \((Np)^{1/3}\). The arithmetic transfer in [Cofactors.lean, lines 70–97](Dec26Endpoint63Cofactors.lean) needs the paper's \(d>0,N>0,h>0,t>0\) to read it as a statement about positive triples of denominator \(d\).
* [PairSum, lines 3, 16 and 95–101](Dec26Endpoint63PairSum.md). Interpret the strict deletion step with \(\ell>1\), in particular a generator prime, and take the automorphism with \(\zeta_3\) over \(\mathbb F_p\) when \(p\equiv1\bmod3\). It is defined over \(\mathbb Q(\zeta_3)\) in characteristic zero. The all-indices Lean predicates in [PairSum.lean, lines 29–67](Dec26Endpoint63PairSum.lean) apply directly to nontorsion orbits. For torsion the written proof with affine indices is valid. One can cap formal depth, including the infinite depth of the origin, above all finitely many affine depths before using the subgroup argument.

### Algebra, local tests and analytic scope

| Paper and location | Independent check and corresponding Lean coverage |
|---|---|
| [Chains, 19–62, 66–78](Dec26Endpoint63Chains.md) | Substitution gives \((-x^3)(-x^3+c)=(-xy)^3\). At each boundary point the image has pole orders two and three and extends to the origin. For \(a_1=0\), \([2]T=2T+O(T^3)\) gives a strict one-step gain even at depth one over \(\mathbb Q_2\). At three the order-two coset lies outside the formal subgroup even for this nonminimal equation. An even index \(k\) therefore has raw depth \(1+v_3(k)\). The nested indices give the required exponents, including \(j=0\Rightarrow i=0\). The residual at a hard integral level is \(\pm2\bmod9\), so a 3-integral half has equal nonzero cube residues and the doubled numerators each have valuation one. [Indices.lean, 14–100](Dec26Endpoint63Indices.lean) proves the divisibility, assembly and residue test. [Local.lean, 15–99](Dec26Endpoint63Local.lean) proves the subgroup and polynomial identities. |
| [Progressions, 25–80, 84–96](Dec26Endpoint63Progressions.md) | The inverse chart test point gives \(r=0,s=1,B_0=-3\). The smooth local locus can be perturbed into that chart in characteristic zero. The parity choices at two, three and seven are compatible with the exact odd-prime orders of \(b\). At seven the six sums \(\{0,\pm1\}+\{\pm2\}\) are exactly the six units. For \(q\ge13\), \(q+1-2\sqrt q>6\) leaves a solution with \(sw\ne0\). A zero of \(x^6+x^3y^3+y^6\) with \(y\ne0\) forces \(x^3+y^3=(-x^2/y)^3\). [Affine.lean, 16–130](Dec26Endpoint63Affine.lean) checks the chart and iteration identities. The identification with multiplication is external. [Six.lean, 27–60](Dec26Endpoint63Six.lean) checks the four numerators and exact denominators. No implication of a cyclic division between those four witnesses is justified or needed. |
| [Cofactors, 22–68](Dec26Endpoint63Cofactors.md) | If \(q\mid(N,R)\), the two choices of \(w_q\) give distinct cubes modulo \(q\) and \(q^3\mid N\) permits the indicated unit. The auxiliary valuation is \(1+3v_\ell(L)\), so \(A\) remains a noncube. The first and last coefficients of \(F\) are coprime by the congruence at every \(q\mid N\). The invertible rational linear substitution for \(z\) preserves irreducibility, since \(-A\) is a noncube. At \(q\mid R\) the cleared numerators are units, including if \(q\nmid d\). At \(q\mid N,\ q\nmid R\), \(dz\) is a unit. At other primes a common factor would force its square to divide a prime. [Cofactors.lean, 13–97](Dec26Endpoint63Cofactors.lean) proves this transfer from its explicit hypotheses. |
| [PairSum, 22–85 and 89–109](Dec26Endpoint63PairSum.md) | At three \(v_3(A)=v_3(z)-g/3\). The unit shift in \(A=\pi^2U-1\) cannot affect a pole of \(z\). At two the exceptional depth \(1/3\) is essential for the possible cancellation in \(1+2V\). The finite initial set for the infinite chains can include all scaling primes of the integral model. Off that set the first appearance at index \(r\) is equivalent to reduction order \(r\). For split \(p\), dependence of the two order-\(\ell\) points would give a root of \(t^2+t+1\bmod\ell\), impossible for the inert generator. Independence lifts to \(\ell^e\) by successive multiplication by \(\ell\). The reciprocal bound follows by taking the first \(O(r^2)\) positive integers in the two residue classes. [Models.lean, 13–97](Dec26Endpoint63Models.lean) verifies changes of variables, residue inequalities, doubling and monotonicity. [PairSum.lean, 13–85](Dec26Endpoint63PairSum.lean) uses abstract filtered groups. |
| [LocalCube, 14–108](Dec26Endpoint63LocalCube.md) | In the normalization at three, \(1+u+u^2=3\bmod9\) for \(u\equiv1\bmod3\). The two depth offsets are \(2,7/4\). The raw chord is defined at the selected distinct flex inputs of the [prior path](prime_progressions_uniform.md#geometric-avoidance-by-finite-certificates). A graph of reflection has codimension at least two after the product pullback, by bounding one general fiber or both exceptional inverse images. Tangent isotropy uses exactly \(-nxyz=\alpha^4x^2(-y/x)(z/\alpha)\). At a nonflex pole the polar reduces to \(-abc^3\ne0\). The tangent denominator has no rational root since any rational boundary point is a coordinate flex and the center has distinct squared coordinates. At a geometric root, simultaneous vanishing of the polar would put a line through the center. The resulting nonzero resultants control the new prime in each numerator and pair sum. [Models.lean, 55–68, 94–97](Dec26Endpoint63Models.lean) checks the determinant, polar, square identity and final subtraction. |
| [AllDepths, 10–40](Dec26Endpoint63AllDepths.md) | Dividing by \(u v(1-v)\) gives limiting slope \(3(b-a)^2(1-k)\ne0\). The limit of the root is distinct from both endpoints, so small nonzero parameters give proper secants. The open condition \(v_p(z/\alpha-1)\ge4\) may first include equality \(z=\alpha\), which the dominant map can avoid. The marked outputs are affine, allowing avoidance at all parameters. [AllDepths.lean, 9–26](Dec26Endpoint63AllDepths.lean) computes the derivative, coefficient and slope with the factor 3 omitted from the nonvanishing test, valid here in characteristic zero. |
| [Growth, 32–154](Dec26Endpoint63Growth.md) | The primitive form bounds use \(\sigma\mid3SW^2\) and \((S,\sigma)\mid \lvert n\rvertg^3\). For odd \(m\) the exponents after Roth are \(t-6-\epsilon\), and for even \(m\ge4\) they are \(m^2-13-\epsilon\) for \(D_m^2\). At \(m=3\), \(U\) is proportional to \(A(B-A)^3\), forcing \(B-A\) bounded under bounded ratio. The discriminant is \(-108\delta^6(4u^2+1)\), also nonzero at \(u=\pm1\) when the affine degree drops. For \(m=2\) the large output term has size at least a constant times \(D/\lvert S\rvert\) in the small-\(\lvert S\rvert\) range. The tangent images have degree \(3(1+3t)\) including \(m=1\). The exclusion of \(c=W=0\) precludes a base point when \(J=0\). [Growth.lean, 13–93](Dec26Endpoint63Growth.lean) checks the clearing lemmas and the exceptional cubic algebra. |

The seven papers separate their general mathematical proofs from their Lean certificates. I compared the nine sources to the corresponding claims. None of these nine files proves the analytic prime estimate or constructs the good-reduction filtration in Lean.

### External inputs

I checked [Heath-Brown and Moroz, Theorem 2, p. 2](https://ora.ox.ac.uk/objects/uuid%3Af9bbed32-c170-427e-b683-8fd72a426827/files/m98f5c889f0f41496bdbd5f3cfca2b711#page=2). Its counting function counts **distinct positive primes**, with a fixed translated scalar lattice after primitive normalization, fixed divisor one and positive leading value on the diagonal. The remark following (1.2) explains the passage from a primitive translated binary cubic to the ideal normalization. The variables in the square are the free variables after translation. The stated estimate with square scale a sufficiently small fixed multiple of \(X^{1/3}\) gives \(\gg X^{2/3}/(\log X)^{1+2c}\), with constants for the fixed data. It supplies no uniformity for a varying form or modulus. In Chains and Progressions the translated form has a local unit witness at every lattice prime, and \(G(1,0)=9\) works elsewhere. In Cofactors the corresponding value is \(N^2\). In LocalCube dividing by \(B_0\) produces a unit first coefficient at every selected prime. At other primes the change is invertible, so the primitive nonzero cubic cannot vanish on the whole field of size at least five. Reversing its sign is allowed before solving for the unit \(u\). In particular no extra irreducibility or prime-tuple hypothesis is being silently used.

For the primitive-divisor step, [Nowroozi and Siksek, Theorem 1 and the valuation formula](https://doi.org/10.1112/blms.13135) and [Verzobio, p. 1](https://msp.org/pjm/2023/325-2/pjm-v325-n2-p07-s.pdf#page=1) cover nontorsion points and denominators of the Weierstrass abscissa. Replacing a model changes only finitely many primes, which cannot supply infinitely many first appearances. The [supply of positive points](positive_prime_denominator_near_axis.md) and [the torsion test](Dec26ThuePointwiseHalving.md#the-group-and-the-denominator) use the positive prime-denominator case. No assertion about ranks of the other planes is needed. For growth, [Debry, §1](https://www.numdam.org/item/JTNB_2014__26_3_595_0.pdf#page=4) and [Sutherland, Lecture 5](https://ocw.mit.edu/courses/18-783-elliptic-curves-fall-2025/mit18_783_f25_lec05.pdf#page=10) give the division polynomial identities. Separability in characteristic zero gives simple torsion poles before taking powers. The [Roth and Siegel statements](https://www.math.brown.edu/dabramov/MA/s1516/254/MA254.pdf#page=3) apply to the fixed algebraic roots and finitely many smooth positive-genus curves respectively. The canonical-height comparison is on the fixed elliptic curve over \(\overline{\mathbb Q}\), as in [Silverman, Chapter VIII](https://www.math.brown.edu/johsilve/AECHome.html). These are checks of theorem statements and applicability, without rederiving the published proofs.
