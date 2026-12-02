# Primitive tangent cancellations in all ordinary residues and target progressions

Fix a prime \(p>3\), an ordinary point \(T\) of the Fermat boundary \(x^3+y^3+z^3=0\) over \(\mathbf F_p\) (all coordinates nonzero), a positive modulus \(M\), and an integer \(a\). There exist globally primitive integer vectors \(P\) and integer vectors \(Q\) such that
\[
F(P)=27p^3m,\qquad F(Q)=27m,\qquad [P\bmod p]=T,\qquad m\equiv a\pmod M,
\]
where \(F(x,y,z)=x^3+y^3+z^3\). The line from \(P/p\) to \(Q\) is a tangent at \(P/p\). The possible \(m\) have infinitely many cube-free parts. The method fixes one primitive direction \(V\) and varies the source on the rational conic \(\sum V_iP_i^2=0\). In particular, all split primes and every ordinary source residue they admit are covered. The argument chooses both \(P\) and \(m\). Prescribing the entire value of \(m\), or starting from a previously given \(P\), is a stronger assertion.

## Choosing local sources and directions

Write \(t_0=27p^3a\), and control the primes dividing \(6pM\). At \(p\), choose \(P^*\in\mathbf Z_p^3\) reducing to the given nonzero vector representing \(T\), with \(F(P^*)=t_0\). Use Hensel's lemma at a unit coordinate. Solve
\[
\sum_i (P_i^*)^2K_i=-27ap^2
\]
with \(U=\sum_iP_i^* K_i^2\) a unit. To see the latter is possible, normalize the reduction of \(P^*\) to \((x,y,1)\). The direction \((-y^2/x^2,1,0)\) satisfies the linear tangent condition there and its quadratic value equals \(-y/x^3\ne0\). Multiplying the source by a unit only scales its quadratic value. Lift this direction in the exact linear equation by solving in a unit coefficient. The vector \(V^*=P^*+pK\) is tangent to \(P^*\). For \(H(P,V)=\sum P_iV_i^2\), the identities in [PrimeTangentCancellation.lean](PrimeTangentCancellation.lean) give
\[
v_p(F(V^*))=2,\qquad v_p(H(P^*,V^*))=2,\qquad 3H(P^*,V^*)/F(V^*)\equiv1\pmod p .
\]

At every other controlled prime \(q\) choose a primitive local source with \(F(P^*)=t_0\), and choose an exact tangent direction with \(F(V^*)\) a unit. For \(q\ge5\), the cubes including zero have at least \((q+2)/3\) elements in \(\mathbf F_q\); their threefold sum is the entire field by Cauchy–Davenport. For the zero residue one can start with \((1,-1,0)\), and otherwise some coordinate in any representation is a unit. Lift there by Hensel. The projective tangent-direction line has \(q+1>3\) points; it is not a component of the smooth Fermat boundary, so choose a direction on it outside that boundary, then lift in the linear tangent equation. At \(q=3\) take \(P^*=(1,u,0)\) where \(u^3=t_0-1\equiv-1\pmod{27}\), and \(V^*=(0,0,1)\). The cubes of 3-adic units contain every unit congruent to \(1\) or \(-1\) modulo 9. At 2 take \((\sqrt[3]{t_0},0,0)\) for odd \(t_0\), or \((1,\sqrt[3]{t_0-1},0)\) for even \(t_0\); again \(V^*=(0,0,1)\).

Select a primitive integral \(R\) as close as needed to every specified \(P^*\), with nonzero coordinates of distinct absolute values. The elementary primitive approximation used here and below is as follows. Prescribe primitive residues at finitely many prime powers. Choose a nonzero first coordinate in its prescribed classes; at its prime divisors outside the original list choose the second coordinate to be 1. At a prescribed prime dividing the first coordinate, at least one remaining coordinate is already a unit. The Chinese remainder theorem then permits infinitely many choices, including avoidance of finitely many proper linear conditions.

The lattice of \(V\) perpendicular to \((R_1^2,R_2^2,R_3^2)\) is saturated, since \(R\) is primitive. It has rank two and its reduction is the entire local solution plane. Approximate the paired local directions to the required precision. Indeed \(R\) is close to \(P^*\), and correcting one component in a unit coefficient puts \(V^*\) exactly on the plane for \(R\) while preserving the required residue.

Add every prime dividing the nonzero integer
\[
R_1R_2R_3\prod_{i<j}(R_i^6-R_j^6)
\]
to the conditions on this lattice. At the newly added primes choose \(F(V)\ne0\) mod \(q\), by the same projective line count. Use primitive approximation on a basis of the rank-two lattice, producing a primitive integral direction \(V\). Primitivity in this saturated lattice is also primitivity in \(\mathbf Z^3\). In particular \(F(V)=p^2L\), with \(L\) coprime to \(6pM\).

Every prime \(q\mid L\) is a good prime of the diagonal conic \(C_V:\sum_iV_iP_i^2=0\). For if \(q\mid V_i\), the other two coordinates of \(V\) are units modulo \(q\), since \(q\mid F(V)\) and \(V\) is primitive. Then \(V_j^3=-V_k^3\), while the tangent relation gives \(R_j^2V_j=-R_k^2V_k\). Cubing shows \(R_j^6=R_k^6\) modulo \(q\), contrary to the additional congruences. No coordinate of \(V\) is zero over the integers because all three residues at \(p\) are units.

## Keeping the global numerator primitive

The conic \(C_V\) has the primitive integral point \(R\). Complete \(R\) to a unimodular basis of \(\mathbf Z^3\). A further unimodular change of the last two coordinates brings its equation to
\[
\gamma st + A t^2+Btu+C u^2=0.
\]
Here \(\gamma C\ne0\), and the determinant of the symmetric matrix is \(-\gamma^2 C/4\); all prime divisors of \(\gamma C\) divide \(2V_1V_2V_3\). Primitive binary parameters \((d,e)\) give the coordinates
\[
(-Ad^2-Bde-Ce^2,\;\gamma d^2,\;\gamma de).
\]
The base parameter \((0,1)\) gives \(-CR\) in the original basis. At every prime outside \(2V_1V_2V_3\) a primitive parameter gives a primitive triple, by inspecting its first two coordinates. At the finitely many remaining primes, taking the parameters sufficiently close to \((0,1)\) gives content of exactly the same valuation as at the base point. Thus division of the raw triple by \(-C\) produces a *globally primitive* numerator \(P\). At the primes dividing \(6pM\) prescribe the parameters sufficiently close to the same base point that the resulting integral vector \(P\) approximates \(R\) coordinatewise, with no unspecified unit factor.

For \(q^b\Vert L\), prescribe \(P\) instead to be proportional to \(V\) by a unit modulo \(q^b\). The vector \(V\) is a smooth point of \(C_V\) modulo that prime power since \(q\nmid2 V_1V_2V_3\) and \(q^b\mid F(V)\). Hensel lifts it to \(C_V(\mathbf Q_q)\), where the displayed rational parametrization is an isomorphism from the projective line. Choose a primitive local parameter for that lift. The raw vector is primitive at this good prime, so projective approximation does give proportionality by a unit. These congruences are disjoint from the base-point constraints. Primitive approximation in two variables gives infinitely many distinct rational parameters meeting all of them.

## Cancellation and the target cores

For each resulting \(P\), the scalar \(j=3H(P,V)/F(V)\) is an integer. At \(p\), the prepared local data give integrality and \(j\equiv1\pmod p\). At \(q^b\Vert L\), proportionality gives \(H(P,V)\equiv 0\pmod{q^b}\). Therefore \(Q=(P-jV)/p\) is integral, and \(F(Q)=F(P)/p^3\) by the tangent identity. Approximation at \(3pM\) yields \(F(P)/(27p^3)\equiv a\pmod M\). All congruences arise from open finite-precision conditions: at \(p\) it suffices to preserve \(P,V\) modulo \(p^{\max(4,3+v_p(M))}\), and at other primes preserve \(P\) modulo \(q^{v_q(27M)}\) at least.

The divisor of \(F\) on \(C_V\) has six simple zeros over the algebraic closure. At a nonsimple zero, proportional gradients would give \(P_i=\lambda V_i\) for each nonzero \(P_i\), forcing a nonempty subset of the \(V_i^3\) to sum to zero. No coordinate is zero, no two cubes sum to zero (their reductions at \(p\) would force the third to vanish), and \(F(V)\ne0\). For any fixed nonzero rational cube class \(c\), the cyclic cubic cover of the conic defined by \(w^3=F(P)/(c\ell(P)^3)\), with an arbitrary rational linear form \(\ell\) not identically zero on the conic, is geometrically connected. Its smooth projective model has genus four by Riemann–Hurwitz. Faltings's theorem gives finitely many rational points in each such class, so the infinitely many conic parameters yield infinitely many cube-free parts. For the weaker conclusion of infinitely many distinct \(m\), the binary sextic Thue theorem suffices once the primitive content is fixed.

The global existence proof uses rational approximation on a parametrized conic and, in its last assertion, Faltings's theorem. Its integral endpoint identity and local scalar transfer have been separately kernel-checked in Lean.

## Arbitrary admissible target progressions and all boundary residues at good primes

More generally fix an admissible integer \(n_0\), any \(M\ge1\), and \(p>3\). Require \(F(P)=p^3 n\), \(F(Q)=n\), \(n\equiv n_0\pmod M\). The same conclusion, including infinitely many cube-free parts, holds for every ordinary boundary point. Here the prescribed local source level is \(t_0=p^3n_0\). At 3 choose a primitive local source with a zero coordinate when \(t_0\equiv0,\pm1,\pm2\pmod9\): use one or two unit cubes and the surjectivity of cubing onto units congruent to \(\pm1\) modulo 9. The tangent direction with its single unit in the zero-coordinate position gives a unit value of \(F(V)\). For \(t_0\equiv3\varepsilon\pmod9\), \(\varepsilon=\pm1\), take \(P^*=(\varepsilon,\varepsilon,u)\) with \(u^3=t_0-2\varepsilon^3\), and \(V^*=(1,1,-2/u^2)\). All three coordinates of this direction are 1 modulo 3, so \(F(V^*)\equiv3\pmod9\). Its single factor of 3 is absorbed by the factor 3 in \(j=3H/F\). In the conic construction retain the base-point constraint at 3, and impose the proportionality constraints at the primes of \(F(V)\) outside \(3p\).

For a flex boundary residue at \(p\), the sharp local condition for the prescribed level \(n_0\) is
\[
(n_0\text{ is a unit cube modulo }p)\quad\text{or}\quad p^3\mid n_0.
\]
When this holds the same global progressions result applies to that flex. Sharpness refers to a fixed local target \(n_0\); a coarser congruence class can also contain levels with different valuations. A flex can be ordered represented by \((0,\bar\beta,1)\) where \(\bar\beta^3=-1\). Let \(\beta\) be its unique Hensel lift with \(\beta^3=-1\).

**Necessity.** Write a local source as \((p a,B,C)\) with \(C\) a unit. Then \(B\equiv\beta C\pmod{p^3}\) by factoring \(B^3+C^3\). For a local integral tangent endpoint \((x,y,z)\), tangency gives
\[
C^2(z+\beta^2y)\equiv p^2(n_0-a^2x)\pmod{p^3}.
\]
Consequently \(n_0\equiv x^3\pmod p\). If \(p\mid n_0\) we obtain \(p\mid x\) and \(z\equiv-\beta^2y\pmod{p^3}\), which forces \(p^3\mid n_0\).

**Sufficiency for a unit cube.** Choose a local source \(P^*\equiv(0,\bar\beta,1)\pmod p\) of level \(p^3n_0\), off the 27 lines of the smooth cubic surface. Hensel grants the source, and the smooth local open set cannot be contained in those lines. At \(Q=(\sqrt[3]{n_0},0,0)\bmod p\), the equations \(F(Q)=n_0\) and \(\sum (P_i^*)^2Q_i=n_0p^2\) have independent gradients. Hensel lifts their common solution to the tangent plane section.

**Sufficiency for a multiple of \(p^3\).** For nonzero \(n_0\) take \(P^*=(p,B,1)\), with \(B^3=-1+p^3(n_0-1)\) and \(B\equiv\bar\beta\). No input pair has vanishing sum of cubes, so this source is off the 27 lines. Set
\[
x=pX,\qquad z=-B^2y+p^3(n_0/p-X).
\]
The tangent equation holds identically. With \(k=n_0/p-X\), the remaining polynomial equation is
\[
X^3+(2(n_0-1)-p^3(n_0-1)^2)y^3+3B^4y^2k-3p^3B^2yk^2+p^6k^3=n_0/p^3.
\]
Its reduction modulo \(p\) is \((X+\bar\beta^2y)^2(X-2\bar\beta^2y)=n_0/p^3\). Give the first linear form the value 1 and the second the value \(n_0/p^3\). The linear change has invertible determinant \(-3\bar\beta^2\); the derivative with respect to the second form is 1. Hensel gives the integral endpoint. For the *congruence progression* containing \(n_0=0\), use a nonzero admissible multiple of \(9p^3M\) as the initial level.

In both cases, take a generic endpoint among the open set of lifts and set \(V^*=P^*-pQ\). The source is on no line, so the tangent plane cubic is geometrically irreducible and the connecting line is not contained in the surface. Hence \(F(V^*)\ne0\) and \(3H(P^*,V^*)/F(V^*)=1\). Choose the endpoint outside the finitely many lines giving a zero coordinate or opposite pair in \(V^*\). The needed \(p\)-integrality and congruence persist when approximating \(V^*,P^*\) sufficiently closely, for example to precision exceeding \(v_p(F(V^*))+1\) as well as the desired target precision. In selecting the global \(V\), also avoid the finitely many equations giving a zero coordinate or opposite pair; if necessary impose these at the archimedean place, or use the fact that a fixed nonzero binary polynomial has finitely many projective roots. At the bad primes of the conic, retain the primitive base numerator exactly as in the proof above.

## Why the prescribed-target condition is stronger

Let \(q\nmid 6pV_1V_2V_3\) and \(q^b\mid F(V)\). For an actual integral tangent endpoint at this *fixed source*, one must have \(q^b\mid n\). Indeed the endpoint and primitivity of \(V\) force \(q^b\mid 3H(P,V)\). Work in \(\mathbf Z/q^b\) with the unit vector \((a,b',c)=V\) and \((x,y,z)=P\). Then \(F(V)=\sum V_i^2P_i=\sum V_iP_i^2=0\). The exact identity
\[
b'c(cy-b'z)^2=(b'y^2+cz^2)F(V)
 +(a^2x-b'^2y-c^2z)\sum V_i^2P_i-a^3\sum V_iP_i^2
\]
and its permutations show that the squares of all projective minors vanish. Expanding \(a^3F(P)\) about \(xV\) then gives zero. Since \(a,p\) are units this gives \(q^b\mid n\). This works over prime powers without reducing the argument to a statement over fields. The construction can force the selected targets to absorb these extra primes while retaining the requested progression. For a specified integer \(n\), these prime powers must already divide it. [Kernel-checked ring identities](OrdinaryTangentConic.lean)

## Squarefree H1 cores in every compatible progression

For the H1 specialization \(F(P)=27p^3m\), \(F(Q)=27m\), the ordinary-residue construction can require \(m\) itself to be squarefree whenever no prime square divides both \(a\) and \(M\). The external input is the unconditional squarefree sieve for binary forms with distinct factors of degree at most six, with arbitrary fixed residue conditions and prescribed valuations at finitely many primes. Apply it twice. [Várilly-Alvarado, Theorem 5.3 and Corollary 5.8, using Greaves's large-prime bound](https://msp.org/ant/2011/5-5/ant-v5-n5-p04-p.pdf#page=19)

Add 5 to the controlled primes. Choose local core levels in the desired progression with valuation zero or one at every controlled prime; this is possible exactly under the stated squarefree compatibility. It suffices to use a single integer initial core realizing these finite local conditions by CRT; it need not itself be squarefree. Choose \(R\) as above, with enough precision to fix those valuations after division by \(27p^3\). Include in the direction conditions all the primes dividing \(F(R)\). At newly included \(q\ge7\), avoid both the three coordinate zeros and the cubic boundary. These forbid at most six of the \(q+1\) directions. If the prime is already controlled by the original target data, keep those data; if it was previously included only by the sixth-power difference condition, use the stronger avoidance.

In the rank-two direction lattice the binary cubic \(F(V)\) is squarefree as a polynomial over \(\mathbf Q\). In fact its discriminant is nonzero by the factored formula in [CubicTangentDivisor.lean](CubicTangentDivisor.lean) and Fermat's theorem for exponent 3. At every uncontrolled prime the projective line count gives a direction with unit cubic value. Divide the binary form by its integer content and apply the sieve in the prescribed congruence classes. The removed content is supported on controlled primes, where its full valuation is already fixed by the classes. This gives \(F(V)=p^2L\) with \(L\) squarefree away from the controlled primes; there it is already a unit. Parameters can be taken primitive: at frozen primes they are primitive by the classes, and a prime dividing both parameters elsewhere would make its cube divide the form. Thus the resulting \(V\) is primitive.

Every \(q\mid L\) is a good conic prime. For \(P=sV+qK\) with \(s\) a unit there, the conic equation yields the exact identity
\[
2F(P)+s^3F(V)=q^2\left(3s\sum_i V_iK_i^2+2qF(K)\right).
\]
Therefore \(v_q(F(P))=1\). Every other bad prime of the conic outside the controlled target primes is a unit in \(F(R)\), by the extra direction avoidance. Close approximation to \(R\) preserves that unit.

Finally apply the same sieve to the binary sextic given by the cube sum of the three raw conic parameter quadratics. Its six zeros are simple, as shown above. All prime factors of the constant removed in normalizing the coordinates and dividing by \(27p^3\) are already controlled. At other primes \(q\ge7\), the smooth rational conic has \(q+1>6\) points, and \(F\) cuts out at most six of them. There is no fixed prime square. The sieve therefore supplies infinitely many primitive parameters with squarefree \(m\); different parameters of bounded prescribed \(m\) have finite multiplicity by the sextic Thue argument. The [kernel-checked congruence identity](OrdinaryTangentConic.lean) handles the prime factors of \(L\). The two analytic sieve applications are outside Lean.
