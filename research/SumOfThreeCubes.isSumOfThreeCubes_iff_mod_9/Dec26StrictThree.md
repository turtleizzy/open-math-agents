# A test for simultaneous integrality at two and three

## The pointwise result

Let \(D>0\) be cubefree, \(D\equiv\pm2\bmod9\), \(D\ne2\), and put
\[
 E=E_D:\ x^3+y^3=D,\qquad
 \eta=\sqrt[3]{4D},\quad K=\mathbb Q(\eta).
\]
We use the ordinary class group and finite ray class groups, with no real places in the modulus. Write \(r\) for the 2-rank of the ordinary class group of \(K\), and \(j\) for the **number of distinct** prime divisors of \(D\) that are \(2\bmod3\), including two if applicable.

Here is a sufficient condition involving just one class group. Suppose \(j\) is even and the ray class group of \(K\) modulo the product of the two primes over three has odd order. Then

* \(E(\mathbb Q)\) is infinite cyclic and the nonzero class of its generator modulo doubles is nonzero at both two and three.
* If \(D\) is even, the denominator of a generator is prime to **six**. If \(D\) is odd it is prime to three and not divisible by four.
* The denominator of a generator divides that of every rational affine pair. These are conclusions on the same pair, including when a separate argument removes other primes.

In fact the first assertion can be strengthened at two to nonzero image in a specified quotient of order two, defined below. With this strengthening and one-dimensional 2-Selmer group, the ray class hypothesis is also necessary. The passage from Selmer to rational rank uses the [separate finiteness input](Dec26IntegerCoordinateBSD.md).

For a second criterion let \(D\) be odd or divisible by four. There is just one prime \(\mathfrak l\) over two. **The kernel of localization at three in \(\mathrm{Sel}_2(E)\) has dimension equal to the 2-rank of \(\mathrm{Cl}_{\mathfrak l^2}(K)\)**. Denote that dimension by \(s\).

* If \(s\not\equiv j\bmod2\), every rational pair has a factor of three in its denominator.
* If \(s=0\) and \(j\) is even, a generator is integral at three, using the finiteness input. Equivalently the test \(s=0\) asks for odd ordinary class number and a positive fundamental unit **not** congruent to one modulo \(\mathfrak l^2\).
* In particular a prime \(p\equiv7\bmod9\) passing this last unit and class-number test and having 2 a noncube admits a least pair integral at two and three. The result does not require a noncube condition on 3. The same least pair avoids every prime in the [cubic residue list](Dec26Image63Frequency.md), apart from the exclusions in that test.

The test at three extends to \(v_2(D)=1\) by replacing the ray group at two by two residue coordinates as described below. These are paper theorems. Four partial Lean certificates concern the [conic over the 3-adic field](Dec26StrictConic.lean), the [dyadic order](Dec26StrictDyadic.lean), the [exact test for a local double](Dec26StrictTangent.lean), and [its conjunction with the prime tests](Dec26StrictPrime.lean). They do not assume a solution of the three-cubes problem or formalize the descent, class field theory or rank inputs.

## Why these residuals matter

If \(n\equiv\pm3\bmod9\), every integral triple has all three cubes of the same nonzero residue mod nine. For **each** of the three integer coordinates \(z\), write \(n-z^3=\pm h^3 D\) with \(D>0\) cubefree and \(h>0\). Then \(D\equiv\pm2\bmod9\) and \(3\nmid h\). Hence, unless \(D=2\), the parity condition \(s\equiv j\bmod2\) is necessary at **each** coordinate. When \(n\equiv2\bmod4\) or \(4\bmod8\), precisely one coordinate is even, and taking it as \(z\) gives \(v_2(D)=1\) or \(2\), respectively, with \(h\) odd. Both integrality conditions below then apply. Conversely, at any integer target, given a coordinate with a passing sufficient test, the two rational companions produced can be multiplied by \(\pm h\) with the indicated common sign. The triple is integral if the remaining denominator divides \(h\). There is no assertion that a suitable \(z\) with this last property exists at every \(n\).

## Descent and the two local bits

Use \(O=[1:-1:0]\) as origin. The formulas
\[
 X=\frac{12D}{x+y},\qquad Y=\frac{36D(x-y)}{x+y},
 \qquad Y^2=X^3-432D^2
\]
give the Weierstrass model. Its 2-division cubic has root \(3\eta^2\) generating \(K\). The exclusion \(D=2\) ensures irreducibility. In 2-descent the classes belong to the kernel of the norm on squareclasses of \(K\). Locally the class of a point off the 2-torsion is \(X-3\eta^2\), with the usual derivative convention at a root, and the origin gives the trivial class. At odd good primes the local condition is the unramified subgroup. At \(p\ge5\) dividing \(D\) the cubic algebra is a totally ramified field and the norm kernel is zero, since both squareclass groups have order four and the norm splits by rational scalars. At the real place the kernel is zero as \(K\) has one real embedding. See [Barrera Salazar, Pacetti and Tornaría, §§2–3](https://arxiv.org/pdf/2001.02263) for the descent framework and [Stoll, §2](https://arxiv.org/pdf/math/0611694) for explicit descent. The two special places are computed here.

**At three.** Since \(4D\equiv\pm1\bmod9\), the cubic algebra is \(F\times F(\omega)\) with \(F=\mathbb Q_3\) and \(\omega^2+\omega+1=0\). Choose \(\eta\mapsto(c,c\omega)\). A norm-square class is determined by its second entry \(\beta\) since the first equals its norm modulo squares. The local quotient by doubles has order two. With \(r_0=3c^2\), the rational 2-torsion point gives \((3r_0^2,r_0(1-\omega^2))\), of odd valuation in both entries. Thus the local bit \(e_3\) is one precisely for ramification, and zero for a trivial local image. The only other unramified possibility in the ambient norm kernel is \((1,-1)\).

For an affine point the bit \(e_3\) is one exactly for integral coordinates. Indeed a pole has a half by the [local lifting argument](Dec26Image63Half.lean). For the converse, the first coordinate of the third tangent intersection at \((a,b)\) is
\[
                 a(a^3+2b^3)/(a^3-b^3).
\]
At a pole it has the same pole, since the two cubes have opposite leading terms. At an integral pair the cubes are equal and nonzero mod nine, so the numerator has valuation one and the denominator valuation at least two. A zero denominator gives the origin and there is no other rational point at infinity over \(F\). Negation swaps the coordinates. The [Lean equivalence](Dec26StrictTangent.lean) works for residue 7, and changing signs gives residue 2.

**At two, totally ramified case.** Suppose \(v_2(D)=0,2\). The local field is \(L=\mathbb Q_2(w)\) for \(w^3=2\), since cubing is bijective on odd units. Every norm-square class has even valuation. On its unit representatives let \(A\) be the coefficient of \(w\) modulo \(w^2\), a homomorphism to \(\mathbb F_2\) well defined on squareclasses. The ambient norm kernel has dimension two, by the usual local squareclass dimensions \(5,3\) and the splitting by rational scalars. The element \((1+w)/3\) has square norm and \(A=1\). The Kummer image has dimension one by the local index formula for doubling and absence of rational local 2-torsion. We show it equals \(\ker A\).

At an integral pair the valuation of \(S=x+y\) is \(v_2(D)\), since \(x^2-xy+y^2\) is a unit. At a pole of depth \(k\) it is \(v_2(D)+2k\). If \(D\) is odd and the pair integral, divide \(X-3\eta^2\) by \(\eta^2\), giving \(3(\eta/S-1)\equiv1\bmod w^2\). Otherwise \(v_2(X)=2-2k\), with \(k=0\) allowed for \(4\mid D\). After dividing by \(2^{2-2k}\), the rational term is odd and the other term has \(w\)-valuation at least two. This proves the assertion. Define \(e_2\) to be the bit of the Kummer image, zero for its trivial class.

For \(4\mid D\) every pole gives \(e_2=0\), since \(v_w(3\eta^2/X)\ge8\) and \(1-3\eta^2/X\) is a square. The remaining rational factor has square norm and thus is itself a square. Every integral pair instead gives \(e_2=1\). For instance use
\[
         X_0=X/4,\quad Y_0=Y/8,\quad
         Y_0^2=X_0^3-27(D/2)^2.
\]
Every point reduces smoothly, to infinity at a pole and to the unique point with \(X_0=1\) for an integral pair. These form a group of order two and doubling has zero image there. For \(D\) odd the same square argument gives \(e_2=0\) at depth \(k\ge2\). For clarity, then \(v_w(3\eta^2/X)=6k-2\). At \(k=1\) this argument does not apply.

**At two, partially split case.** Suppose \(D=2u\) with \(u\) odd. Work on the model with \(X_0,Y_0\) above. The root in \(\mathbb Q_2\) is \(R=3\sqrt[3]{u}^{\,2}\equiv3\bmod4\). Take the other root to be \(R\omega\) in the unramified quadratic field \(L=\mathbb Q_2(\omega)\). A norm-square class is again specified by the second component. For a unit class \(\beta\) in \(L\), multiply by a cube root of unity so it has residue one, and write
\[
                \beta\equiv1+2c(\beta)\pmod4,\qquad c(\beta)\in\mathbb F_4 .
\]
This gives a homomorphism on unit squareclasses. The normalization changes the representative by a square, and a square with residue one is one mod four. The kernel consists of the two unramified characters. Indeed the polynomial for \((1+\sqrt{1+4t})/2\) reduces to \(T^2+T+\bar t\), and \(c\) maps onto all four digits from the eight unit classes.

The Kummer subgroup has order four. Its second components are **all** unit classes with \(c\in\{0,\omega^2\}\). The point \((R,0)\) gives \(R(1-\omega)\) with digit \(\omega^2\), by multiplying by \(\omega\). The point \(X_0=1/4\) exists since \(1-64\cdot27u^2\) is a 2-adic square. Its component is represented by \(1-4R\omega\), the nontrivial unramified class since \(\omega\) has absolute trace one in \(\mathbb F_4\). These two classes generate the stated subgroup.

Use \(A\) for the digit projected to \(\mathbb F_4/\{0,\omega^2\}\simeq\mathbb F_2\) and \(e_2\) on the Kummer subgroup for the bit that is one at digit \(\omega^2\). Once again \(e_2=1\) is equivalent to integrality. A pole gives \(v_2(X_0)=-2k\) with \(k\ge1\) and \(2^{2k}X_0\equiv1\bmod4\) by the Weierstrass equation. Thus the digit is zero. An integral pair gives \(X_0\) odd and multiplying \(X_0-R\omega\) by \(\omega\) yields \(R+(X_0+R)\omega\), with constant coefficient three modulo four, hence nonzero digit. The same conclusion follows from the order-two reduction group.

For both dyadic types \(A\) is defined on unit classes in the norm kernel, its kernel is the local Kummer condition, and **within** that condition \(e_2=0\) means the associated quadratic character of the cubic algebra is unramified. In the totally ramified case there is no nontrivial unramified class in the norm kernel. The base unramified character remains unramified and nontrivial on the cubic extension, and its norm is nontrivial. In the split case the unramified second component gives an unramified first component by the norm, seen also from \(N(1-4R\omega)\equiv1\bmod4\).

## Virtual units and a reciprocity law

Let \(V\) consist of the squareclasses of positive elements of \(K\) with all valuations even. Each has square norm. There is the usual sequence
\[
     0\to \mathcal O_K^{\times,+}/\mathcal O_K^{\times 2}
        \to V\to\mathrm{Cl}(K)[2]\to0,\qquad
     (\alpha)=\mathfrak a^2\ \longmapsto\ [\mathfrak a].
\]
Positivity is imposed at the unique real place and either sign of a generator may be chosen before imposing it. Hence \(\dim V=r+1\). Besides \(A\), use the linear form \(B\) on \(V\) with value one if the character is nontrivial at the ramified prime above three. It is just the nonsquare residue test after stripping even powers of a uniformizer there. The split component at three is a local square by the norm condition.

**Claim.** The kernel of \(A\) on \(V\) lies in the kernel of \(B\). Consequently \(B=0\) or \(B=A\) on \(V\).

Indeed for \(\alpha\in V\) with \(A(\alpha)=0\) the Kummer condition holds everywhere away from three. Consider the ternary quadratic form
\[
              q_\alpha(u)=[\eta](\alpha u^2)
\]
using coefficients in the basis \(1,\eta,\eta^2\). Its polar form is nondegenerate because multiplication by a nonzero field element is bijective. It is isotropic wherever the Kummer condition holds. For an ordinary point use the representative \(X-3\eta^2\), and for the trivial class use 1. At a 2-torsion point with a simple rational root use \(X-3\eta^2\) with zero in that component, allowing the multiplying vector to have a zero there. All needed other components agree modulo squares by the derivative convention. The product formula for ternary quadratic forms (diagonalize and apply Hilbert reciprocity) gives isotropy at three as well.

But the nontrivial unramified possibility \((1,-1)\) would require
\[
       (t^2,-(u+v\omega)^2)=(a+b,a+b\omega^2)
\]
for a nonzero vector. It gives \(t^2+(u-2v)^2=3v^2\). By reduction modulo nine after normalizing a coordinate to one, there is no such vector over \(\mathbb Q_3\). This is the [formal conic calculation](Dec26StrictConic.lean). It proves the claim and gives
\[
      \mathrm{Sel}_2(E)_{e_3=0}=\ker(A:V\to\mathbb F_2),
            \qquad s=r+1-\dim A(V).
\]
For the reverse inclusion implicit here, local unramifiedness or triviality away from two and three, the dyadic unit calculation and triviality at three force even valuations everywhere, and the norm gives positivity.

In fact for every Selmer class \(P\) and every \(U\in V\) one has
\[
               A(U)e_2(P)=B(U)e_3(P)\quad\text{in }\mathbb F_2.       \tag{1}
\]
To prove it, pair the squareclasses of \(U,P\) by the quadratic Hilbert symbol over \(K\). Write the sign additively. Outside two and three both are unramified at the finite places and real-split at infinity. At three only the ramified quadratic factor can contribute, and its contribution is \(B(U)e_3(P)\), since a nonsquare unit pairs nontrivially precisely with odd valuation.

Here are details for the dyadic pairing. The product of the Hilbert pairings on the cubic algebra restricts nondegenerately to its norm kernel. In fact the rational diagonal is nondegenerate by odd degree, and its orthogonal complement is exactly that kernel by norm compatibility. The restricted pairing is alternating, since \((x,x)=(x,-1)\). In the totally ramified case it is a symplectic plane, so a generator of the Kummer line pairs nontrivially exactly with the other two nonzero classes. In the partially split case the unit classes in the norm kernel form a three-dimensional subspace of the four-dimensional symplectic space. The radical on this subspace is exactly the unramified line. It contains that line since an unramified class pairs trivially with every unit, and its dimension is at most one by nondegeneracy. On the quotient we have the same symplectic plane calculation. This proves (1) by Hilbert reciprocity.

In particular a single virtual unit with \(A=1,B=0\) forces every rational pair to have \(e_2=0\), independently of its rank. If \(D\) is even this means every denominator is even. One with \(B=1\) forces \(e_2=e_3\) for every pair. For comparison the [cubic character tests](Dec26Image63Frequency.md) work at two for odd residuals, where \(e_2\) alone need not decide integrality.

## Ray class groups, parity and realization

Write \(d=\dim\mathrm{Sel}_2(E)\). The kernel of both bits consists exactly of the ordinary everywhere-unramified, real-split quadratic characters, hence has dimension \(r\). In one direction this follows from the local descriptions. In the other direction the character has square norm and is unramified at two, so it passes \(A=0\), and the conic calculation supplies \(B=0\). This also proves that the one prime of ramification index two over three has square ideal class.

The root number is \((-1)^{j-1}\) by [Kezuka, Proposition 4.1](https://arxiv.org/pdf/2110.05521#page=13). The [2-parity theorem](https://arxiv.org/pdf/2210.10730#page=10) gives \(d\equiv j-1\bmod2\), since the rational 2-torsion is trivial. As the localization at three has dimension at most one,
\[
             d=s+\mathbf1_{s\equiv j\bmod2}.
\]
Consequently the image of the two bits is determined exactly. When \(s\equiv j\), it contains a class with **both** bits one if and only if \(A=B\) as linear forms on \(V\). Indeed if \(A\ne0\), then \(s=r\), and (1) determines the line of possible pairs of bits. If \(A=0\), then \(B=0,\ s=r+1,\ d=r+2\) and both bits together are surjective. If \(s\not\equiv j\), there is no class with \(e_3=1\). Assertions of existence in this paragraph concern Selmer classes. A nonzero localization can belong to a class that does not come from a rational point.

Let \(\mathfrak m\) be the product of the primes over three. The finite ray group modulo \(\mathfrak m\) has odd order exactly when \(r=0\) and the positive fundamental unit has \(B=1\). In the ray sequence the residue group is \(\{\pm1\}^2\), the unit \(-1\) gives the diagonal, and a positive unit has norm one, hence residue one in the split factor. Thus odd order implies \(A=B\ne0\), giving \(s=0\) and, for even \(j\), \(d=1\) with both images nonzero. Conversely if \(d=1\) with a class giving both bits one, then \(r=s=0\) and (1) gives \(A=B\ne0\), hence odd ray order. For odd \(D\), [Burungale–Skinner, Corollary A.2 and Remark A.5](https://arxiv.org/pdf/2210.10730#page=51) also apply since the reduction at two is good supersingular and localization at two is nontrivial. We use the external finiteness theorem for even \(D\), when reduction at two is bad.

If only \(d=1\) is known, finiteness of the 2-primary Tate–Shafarevich group and the Cassels–Tate pairing imply that the rational rank is one and the nonzero 2-Selmer class is represented by a generator. The finiteness statement used in this argument is [external to the project](Dec26IntegerCoordinateBSD.md). In both applications torsion is trivial. Indeed the 3-division polynomial of the short model with constant \(C=-432D^2\) is \(3X(X^3+4C)\). A rational 3-torsion point would require \(C\) a square or \(D^2\) a cube, both excluded. For a prime \(h\ge5\) reduce at a good prime \(p\equiv2\bmod3,\ p\equiv1\bmod h\), when the reduction has order \(p+1\) by bijectivity of cubing. This also explains the use of the word generator.

### A ray test specifically for the strict group at three

In the totally ramified dyadic case, quadratic characters of \(\mathrm{Cl}_{\mathfrak l^2}(K)\) correspond exactly to \(\ker A\) in \(V\). A member of this kernel gives a real-split extension unramified away from two. Write its unit representative locally as \(a+bw+cw^2\), where \(a,b,c\in\mathbb Z_2\) and \(2\mid b\). The norm \(a^3+2b^3+4c^3-6abc\) is a unit square, so \(a\equiv1\bmod4\). Hence
\[
              a+bw+cw^2\equiv(1+cw)^2\bmod w^4 .
\]
For this representative \(\alpha\), the element \((1+cw+\sqrt\alpha)/w^2\) has integral trace and norm, with discriminant \(w^2\alpha\). The discriminant of the extension therefore divides \(\mathfrak l^2\). The [dyadic Lean calculation](Dec26StrictDyadic.lean) checks the congruences and the order discriminant. By the [conductor–discriminant formula](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=174), this is the required conductor bound.

Conversely such a character gives a real-split quadratic extension unramified outside two with local discriminant exponent at most two. A nontrivial extension of the dyadic field has an integral basis \(1,t\), since 1 is primitive in the free module over a DVR. Its discriminant \(b_0^2-4c_0\) represents the defining squareclass, where \(b_0,c_0\) are the trace and norm of \(t\). Since \(v_w(4)=6\), one must have \(v_w(b_0)\le1\), and division by \(b_0^2\) gives a unit congruent to one mod \(w^4\). This proves evenness at two and \(A=0\), also immediate in the split case of the quadratic extension. Thus the global class lies in \(\ker A\). The unit criterion when \(s=0\) now follows from \(s=r+1-\dim A(V)\), or directly from the ray sequence.

## Denominators under multiplication

If \(P\) is an affine rational pair of denominator \(t\), every affine multiple of it has denominator divisible by \(t\). The general good-place statement here is the flex calculation in [the prime review](Dec26PrimeReview.md). We include the special places and allow nonsquarefree \(D\).

At a prime \(p\mid t\) let \(k=v_p(t)\), so both coordinates have valuation \(-k\). For \(p\ne3\) pass if necessary to the unramified extension containing \(\omega\). By \((x,y)\mapsto(\omega x,\omega^2 y)\), or a power, one may arrange cancellation \(v_p(x+y)>-k\). This automorphism is translation by a boundary flex. It has order three and no fixed point over an algebraic closure, so its linear part is the identity. As the other two linear factors have valuation \(-k\), one gets \(v_p(x+y)=v_p(D)+2k\). This gives \(v_p(X)=-2k,\ v_p(Y)=-3k\) for odd \(p\). At two there is no need for translation. For odd \(D\), use \(X'=X/4,\ Y'=(Y-4D)/8\), with \(Y'^2+D Y'=X'^3-7D^2\). For even \(D\) use \(X_0,Y_0\). On either integral model the valuations are \(-2k,-3k\). Conversely in the formal subgroup of depth at least \(k\), the first Weierstrass coordinate has valuation at most \(-2k\), recovering cancellation of that depth. For odd \(p\ne3\) this also follows directly from \(x+y=12D/X\) and \((x-y)=Y/(3X)\). At two the formulas give the same depth since \(v_2(x-y)=1-k'\) and \(v_2(x+y)=v_2(D)+2k'\) for exact formal depth \(k'\). The formal subgroup is closed under multiplication. Undoing a translation by a boundary point only multiplies the coordinates by units.

At three the factor \(x^2-xy+y^2\) has valuation \(1-2k\) by clearing the denominator and reducing the two units modulo three. Thus \(v_3(X)=2-2k,\ v_3(Y)=3-3k\). For \(k\ge2\) use the formal subgroup at depth \(k-1\). For \(k=1\) use the nonsingular reduction subgroup. In fact poles of depth one give unit \(X,Y\), all deeper poles reduce to infinity, and integral pairs give singular reduction \((0,0)\). This proves the assertion at all primes. For the standard formal and reduction filtrations see [Silverman, Chapters IV and VII](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf).

In rank one it follows that the denominator of a generator is the least denominator, and every least pair has that same denominator. This is the reason separate local tests can be combined on a single pair.

## Numerical checks and scope

The [certified class-group calculations](Dec26StrictThree.gp) check these data independently of the proof. The columns give the ordinary class group, the dyadic ray class group with conductor dividing \(\mathfrak l^2\) when there is one dyadic prime, and the ray class group with conductor dividing the product of the two primes over three. A numeral denotes the order of a cyclic group. See [the two-ray analysis](Dec26StrictReview.md) for the dyadic prescription with two primes and for the distinction between a Selmer class and a rational point. The [independent Lean replay](Dec26ShaReplay.md) checks the finiteness input on its own toolchain.

| \(D\) | ordinary | dyadic | over three | \(j\) | checked pair \((X,Y)/t\) |
|---:|---:|---:|---:|---:|---:|
| 7 | 3 | 3 | 3 | 0 | \((2,-1)/1\) |
| 20 | 1 | 1 | 1 | 2 | \((19,1)/7\) |
| 43 | 3 | 3 | 3 | 0 | \((7,1)/2\) |
| 61 | 3 | 3 | 6 | 0 | \((5,-4)/1\) |
| 70 | 3 | two primes | 3 | 2 | \((53,17)/13\) |
| 97 | 3 | 6 | 6 | 0 | \((14,-5)/3\) |
| 6973 | \(21\times3\) | \(21\times3\) | \(21\times3\) | 0 | \((1727,470)/91\) |

At 97 one has \(s=1,\ j=0\). The denominator of **every** rational pair is divisible by three. At 61 the same order of the ray group over three gives a different answer since the dyadic ray group has odd order. At 43 the two bits together permit a simple dyadic pole. The last row illustrates a limit even when both small primes are absent. One has \(6973+(-19)^3=114\), with 7 and 13 still in the displayed denominator. These examples do not measure how often either ray test succeeds as the integer coordinate varies.
