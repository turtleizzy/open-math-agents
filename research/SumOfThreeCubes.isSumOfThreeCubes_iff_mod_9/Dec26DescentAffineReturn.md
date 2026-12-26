# An explicit return from denominator three

Write an incoming representation as
\[
 27n=A^3+B^3+(3w)^3,\qquad D=(A^3+B^3)/27,\qquad n=w^3+D.
\]
Assume the numerator is primitive at three. Cube residues mod 9 allow this ordering, and both \(A,B\) are units at three. Call an integer hard when its residue mod 9 is 3 or 6.

## A finite test on the actual input

For nonzero \(D\), enumerate the signed divisors \(e\mid 4D\). Find the integer square roots \(h\) of \((16D/e-e^2)/3\), keeping only actual integers with \(h\equiv e\pmod2\). Put \(m=(h+e)/2,\ l=(h-e)/2\). Require \(m\ne0\) and \(l/m=t^2\) for a nonzero rational \(t\). Compute \(v=t(2w-l)\). An integer \(v\equiv m\pmod2\) gives the integral output
\[
  \left(\frac{m+v}{2},\frac{m-v}{2},w-l\right).
\]
For this test there is no prior integral output in the data. It is necessary and sufficient for an integral return on any rational affine line whose three slopes in \(w\) are \((t,-t,1)\), in any order, with \(t\ne0\). For slopes \((0,0,1)\) the separate test is an integral pair at level \(D\).

Indeed, write the three affine functions as \(tw+b,-tw+c,w+d\). Put \(m=b+c\). The quadratic and linear coefficients give \(d=-mt^2\) and \(b-c=-mt^3\) when \(m t\ne0\). The constant coefficient gives \(4D=m^3-l^3\) with \(l=mt^2\). If the output is integral at an integer \(w\), both \(m,l\) are integers. Writing \(e=m-l, h=m+l\) now gives \(16D=e(e^2+3h^2)\). The case \(m=0\) would force \(D=0\). Conversely the displayed output has the required cube sum by the identity in the Lean file. [Lean arithmetic](Dec26DescentAffineReturn.lean)

There are prescribed inputs where this test succeeds although an integral pair at level \(D\) is impossible. Take \(D=-182\). For every integer \(w\), the old numerators are \((-17,-1,3w)\) and an integral output is \((3w-13,14-3w,w-9)\). The test uses \((m,t)=(1,3)\). No two integer cubes sum to 182. Indeed \(s=x+y\) would be positive, divide 182 and satisfy \(s^3\le4\cdot182\), so \(s\in\{1,2,7\}\). None of these three sums admits the identity modulo 27. Both the obstruction and the return are kernel-checked. In particular \(w\equiv-1\pmod3\) gives hard levels.

There are also primitive inputs where both tests fail. Take \(D=-813=(1^3+(-28)^3)/27\); the hard levels here arise when \(3\mid w\). It is 6 mod 9, so it is not a sum of two integral cubes. In a nonconstant opposite-slope return, \(ml=(mt)^2\) is an integer square because a rational square root of an integer is integral. Modulo 7, \(4D=m^3-l^3\) and this square condition force \(D\) to be 0, 2 or −2. In fact the two unit cubes agree when both \(m,l\) are units, and at most one unit cube remains otherwise. The given \(D\) is −1 mod 7. This excludes the chart for every \(w\), without asserting anything about other representations. [Lean residue check](Dec26DescentAffineReturn.lean)

## Infinitely many cube classes of incoming residuals

Take coprime integers \(a,b\), \(b>0\), with \(3\mid a, 3\nmid b\) and
\[
 C^2=37a^4+118a^2b^2+37b^4.
\]
Set \(D=128(b^6-a^6)\), and for any integer \(j\) set \(w=4a^2+bj\). The two independent identities are
\[
 \begin{split}
 A&=9(b^2-a^2)+C,\qquad B=9(b^2-a^2)-C,\qquad A^3+B^3=27D,\\
 w^3+D&=(aj+4b^2)^3+(-aj+4b^2)^3+(w-8a^2)^3.
 \end{split}
\]
Here \(m=8b^2\) and \(t=a/b\). Both old numerators are 3-adic units. The class \(w\equiv1\pmod3\) gives \(n\equiv3\pmod9\), and negation gives the opposite hard class. [Kernel-checked identities and residues](Dec26DescentAffineReturn.lean)

The smooth quartic \(Y^2=37t^4+118t^2+37\) has rational points \(O=(3,64), Q=(3,-64)\). Its map \((t,Y)\mapsto(37t^2,37tY)\) lands on \(E:y^2=x^3+118x^2+1369x\). The image of \(O\) is \(P=(333,7104)\); the duplication formula gives \(x(2P)=(185/24)^2\). The integral short model obtained by \(X=9x+354,Y'=27y\) still has \(X(2P)\) nonintegral at two, so the Nagell–Lutz theorem proves that \(P\) is nontorsion. Taking \(O\) as origin on the quartic, the map followed by translation by \(-P\) is a homomorphism; it sends \(Q\) to \(-2P\). Multiples of \(Q\) occur infinitely often in any prescribed neighborhood of the identity at both two and three by compactness. Thus one can choose infinitely many distinct \(t=a/b\) arbitrarily close to 3 at these two primes, in particular with \(a,b\) odd. Clearing \(b^4\) gives integer \(C\). For any fixed nonzero rational cube class of \(D\), the corresponding \(t\) give rational points on \(1-t^6=c s^3\) for a fixed nonzero \(c\). This degree-three cover of the projective line has six totally ramified points and is unramified at infinity. Its genus is four, so Faltings gives only finitely many such \(t\). The constructed residuals occupy infinitely many distinct rational cube classes. The arithmetic consequences of the elliptic group law and Faltings are paper proofs. [Silverman, Chapter VIII](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf) · [Faltings, Satz 7](https://math.uchicago.edu/~drinfeld/Deligne%27s_conjecture_Manin_conf/Faltings_argument/Faltings.pdf#page=17)

For each such \((a,b,C)\), impose \(w\equiv4a^2\pmod b\), \(w\equiv1\pmod3\) and \(w\) odd. The polynomial \((w^3+D)/3\) on this progression is an irreducible integer cubic because \(-D\equiv-2\pmod9\) is not a cube. Its values are units at 2 and 3. For an odd prime \(p\mid b\), the numerator is \(-64a^6\pmod p\), a unit. At all remaining primes \(p\ge5\), at most three roots mod \(p\) are excluded. Hence this polynomial has no fixed prime square divisor. Hooley's cubic theorem gives a positive density of parameters with squarefree cofactor, and thus \(\gg_{a,b} X^{1/3}\) distinct squarefree hard levels up to \(X\). [Hooley, *On the power free values of polynomials*](https://www.cambridge.org/core/journals/mathematika/article/abs/on-the-power-free-values-of-polynomials/6D363FABBDA7487687237A23BACA693F)

Homogenizing the \(-182\) seed gives infinitely many hard levels with a prime cofactor. Let \(w=3v-j\);
\[
 G(v,j)=\frac{w^3-182j^3}{3}=9v^3-9v^2j+3vj^2-61j^3.
\]
The irreducible binary cubic has coprime values \(9,-61\) at \((1,0),(0,1)\). Heath-Brown–Moroz gives infinitely many positive primes \(p=G(v,j)\). For \(p>3\), \(j\) is a unit mod 3 since \(G\equiv-j^3\pmod3\). The old numerators at \(27\cdot3p\) are \((-17j,-j,3w)\), the new triple at \(3p\) is \((3w-13j,14j-3w,w-9j)\). This applies to the primes attained by the form. More generally, no finite list of noncube residual classes \(D_i\) can cover every level in any full nonzero arithmetic progression, even allowing all scalings \(w^3+D_i j^3\) with \(w,j\) integral and fixed integer representatives \(D_i\). For each index choose a distinct prime of irreducible reduction of \(T^3+D_i\), away from the progression modulus and \(3D_i\), by Chebotarev. Force valuation one at each chosen prime by CRT. A divisible value of the binary form forces both parameters to be divisible at that prime. [Heath-Brown and Moroz, Theorem 1.1](https://ora.ox.ac.uk/objects/uuid%3Ae1fc87e1-42f5-4827-9b1e-acbc13c8bc99/files/m55653d0698350e03b318cdbb5ef1eccc#page=1)

## Rational affine formulas for an arbitrary incoming pair

Suppose a single rational construction gives three affine polynomials in \(w\), with coefficients in \(\mathbb Q(A,B)\), whose cubed sum is \(w^3+(A^3+B^3)/27\). After a fixed permutation it must keep the coordinate \(w\) and apply a fixed integer multiplication to the old point on its two-cube elliptic curve. In particular, on every hard primitive input at which the construction is defined, it cannot yield an integral triple. The successful lines above depend on special arithmetic restrictions on the incoming pair.

For the geometric assertion, put \(r=A/B\) and adjoin \(s^3=1+r^3\). The smooth completion of this curve, denoted by \(C\), is a Fermat elliptic curve. Scaling the affine coordinates, including \(w\), by \(3/(Bs)\) gives a family of lines on the fixed smooth cubic threefold \(X_1:\ X_1^3+X_2^3+X_3^3-W^3=T^3\). Its Fano surface embeds in its Albanese. A rational map from \(C\times\mathbb P^1_B\) to this surface is independent of \(B\); restriction to a line in the second factor gives a constant map to an abelian variety. The induced map on the smooth proper curve \(C\) extends everywhere. A constant Fano point would be an affine line stable under nonidentity scalar multiplication, by the deck action on \(s\). Such a line contains the affine origin, which lies off \(X_1\). The image is therefore a translate of an elliptic subgroup of the Albanese, since any morphism from an elliptic curve to an abelian variety is a homomorphism up to translation. Roulleau identifies the corresponding family of lines as the ruling of a cone with a unique vertex. [Roulleau, Proposition 10 and the Albanese embedding](https://arxiv.org/pdf/0804.1861#page=4) · [Prior fixed-threefold application](fixed_plane_coprime_cosets_and_thue_models.md)

The vertex is fixed by the deck transformation, which scales all four affine coordinates. It lies at infinity; and because every line is a graph in \(W\), its unique point at infinity has \(W\ne0\). A cone vertex on a diagonal cubic has exactly two nonzero coordinates. Indeed the diagonal quadratic form with coefficients equal to the signed coordinates of the vertex must vanish on its tangent hyperplane. If the support has size \(k\), the tangent restriction has rank \(k-2\): on the nondegenerate support the tangent subspace is the orthogonal complement of the isotropic vertex. Thus the support has size two. Galois invariance makes this vertex rational. Its other nonzero coordinate is a numerator and its ratio to \(W\) equals 1. All three slopes are therefore zero except that single unit slope. Comparing the squared term in \(w\) forces that coordinate to equal \(w\) exactly.

Normalize the remaining rational pair by \(Bs/3\). The map \((r,s)\mapsto(r/s,1/s)\) identifies \(C\) with \(E_1:u^3+v^3=1\). The new pair defines a rational self-map of \(E_1\) over \(\mathbb Q\), independent of the rational parameter \(B\) by the same argument. Its form is \([k]+T\) because \(\operatorname{End}_{\mathbb Q}(E_1)=\mathbb Z\) (the action on an invariant differential is rational; the full CM endomorphism ring intersects \(\mathbb Q\) in \(\mathbb Z\)). The translation \(T\) is fixed by the order-three scalar action. Its three geometric fixed points are the points at infinity of the Fermat cubic, just one of which is rational. This one is the chosen origin, so the translation is zero. A constant affine pair cannot be fixed by this scalar. Descending back gives precisely a group multiple of the incoming Fermat pair.

To see the pointwise obstruction, hard \(w^3+D\) forces \(D\) into one of \(\pm2,\pm3,\pm4\pmod9\). In the last two cases even a 3-adic integral pair is impossible. In the first case the integral Weierstrass equation \(Y^2=X^3-432D^2\) is minimal at three: its discriminant has valuation nine. For the old pair \((a,b)=(A/3,B/3)\), the standard formulas are
\[
 X=12D/(a+b),\qquad Y=36D(a-b)/(a+b).
\]
The unit case gives \(v_3(A+B)=2\), since \(v_3(A^2-AB+B^2)=1\). Thus \(X,Y\) are both 3-adic units and the old point has nonsingular reduction. Any putative integral pair has same-sign unit coordinates mod 3, hence has both Weierstrass coordinates in \(3\mathbb Z_3\), giving the singular point. The nonsingular-reduction points form a subgroup. [Silverman, Chapter VII, Proposition 2.1](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf)

## Low-degree polynomial changes in the free coordinate

For a fixed nonzero integer \(D\), no triple of rational polynomials of exact maximum degree two can have cubed sum \(w^3+D\). For exact maximum degree three, no such triple has an integral specialization at a hard level. Here is the coefficient computation, independent of the Fano-surface argument.

By Fermat's theorem for exponent three the two highest-degree coordinates have opposite leading coefficients and the third, \(z\), has lower degree. Write \(L=x+y\). If \(L=0\), the target would be a polynomial cube. Otherwise \(\deg(x^3+y^3)=2\deg x+\deg L\). At degree two there is no cancellation with \(z^3\). At degree three one must have \(L=m\ne0\) constant and \(\deg z=2\). Set \(V=x-y\). Then \(4(w^3+D)=m^3+3mV^2+4z^3\). After writing \(P=hw+k\), with \(h\ne0\), the cancellation of degrees six, five and four gives
\[
 z=z_0-3mP^2,\qquad V=e+6mP^3-3z_0P.
\]
Indeed for leading coefficients \(V_3,z_2\) one takes \(h=-V_3/(2z_2)\) and translates \(P\) to kill the linear coefficient of \(z\). The total becomes
\[
 9m^2eP^3-\tfrac94mz_0^2P^2-\tfrac92mez_0P+z_0^3+(m^3+3me^2)/4.
\]
It is a cube of an affine linear polynomial plus \(D\). The derivative therefore has a double root, and its discriminant gives \(z_0(z_0^3+24me^2)=0\). Put \(g=1/h,\ t=g/m\). Comparison of leading coefficients yields \(g^3=9m^2e\). In the case \(z_0=0\) this gives \(P=w/(mt)\), \(4D=m^3(1+t^6/27)\). Otherwise \(z_0=-2mt^2/3\), \(P=w/(mt)+t/3\), \(4D=m^3(1-t^6)\).

At an integral hard specialization the three numerators are units of the same sign mod 3, so \(m=x+y\) is a unit. In the first branch the integrality of \(D\) gives \(v_3(t)\ge1\). In the second it gives \(v_3(t)\ge0\), and a unit \(t\) would give \(D\equiv0\pmod9\), contrary to a hard level. In both branches \(D\equiv\pm2\pmod9\), which makes \(w\) a unit. Thus \(v_3(P)=-v_3(t)<0\), while \(z=z_0-3mP^2\) has valuation \(1-2v_3(t)<0\). This excludes the cubic case at every hard specialization.

Over the generic input field \(\mathbb Q(A,B)\), even the cubic polynomial identities themselves are impossible. After passing to \(C\times\mathbb P^1_B\) as above, the nonzero functions \(t\) and \(Bs/(3m)\) on this product would map it to a fixed curve of the shape \(1+\lambda t^6=4Y^3\), of genus four. A rational map from a rational curve or an elliptic curve to this curve is constant. This forces \(m\) to be a constant multiple of \(Bs\), contradicting its membership in the base function field. The algebraic-geometric and valuation arguments in these final sections are paper arguments. The original implication for an arbitrary incoming pair remains open.
