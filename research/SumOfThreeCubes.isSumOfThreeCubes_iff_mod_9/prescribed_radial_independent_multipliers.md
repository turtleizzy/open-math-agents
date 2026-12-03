# Two independent integral marks with prescribed local level

Fix a nonzero integer \(n\not\equiv\pm4\pmod9\) and an integer \(M\ge1\). For either requested sign of \(1+4\lambda^3\), there exist an integer \(\lambda\), a squarefree integer \(r>1\) with at most two prime factors, and an absolute \(\eta>0\) with the following property. For every sufficiently large \(X\), at least \(c_{n,M} X^{1/3}/(\log X)^3\) distinct positive squarefree integers \(k\le X\) satisfy all of the following.

- \(k\equiv1\bmod M\), \((k,6nM)=1\), and \(r\mid k\). Every prime factor of \(k/r\) exceeds \(X^\eta\).
- The plane \(z=\lambda(x+y)\) on level \(nk\), with flex origin \([1:-1:0:0]\), contains two independent integral points \(H,Q\). Their nonzero pair sums have ratio \(r\).
- The same integral \(Q\) has infinitely many decompositions \(Q=P+R\) into independent rational points with coprime exact denominators, both tending to infinity. Given a prime \(p\nmid 6(1+4\lambda^3)\) and a finite exclusion set, all the \(P\) may have a permanent denominator prime \(p\), and all the \(R\) a single permanent prime \(q\) outside that set and distinct from \(p\). Permanence refers to every nonzero scalar multiple on this marked plane.

Thus the number of prime factors of \(k\) is absolutely bounded. The plane and the ratio stay fixed as \(X\) grows. The first point can approximate specified integral local solutions with unit pair sum and nonzero pair difference to any finite precision. The second approximates the transposition interchanging their first two coordinates. This reaches the local data of every admissible \(n\). The construction systematically introduces the factor \(r\), coprime to \(n\), so it gives no integral point at \(n\) itself. The parameter identities have Lean certificates. The local inverse-function argument, specialization and analytic counting below are paper proofs. [Lean identities](PrescribedRadialIndependentMultipliers.lean) · [Fixed-level additive decomposition](radial_independent_integral_sums.md#prescribing-an-old-prime-on-each-individual-level)

## Local levels and a single global plane

Take \(S\) to contain all primes dividing \(6nM\), all primes at most seven, and any additional prescribed primes. For each \(p\in S\) take a local integral triple of level \(n\) with \(s=x+y\) a unit and \(w=x-y\ne0\). Such triples always exist. For \(p>3\) dividing \(n\) start from \((1,0,-1)\bmod p\). For \(p>3\) not dividing \(n\), the sum of three cube sets is the entire field by bijectivity if \(p\equiv2\bmod3\), and by Cauchy–Davenport and the cube set's size \((p+2)/3\) otherwise. In a nonzero triple over an odd prime field some nonopposite pair contains a nonzero entry. Permute that entry first. Hensel lifting in this coordinate gives an open two-parameter neighborhood. For \(p=2\) use \((1,0,0)\) or \((1,0,1)\) modulo two. For \(p=3\) the residues \(0,1,2,3\bmod9\) use \((1,0,-1),(1,0,0),(1,0,1),(1,1,1)\), and their negatives handle the other classes. A 3-adic unit congruent to \(\pm1\bmod9\) is a cube. The cube map at a nonzero point is locally invertible over \(\mathbb Q_3\), so sufficiently close choices of \(y,z\) admit \(x\) near its chosen root. In every case the two-dimensional neighborhood contains points with \(x\ne y\), since the diagonal cuts out a proper curve.

Choose an auxiliary prime \(q>3\) outside \(S\) with \(q\equiv2\bmod3\), impose \(\lambda\equiv0\bmod q\), and choose an integer \(\lambda\) of sufficiently large magnitude and the requested sign sufficiently close to \(z/s\) at all specified primes by CRT. Put \(K=1+4\lambda^3\), \(\delta=-K/3\). Then \(K\) has the requested sign and \(\delta\) is nonsquare in \(\mathbb Q_q\), since \(-3\) is a quadratic nonresidue at \(q\). Retain \(s\) and vary \(w\) slightly so that
\[
                       K s^3+3s w^2=4n .
\]
This is possible since nonzero squares are open in \(\mathbb Q_p^\times\), also at two and three. The first triple on this new plane approximates the original input at each specified prime.

## A conic and its local range when the ratio varies

Choose a positive integer \(B\) supported on \(S\), sufficiently divisible at every \(p\in S\) that \(1+\delta B^2\) has a square root \(a_0\) near 1 in \(\mathbb Q_p\), and \(3\mid B\). For an integer \(a\) put
\[
 r=a^2-\delta B^2,\qquad U_0=(a+r^2)/B,\qquad V_0=(1+ra)/B .
\]
The norm of \((a+\sqrt r)(1+r\sqrt r)/B\) gives \(U_0^2-rV_0^2=\delta(1-r^3)\). For variables \(u,v\) set
\[
 s_1=u^2-rv^2,\quad s_2=r s_1,\quad
 w_1=U_0(u^2+rv^2)+2rV_0uv,\quad
 w_2=V_0(u^2+rv^2)+2U_0uv.
\]
Writing \(w_1+w_2\sqrt r=(U_0+V_0\sqrt r)(u+v\sqrt r)^2\) gives \(w_1^2-rw_2^2=\delta(1-r^3)s_1^2\). Thus the triples \(((s_i+w_i)/2,(s_i-w_i)/2,\lambda s_i)\) have the same level
\[
 N=\frac{s_1}4(Ks_1^2+3w_1^2)
  =\frac{3r}{4(1-r^3)}s_1(w_2-rw_1)(w_2+rw_1).                 \tag{1}
\]
In particular all three factors of the sextic in \(u,v\) are quadratic over \(\mathbb Q\).

At each prescribed \(p\) we first solve for \(a,u,v\) over \(\mathbb Q_p\). Treat \(r\) as a variable near 1, choose \(\eta(r)=\sqrt r\) near 1, \(a(r)=\sqrt{r+\delta B^2}\) near \(a_0\), and put \(A_\pm=(a(r)\pm\eta)(1\pm r\eta)/B\). At \(r=1\) we have \(A_-\!=0\), \(A_+\ne0\), and \(A_-'=-3(a_0-1)/(2B)\ne0\). With the local target \(s,w\) just constructed, use a new variable \(L=u+\eta v\) and set \(u-\eta v=s/L\). The equation for \(w_1=w\) becomes
\[
                  A_-(r)s^2-2wL^2+A_+(r)L^4=0 .
\]
At \((r,L)=(1,0)\) its derivative in \(r\) is nonzero. Hence for every sufficiently small nonzero \(L\) there is a solution \(r(L)\longrightarrow1\) by the local implicit-function theorem. It gives \(s_1=s\), \(w_1=w\), \(s_2\to s\), \(w_2\to-w\), since \(w_1+\eta w_2=A_+L^2\). Both triples are therefore \(p\)-integral, even at \(p=2\). Choose one such small \(L\) at each \(p\). There are open neighborhoods of the resulting \(a,u,v\) on which both triples stay integral and \(N-n\in p^{v_p(n)+\max(1,v_p(M))}\mathbb Z_p\). Any additional finite requested precision can be imposed at the same time.

Impose on \(a\) the resulting congruences at \(S\) (so \(r\) is a unit there), and impose \(a\equiv1\bmod p\) at the other prime divisors of \(K\). The polynomial \(a^2-\delta B^2\) in the resulting progression parameter is integral, irreducible since \(\delta\) is nonsquare, and has positive leading coefficient. It has no fixed prime divisor. Primes dividing the progression modulus give units and all other primes exceed two and have at most two roots. Iwaniec's theorem permits arbitrarily large \(r\) with at most two prime factors counted with multiplicity. Only finitely many values can be squares, since \((\sqrt r-a)(\sqrt r+a)=-\delta B^2\) is a fixed nonzero integer. Fix one squarefree \(r>1\) and its \(a\). This is the single place that needs the two-almost-prime theorem. If no bound on the fixed factor count is required, the elementary squarefree sieve for a quadratic suffices here. [Iwaniec, *Almost-primes represented by quadratic polynomials*, first-page theorem](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356556735_0047/LOG_0016.pdf)

## Exact prime contents

Write \(u=b/D,\ v=d/D\), where \(D\) is supported on \(S\). At each \(p\in S\) choose the minimal exponent clearing the two local denominators. Taking \(L\) small ensured that one input had negative valuation there, since \(u-\eta v=s/L\). Consequently the desired local \(b,d\) are primitive at \(p\). Impose on \(b,d\) sufficiently close integral residues to give both integral marks and the listed congruences. At every other prime the formulas for both marks are integral.

At \(p\mid r\), one has \(p\notin S,\ v_p(r)=1\). Set \(u=1,v=0\bmod p\). Then \(s_1\) is a unit, \(v_p(s_2)=1\), and \(w_2\equiv V_0\equiv1/B\bmod p\) is a unit. Computing \(4N=s_2(Ks_2^2+3w_2^2)\) gives \(v_p(N)=1\). At \(p\mid K\) outside \(S\), the congruence on \(a\) gives \(r\equiv1\) and \(U_0\equiv2/B\), so \(u=1,v=0\) gives unit \(N\). At any remaining exceptional prime \(p\) we have \(p>7,\ p\nmid 6rKBD\). The sextic \(s_1(Ks_1^2+3w_1^2)\) is not identically zero modulo \(p\). Otherwise over the algebraic closure \(w_1=\xi s_1\) for a nonzero \(\xi\), and comparison of the \(u^2\) and \(v^2\) coefficients gives \(U_0=\xi=-U_0\), impossible. There are at most six projective roots, so a unit residue of \(N\) can be prescribed. Impose the chosen classes by CRT.

To specify the finitely many exceptional primes, exclude the denominator primes and those of the discriminant of the sextic and its scalar factors in (1). Its six roots are distinct in characteristic zero. Indeed over a splitting field put \(x=u+\sqrt r v,\ y=u-\sqrt r v\). Then \(s_1=xy\) and \(2w_1=A_+x^2+A_-y^2\) with \(A_+A_-=\delta(1-r^3)\ne0\) evaluated at the fixed \(a,r\). The remaining quartic, as a quadratic in \((x/y)^2\) after a nonzero scalar, has leading coefficient \(A_+^2\), constant coefficient \(A_-^2\), and discriminant \(16\delta^2r^3\ne0\). Thus none of the four roots coincides with either axis, and all are simple. The same expression shows that the sign of real \(N\) changes across the slope \(u/v=\sqrt r\). Fix a sufficiently small real box on the chosen side, with both coordinates positive and comparable to its scale \(H_0\), so that \(N\) has the sign of \(n\) and \(|N|\asymp H_0^6\).

## A rough squarefree cofactor and the number of distinct levels

On this fixed parameter progression \(k/r=N/(nr)\) is integral and prime to every fixed exceptional prime. Outside these primes its local divisibility agrees with (1). Count parameters in the fixed box at scale \(H_0\). At a good prime \(p\) let \(\rho(p)\le6\) be the number of projective roots of the sextic. The fraction of all residues giving divisibility is
\[
              g(p)=\frac{1+(p-1)\rho(p)}{p^2}\le 6/p+1/p^2.
\]
Extend this multiplicatively on squarefree integers prime to the fixed exclusions. At a squarefree modulus \(e\) there are at most \(7^{\omega(e)}e\) relevant residue pairs. Counting on each pair and using CRT with the fixed progression gives the main term (box volume divided by the fixed progression's covolume) times \(g(e)\), with error \(O(7^{\omega(e)}(H_0+e))\). Its sum to \(H_0^{1/3}\), even with fixed divisor-power weights, is \(O_\epsilon(H_0^{4/3+\epsilon})\).

The lower-bound beta sieve with this level and dimension bound six supplies at least a constant times \(H_0^2\prod_{p\le z}(1-g(p))\) pairs avoiding primes up to \(z=H_0^\theta\) for a sufficiently small absolute \(\theta>0\). Indeed the required two-endpoint upper bound for the reciprocal product follows uniformly from \(g(p)\le6/p+1/p^2\), Mertens' theorem, and omission of the primes up to seven. Removing finitely many further primes improves this dimension bound. [Rosser–Iwaniec beta sieve applied with a dimension upper bound](https://doi.org/10.1017/S1474748025000076)

In fact the product is \(\asymp_{n,M}(\log z)^{-3}\). The first quadratic has splitting field \(\mathbb Q(\sqrt r)\), real quadratic. The remaining two each have splitting field \(\mathbb Q(\sqrt\delta)\). It is quadratic by the auxiliary congruence. It differs from the first field since every prime dividing \(r\) is prime to \(6K\) and has valuation one in \(r\). To verify this, the ratios \(h=w_1/s_1,\ j=w_2/s_1\) identify the parameter line birationally with \(h^2-rj^2=\delta(1-r^3)\). Over \(\mathbb Q(\sqrt r)\) the function \(h+\sqrt r j\) is the nonzero constant \(U_0+\sqrt r V_0\) times \((u+\sqrt r v)/(u-\sqrt r v)\), a degree-one parameter. This birational map extends to an isomorphism of smooth projective conics. At the zeros of \(w_2\mp rw_1\) one has \(h=\pm\sqrt\delta,\ j=\pm rh\), with the sign relating \(j\) and \(h\) fixed by that quadratic. Thus at good primes \(\rho(p)=3+\chi_r(p)+2\chi_\delta(p)\), with the two nonprincipal quadratic characters of these fields. Mertens' theorem in the two fixed systems of residue classes, or the fixed-modulus prime number theorem in arithmetic progressions and partial summation, gives the asserted order.

Nonprimitive pairs still present have a common prime \(p>z\) and cost \(O(H_0^2/z+H_0\log H_0)\). For a remaining primitive pair, any good \(p\) with \(p^2\mid k/r\) must square-divide one quadratic and hence \(p\ll H_0\). A projective root modulo \(p\) is simple and lifts uniquely modulo \(p^2\). Primitive pairs in one such residue direction have determinants divisible by \(p^2\); hence their distinct slopes in our fixed bounded interval are separated by at least \(p^2/(C H_0^2)\). Each slope determines just one positive primitive pair. Summing \(O(1+H_0^2/p^2)\) per root over \(z<p\ll H_0\) removes \(O(H_0+H_0^2/z)\) pairs. Both errors are little-oh of \(H_0^2/(\log H_0)^3\).

Finally an integral first mark has \(s_1\mid N\), since \(z_1=\lambda s_1\) and \(x_1^3+y_1^3\) is divisible by \(x_1+y_1\). Given \(N,s_1\ne0\), the level formula gives at most two values of \(w_1\), then at most two of \(w_2\) since \(s_2=r s_1\). The square \((u+\sqrt r v)^2=(w_1+\sqrt r w_2)/(U_0+\sqrt r V_0)\) gives at most two possible pairs \(u,v\), since \(r\) is nonsquare. The multiplicity is therefore at most \(16\tau(|N|)\). For our surviving levels \((n,k)=1\) and \(k\) is squarefree with an absolutely bounded number of primes: \(k\ll_{n,M}H_0^6\) and every factor outside \(r\) exceeds \(H_0^\theta\). This makes the multiplicity \(O_n(1)\). Taking \(H_0\) to be a suitable constant times \(X^{1/6}\) gives the stronger count
\[
                        \gg_{n,M} \frac{X^{1/3}}{(\log X)^3}
\]
with prime factors of \(k/r\) exceeding \(X^\eta\), for example \(\eta=\theta/7\) for all sufficiently large \(X\).

## Independence after specialization

Over the same parameter conic \(h^2-rj^2=\delta(1-r^3)\), divide the two spatial points by \(s_1\). Their common normalized level is \(N_*=(K+3h^2)/4\), and their pair sums are now 1 and \(r\). The short model of this radial cubic has \(Y^2=X^3+C,\ C=-432KN_*^2,\ X=12N_*/s,\ Y=36N_*w/s\), where \(s,w\) are the normalized pair sum and difference. The invariant \(X^3/C=-4N_*/(Ks^3)\) is nonconstant for both sections. A torsion section has constant invariant, as seen after adjoining a sixth root of \(C\) and trivializing the twist over an algebraic closure of the constants. Hence each section is nontorsion. The involution \((h,j)\mapsto(h,-j)\) fixes the first and negates the second. Applying it to any zero integral relation proves their independence.

At \(h=\sqrt\delta\) on the smooth conic one has \(j=\pm r\sqrt\delta\ne0\), so \(h-\sqrt\delta\) is a uniformizer and \(N_*\) has a simple zero. The sextic twist coefficient \(C\) has order two there. Its defining character on the geometric function field is nontrivial. The geometric constant trace therefore vanishes: any nonzero map from a constant abelian variety to this twist would, after trivialization, be a constant homomorphism to the constant elliptic curve. A nonidentity twist automorphism cannot fix the image of a surjection to that elliptic curve. Silverman's specialization theorem gives independence for all rational parameter slopes of sufficiently large height. Primitive pairs in the fixed box have unbounded height uniformly with \(H_0\). Rescaling the three spatial coordinates by \(s_1\ne0\) identifies each normalized cubic with the actual level \(N\) and preserves the marked origin. The two integral points on \(N\) are consequently independent. Apply the fixed-level additive decomposition to either integral mark with the other one as independent point. [Silverman, *Heights and the specialization map for families of abelian varieties*](https://doi.org/10.1515/crll.1983.342.197) · [Author's notes on the specialization theorem](https://swc-math.github.io/aws/2024/2024SilvermanNotes.pdf#page=61) · [Fixed-level additive decomposition](radial_independent_integral_sums.md#prescribing-an-old-prime-on-each-individual-level)
