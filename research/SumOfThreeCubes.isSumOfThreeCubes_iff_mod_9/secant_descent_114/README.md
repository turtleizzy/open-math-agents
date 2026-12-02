# A fixed secant that reduces prime denominators for 114

Let $C$ be the tangent plane section of $X^3+Y^3+Z^3=114T^3$ at $P=(-77:-17:148:29)$. There is a fixed rational point $Q\in C$ such that for every $\varepsilon>0$ infinitely many points on $C$ of exact prime denominator $p$ have third intersection with the chord through $Q$ of reduced denominator below $\varepsilon p$. The two denominators are coprime for $\varepsilon<1$. There are also infinitely many unconditionally constructed pairs of denominators $d,e$ with $e\ll d^{1/3}$, via continued fractions. The curve has no point of denominator one. The prime distribution theorem, the orbit argument and the integral-point certificate below are external to Lean. The denominator cubic, its irreducibility, absence of a fixed prime divisor, and the cube-sum identity are also checked in [BinaryTangent.lean](../BinaryTangent.lean).

## The secant and the change in denominator

Let $H_i(u,v)$ be the four binary cubic forms with descending coefficient rows
$$
\begin{pmatrix}
813905&-1945452&2555262&-851278\\
-650167&635448&492282&-745250\\
416042&-2047248&1299738&-804972\\
143425&-586122&456452&-238800
\end{pmatrix}.
$$
Write $F=H_3$ and $H=(H_0:H_1:H_2:F)$. The node polynomial is $N=23253u^2-43278uv+27023v^2$ with negative discriminant. The vector with entries $29H_i-P_i F$ for $i<3$ equals $2N(745u-797v,-353u-475v,-197u+222v)$. These linear directions parametrize the pencil through $P$. Each meets $C$ with multiplicity at least two at $P$ and has one remaining intersection $H(u,v)$. No rational line in this pencil lies on the surface, by the absence of rational Fermat boundary points on the tangent plane. This parametrization covers every rational point except the node $P$.

For $Q=H(70,13)=(210001:-203985:29624:19140)$, the residual point on the chord through $Q$ and $H(u,v)$ is $H(g(u,v))$, with
$$
g=\begin{pmatrix}23905453&6592420\\43957878&-23905453\end{pmatrix}.
$$
Indeed the determinant of the three image vectors in coordinates $0,1,3$ has the three pairwise parameter differences as factors. The remaining symmetric polynomial, up to a nonzero constant and in affine parameters, is
$$
298595113305xyz-129661802868(xy+yz+zx)-105682373987(x+y+z)+347377657950.
$$
Putting $y=70/13$ and solving for $z$ gives $g$.

On primitive pairs $(u,v)$ write $c(u,v)=\gcd_i H_i(u,v)$ and $D(u,v)=|F(u,v)|/c(u,v)$. The integral quartic coefficient matrix of the eight products $uH_i,vH_i$ has Smith invariants $1,1,2,38,K$, where $K=79043568365494784314$. Thus $K$ times every quartic monomial lies in the integer span of these eight polynomials. In particular $c(u,v)\mid K$. Two explicit integer identities for $Ku^4$ and $Kv^4$ give an independent Lean proof for all primitive inputs. [Kernel-checked content bound](../Chart29Content.lean) If $M$ is any fixed integral nonsingular two-by-two matrix, $\gcd((M(u,v))_0,(M(u,v))_1)$ divides $|\det M|$. Homogeneity bounds $c(M(u,v))$ by $K|\det M|^3$.

The cubic $F$ is irreducible modulo 41 and has negative discriminant, so its roots have full $S_3$ Galois action. Any rational Möbius transformation carrying one of these roots to another permutes all three equivariantly. The centralizer of $S_3$ in $S_3$ is trivial, and a projectivity fixing three distinct points is the identity. Thus the real root $\alpha$ of $F(g(t,1))$ is a simple cubic irrational with $F(\alpha,1)\ne0$. There is an open interval to either side on which $K|F(g(t,1))|<\varepsilon|F(t,1)|$. The denominator inequality follows for every primitive rational parameter there.

To obtain primes in this interval, take a primitive integral vector inside the corresponding cone, with sign chosen for $F>0$. Some $A\in\mathrm{GL}_2(\mathbb Z)$ takes $(1,1)$ to that vector. The cubic $F\circ A$ is primitive and irreducible and has no fixed prime divisor. In the box $(X,X(1+\eta)]^2$ with $\eta=(\log X)^{-c}$, the count of its prime values is asymptotic to a positive constant times $\eta^2 X^2/\log X$. The images of these boxes lie in the chosen cone for large $X$. A prime value greater than $K$ is the actual reduced denominator. [Heath-Brown and Moroz, Theorem 2.1](https://ora.ox.ac.uk/objects/uuid%3Ae1fc87e1-42f5-4827-9b1e-acbc13c8bc99/files/m55653d0698350e03b318cdbb5ef1eccc)

For convergents $u/v$ to $\alpha$, the mean value theorem gives $|F(g(u,v))|\ll |v|$ and $|F(u,v)|\asymp |v|^3$. The uniform bound on $c(u,v)$ gives $D(g(u,v))\ll D(u,v)^{1/3}$. Neither the original denominator nor the new one in this continued-fraction assertion is required to be prime.

## Reachable denominators for finitely many fixed chords

For any finite set of nonidentity rational projectivities, every one of them increases $D$ by an arbitrarily large factor on some common open interval. Take an interval sufficiently close to the real root of $F$ and use the uniform bounds on the two contents above. The prime-values argument also supplies arbitrarily large prime-denominator starts in this interval.

There is a separate obstruction to arbitrarily long words in finitely many fixed chord involutions on $C$. The two roots $\xi,\bar\xi$ of $N(t,1)$ are the inverse images of the node. Over the imaginary quadratic field $L=\mathbb Q(\xi)$, set $w(t)=(t-\xi)/(t-\bar\xi)$. Every smooth rational chord center acts by $w\mapsto c/w$ with $c\in L^\times$. In the displayed symmetric collinearity rule $a xyz+b(xy+yz+zx)+c'(x+y+z)+d$, substituting $x=\xi,z=\bar\xi$ kills both coefficients of the resulting linear polynomial in $y$. This follows from the sum and product of the two node parameters, or by direct expansion. Thus every involution exchanges the two node parameters.

For any fixed bound $B$ there are finitely many smooth points with $D\le B$ by Thue's theorem, applied to the finite list $0<|F(u,v)|\le KB$. The set of points that can reach these terminal points by words in a fixed finite collection of chord involutions is contained in finitely many cosets of the subgroup of $L^\times$ generated by their multipliers. All valuations outside a fixed finite set of prime ideals vanish after allowing the fixed coset representatives. At parameter height $\max(|u|,|v|)\le H$, each valuation of $(u-\xi v)/(u-\bar\xi v)$ at the remaining primes is $O(\log(2H))$. Clear a fixed denominator from $\xi$ and bound the absolute norms of the numerator and denominator by $O(H^2)$. Within a coset the valuation vector determines $w$ up to a unit of the imaginary quadratic field, of which there are finitely many. Thus at most $O((\log(2H))^s)$ parameter points reach $D\le B$ for some fixed $s$. The prime-value counts above exceed this bound by a factor tending to infinity. The result concerns fixed chord centers on this one section.

## Why all integral points are excluded on this section

For an integral point in the parametrization choose primitive $(u,v)$ and change the common parameter sign so $F(u,v)=k>0$. Then $k=c(u,v)\mid K$, a squarefree product of eight primes. For each $p\mid K$, direct evaluation modulo $p$ gives one projective common zero of the four forms. When $p\mid k$, this restricts $(u,v)$ to a lattice of index $p$. For each of the 256 divisors $k$, combine these constraints, obtaining an index-$k$ lattice with basis $V,W$. A primitive $(u,v)=sV+tW$ gives primitive $(s,t)$. The form $F(sV+tW)/k$ has integer coefficients and must equal one. Testing both primitive projective charts and all cubic unit scalings modulo $8,9,7,19,29$ leaves eight lattices. The node itself has denominator 29.

Let $g(y)=y^3-y^2+4407278594y-94884494877500$ and work in the cubic field $M=\mathbb Q[y]/(g)$. With $\theta=(5854130000+38037y+y^2)/2140618125$ one has $F(\theta,1)=0$. For each surviving lattice let $I=(V_0-V_1\theta,W_0-W_1\theta)$ in the maximal order, allowing fractional ideals. Since $N(I)=k/143425$ and $N(u-v\theta)=F(u,v)/143425$, a solution would make $I$ principal.

The certificate gives factored expressions for a unit $e$ and eight elements $\beta$ with $(\beta)=I^{42}$. PARI/GP verifies the maximal order, exact fractional ideals, and the primality of the underlying rational primes in the element factorizations. Each candidate has a prime $\ell\mid42$ and two degree-one primes specified by $p$ and a simple residue root $r$ of $g$. The verifier checks $p\nmid\operatorname{disc}(g)$, that $-1$ is an $\ell$-th power at those places, and that $e$ is a nonpower at at least one. Since $M$ has signature $(1,1)$, its unit group modulo torsion is infinite cyclic and its sole roots of unity are $\pm1$. Consequently the class of $e$ generates the free part of the units modulo $\ell$-th powers. If $I=(\gamma)$, the equality $\beta=\gamma^{42}\cdot\text{unit}$ forces the same exponent $j\pmod\ell$ to satisfy $\chi(\beta)=\chi(e)^j$ at both places, where $\chi(a)=a^{(p-1)/\ell}\bmod p$. Direct evaluation shows that all $j$ fail. This proves the required nonprincipality for every candidate. The proof uses Dirichlet's unit theorem and exact ideal arithmetic without any class-number or fundamental-unit conjecture.

Run `python3 check.py` with SymPy and PARI/GP installed. Set `GP` to the path to the GP executable if necessary. [Verifier](check.py) · [Compact nonprincipality witnesses](p29_integral.json)

## The exact minimum is 29

The rational center $P=(-77:-17:148:29)$ attains 29. On the same curve all reduced denominators $d=1,\ldots,28$ are impossible. This stronger computation uses the same parametrization, Smith bound and lattice reduction. For a prospective reduced denominator $d$ one has $F(u,v)=kd$ after choosing signs, so the five modular tests above now test $d$ in place of one.

For each retained pair $(k,d)$ the very same ideal $I$ attached to its lattice contains $\alpha=u-v\theta$. The integral ideal $J=(\alpha)I^{-1}$ must have norm $kd/(143425N(I))$. In the surviving cases this is an integer between 1 and 28. Enumerating all integral ideals of each required norm gives 1,738 possibilities in total, allowing repetitions between candidate lattices. For each $q\mid K$ let $I_q$ denote the lattice ideal for $k=q$ and let $I_0=(1,\theta)$. The verifier checks $I=I_0\prod_{q\mid k}(I_q I_0^{-1})$ directly. It certifies generators of the 42nd powers of $I_0$, of the eight ideals $I_q I_0^{-1}$, and of the prime ideals occurring in $J$. Multiplying their residue characters at the specified primes applies the preceding test to $IJ$ for all 1,738 possibilities. It proves that 1,697 are nonprincipal.

For each of the 41 remaining cases the verifier checks an explicit generator $\beta$ of $IJ$. At an indicated totally split prime $p\in\{367,677,691\}$, the three residues of every $u-v\theta$ belong to the plane spanned by the residue vectors for $1$ and $\theta$. Each prime divisor $\ell$ of $p-1$ has a separate finite-place witness that $e$ is not $\pm$ an $\ell$-th power. Thus the index of the subgroup generated by $e,-1$ in the full unit group is coprime to $p-1$, and every global unit reduces modulo $p$ to $\pm e^j$ for some common $j\pmod{p-1}$ across all three factors. The verifier enumerates all $j$ and checks that the residue of $e^j\beta$ is outside the plane. The sign has no effect on plane membership. This rules out those 41 cases, completing the exclusion.

Run `python3 minimum.py` in the same environment as the shorter denominator-one replay. The full replay uses PARI/GP maximal-order and ideal arithmetic and SymPy exact integer linear algebra. The result is external to Lean. [Minimum verifier](minimum.py) · [Minimum certificate](p29_minimum.json)
