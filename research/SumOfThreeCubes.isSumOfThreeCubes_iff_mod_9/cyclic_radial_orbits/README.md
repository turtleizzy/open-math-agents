# Cyclic Fermat planes and the denominators of their three-cycles

Let the plane have primitive normal $(a,b,c)$ and saturated lattice $\Lambda\subset\mathbb Z^3$. Its binary cubic $F$ is the restriction of the sum of cubes. Assume its three zeros in the projective line form an irreducible cyclic orbit. Up to signs and permutation, $0<a<b<c$. The integer

$$d=\sqrt{3\bigl(4a^3b^3-(c^3-a^3-b^3)^2\bigr)}$$

is positive. In a saturated integral basis, $T=3d$ is the positive square root of the usual binary cubic discriminant. Positivity of the expression and its permutations forces all three entries of the normal to have the same sign. A repeated entry gives a rational zero. Conversely, distinct entries exclude a rational zero by Fermat's theorem for exponent three. The square-discriminant locus belongs to the classical construction of cyclic cubic points on a plane cubic. [Van Luijk, sections 2–3](https://pub.math.leidenuniv.nl/~luijkrmvan/cubics/cubics.pdf) · [Discriminant of the restricted form](../RadialPlaneComposition.lean)

## The index of the integral orbit lattice

For $F=Ax^3+Bx^2y+Cxy^2+Dy^3$, put $P=B^2-3AC$, $Q=BC-9AD$ and $H=C^2-3BD$. Then

$$R=\frac{1}{2T}\begin{pmatrix}-T-Q&-2H\\2P&Q-T\end{pmatrix},\qquad F\circ R=F,\qquad R^2+R+I=0.$$

The involution that changes the sign of $T$ interchanges $R$ and $R^2$. Define $M=\Lambda\cap R\Lambda$. Since $R^{-1}=-I-R$, this is the largest $R$-stable lattice inside $\Lambda$. Write $N$ for the least common denominator of the entries of $R$. The exact index is

$$[\Lambda:M]=N=\frac{d}{\gcd(d,3abc)}.$$

To verify the first equality, work at each prime $q$ with $q^e\parallel N$. The integral matrix $q^eR$ has a unit entry and determinant $q^{2e}$. Its Smith invariants are $1,q^{2e}$. The preimage of $q^e\Lambda$ therefore has index $q^e$ in $\Lambda$ and is precisely $M$ locally. The map $M/qM\to\Lambda/q\Lambda$ has a one-dimensional kernel $L$. This line is not stable under $R$. Otherwise $(M\cap q\Lambda)/q$ would be a larger stable sublattice of $\Lambda$.

The Eisenstein action $\omega\mapsto R$ makes $M$ a torsion-free rank-one module over the principal ideal domain $\mathbb Z[\omega]$. Choose a basis $V,RV$, put $v_i=V_i$, $w_i=(RV)_i$, and set $z_i=v_i-\omega w_i$. Then $F(V)=F(RV)=F(-V-RV)$ gives

$$\sum_i(v_i-w_i)\operatorname{Norm}(z_i)=0,\qquad
\sum_i(v_i+2w_i)\operatorname{Norm}(z_i)=0.$$

Thus $(\operatorname{Norm}(z_i))=\kappa(a,b,c)$ for a positive integer $\kappa$. In particular $az_1+bz_2+cz_3=0$. The cross product $V\times RV$ equals $\pm N(a,b,c)$. Taking the norm of $az_1+bz_2=-cz_3$ gives $\kappa(c^3-a^3-b^3)=ab(z_1\bar z_2+\bar z_1z_2)$. The difference $4\operatorname{Norm}(z_1)\operatorname{Norm}(z_2)-(z_1\bar z_2+\bar z_1z_2)^2$ is $3(v_1w_2-v_2w_1)^2$. Consequently $\kappa d=3Nabc$.

For $q\mid N$ the coordinate row vectors $(v_i,w_i)$ span the annihilator of $L$ modulo $q$. This line cannot be stable under the dual order-three action. If $q\mid\kappa$, all row norms vanish. But $\det((v_i,w_i),(w_i,-v_i-w_i))=-\operatorname{Norm}(z_i)$, so the nonzero row spans a stable line. Hence $\gcd(N,\kappa)=1$ and the index formula follows. Each $h_i\in\{a,b,c\}$ also has even valuation at every inert prime $q\equiv2\pmod3$, since it is a norm after multiplication by the common $\kappa$ and at least one $h_i$ is a unit at $q$. In particular $h_i\equiv0,1\pmod3$.

## Equal denominators

Let $P,RP,R^2P$ have cubical sum $n\ne0$ and equal reduced denominator $D$. Their three numerator vectors lie in $M$. For $q^e\parallel N$, choose a local Smith generator $V=q^eW$ of the line $L$ and complete it with $RV$. They form a local basis of $M$ because $L$ and $RL$ are distinct. In these parameters the restricted cubic equals

$$A_0(x^3-3xy^2+y^3)+B_0(x^2y-xy^2),\qquad
A_0=q^{3e}F(W),\quad B_0=3q^{2e}\sum_i W_i^2(RV)_i.$$

The two mixed coefficients add up to $-3A_0$ since $F(V+RV)=-A_0$. If $k$ is the valuation of the coefficient content of $F|_M$, then $k\ge2e$, and $k\ge2e+1$ at three. In particular

$$N^2\mid nD^3,\qquad 3\mid N\ \Longrightarrow\ 3N^2\mid nD^3.$$

For squarefree $n$, every prime of $N$ must divide $D$. An integer orbit for squarefree $n$ requires $d\mid3abc$.

Suppose $n$ is cube-free. Each numerator vector is primitive at every $q$. If $q\mid D$ this follows from the reduced denominator, and if $q\nmid D$ a common factor $q$ would imply $q^3\mid n$. In a Smith basis the bottom coefficient of $F|_M$ is divisible by $q^{3e}$. When $k<3e$, the primitive residual cubic thus vanishes on $L$. It also vanishes on $RL$ and $R^2L$ by invariance. The three distinct lines account for all projective zeros of the nonzero binary cubic. An integer numerator and its two iterates must avoid all those lines because they remain nonzero in $\Lambda/q\Lambda$. It follows that

$$v_q(n)+3v_q(D)=k\qquad(k<3e).$$

For $q\ge5$ with $q\nmid abc$, one has $k=2e$. Indeed $k>2e$ in a Smith basis would force the first three coefficients of the original $F$ to vanish modulo $q$, making its reduction a scalar cube. The scalar is nonzero because the smooth Fermat cubic contains no line. The intersecting line would be a flex tangent. The Hessian determinant of the Fermat cubic is $216xyz$, so a flex tangent has a zero coefficient in its normal. Consequently every $q\mid N$ with $q\nmid 6nabc$ must occur in $N$ to an exponent divisible by three.

When $n$ is even and cube-free, each numerator has a nonzero even-weight reduction modulo two. The three reductions sum to zero. They must be the three distinct nonzero vectors in the even-weight plane of $\mathbb F_2^3$, forcing the primitive normal to be odd in every coordinate. For an integer orbit at $n=114p$ with $p\notin\{2,3,19\}$, each numerator also has all coordinates congruent to the same nonzero class modulo three. Thus $a+b+c\equiv0\pmod3$. Since the normal entries are all Eisenstein norms, this forces $a,b,c\equiv1\pmod3$.

## Positive examples on two fixed planes

The following numerator triples, divided by $D$, represent $114p$. Within each row their coordinate sums distinguish the three unordered triples. Each triple has a coordinate prime to three, so its denominator is exact.

| $p$ | $D$ | Primitive plane normal | Numerator triples |
|---:|---:|---|---|
| 5,016,631 | 3 | $(34029,100471,110227)$ | $(-2850,-7297,7531)$, $(-1311,3257,-2564)$, $(4161,4040,-4967)$ |
| 107,686,807 | 27 | $(84427,85059,109573)$ | $(451751,-451356,2299)$, $(-648307,-199995,654778)$, $(196556,651351,-657077)$ |

The same two targets also have integer triples $(1685,-1615,44)$ and $(2588,-1699,-535)$ respectively. At $n=118$ a symmetry integral on the full saturated plane $(7,37,39)$ yields the integer orbit $(5,-2,1),(87,207,-212),(-92,-205,211)$. Lean checks the explicit identities, the two large prime certificates, and the coordinate witnesses for exact denominators. [CyclicRadialOrbits.lean](../CyclicRadialOrbits.lean)

Each of the two $114p$ examples extends to arbitrarily large primes $p$ with the same denominator on its respective fixed plane. Divide the stable cubic by $D^3$ to obtain an integral binary cubic $f$. The coefficients, in descending powers of $x$, are $(2093174,-4493577,-5357835,9851412)$ and $(281826,2425215,-3270693,281826)$. The respective seed $s$ is $(-15,-7)$ or $(197,-20)$ and $f(s)=114p_0$ with the prime $p_0$ in the table. Put $b=(1,0)$. The binary form $G(u,v)=f(us+114vb)/114$ has integer coefficients and is irreducible because its parameter change is invertible over $\mathbb Q$ and the boundary plane has no rational flex. Its pure coefficients $p_0$ and $114^2 f(b)$ are coprime in both cases. Hence $G$ has no fixed prime divisor and has arbitrarily large prime values by the binary cubic theorem. For any such prime other than three, $u$ must be a 3-adic unit. The new parameters then reduce to a nonzero multiple of $s$ at three, preserving the exact denominator of every iterate. Equal ordinary coordinate sums occur on at most three rational lines in the parameter plane because the sums are three distinct linear forms, as witnessed by the seed. A fixed rational line yields at most one positive prime value of a homogeneous integer cubic, so omitting these lines leaves arbitrarily large primes. [Heath-Brown and Moroz, Theorem 1](https://ora.ox.ac.uk/objects/uuid:f9bbed32-c170-427e-b683-8fd72a426827)

For each such $p$ outside the finite set dividing $6\cdot114\cdot d\cdot55$, the projective curve has positive rank. The degree-three Hessian quotient has equation $Y^2=X^3+B$ with $B=-3(d\,114p/6)^2$. Each affine input point maps to a rational point with finite coordinates on this model. There is no rational point of order two because $v_p(B)=2$. Its third division polynomial is $3X(X^3+4B)$, and $B<0$, so neither factor yields a rational 3-torsion point. Reduction at 5 and 11 is good for both fixed planes; cubing is bijective in both residue fields, giving group sizes 6 and 12 respectively. Reduction injects prime-to-residue-characteristic torsion. In particular 5-primary torsion is excluded at 11 and 11-primary torsion at 5. The torsion subgroup is therefore trivial. Once an affine point exists, the plane cubic and its quotient are isogenous after choosing an origin, so the Jacobian of the plane cubic has positive rank as claimed. The two example normals have $N=3$ and $N=81$; away from three all three denominators agree automatically. An open neighborhood of the seed in the 3-adic elliptic group retains the exact three-adic depth of each iterate. Infinitely many rational points lie in that neighborhood, by translating the seed by suitable multiples of an infinite-order point. Across these infinitely many orbits, denominators can vary. [Covering formula](../radial_plane_composition.md) · [Bhargava, Elkies and Shnidman, Remark 31](https://math.huji.ac.il/~shnidman/j=0fixedtypos.pdf)

## Bounded calculation at 114

Compile `search.cpp` with C++17 and `-O3`. Running the executable with `130000` enumerates primitive odd Eisenstein norm entries and filters by the square condition and necessary projective residue conditions. The real triangle bound and the square-root test use exact integer comparisons after the floating estimate. Each candidate is ordered $a<b<c$. All 67 retained rows appear in `normals_130000.txt`. Run `python3 verify.py` in this directory to test each row. It requires SymPy for integer factorization. Three normals survive the ordinary tests alone. The orbit-lattice exclusions $(q,e,k)$ for those three are

| Normal | $(q,e,k)$ |
|---|---|
| $(171,181,271)$ | $(487,1,2)$ |
| $(5977,16777,18669)$ | $(7,2,5)$ |
| $(6759,29419,31003)$ | $(3,3,8)$ |

Five normals survive the orbit-lattice test alone. The ordinary local tests exclude these at $7,3,3,13,7$ respectively in printed order. Thus at target 114 there is no equal-denominator three-cycle on a plane with irreducible cyclic boundary and normal of height at most 130,000. Separately, running the search executable with `180000 integral` omits the target-specific projective conditions, requires all entries to be $1\bmod3$, and tests $d\mid3abc$. It returns no rows. This prohibits an **integer** three-cycle on these planes for every squarefree $114p$ up to that normal-height bound. It leaves open larger normals and representations outside this construction.

For the first survivor of the ordinary tests, `rank_zero.gp` additionally verifies that its Hessian quotient has rank zero and trivial torsion, with the number field certified by `bnfcertify`. Thus that plane carries no rational affine 114 point at any denominator. The equal-denominator exclusions above need no rank computation. The matrix identities, lattice cubic identity and its divisibility, norm-index square identity, finite parity table, and explicit examples are Lean-checked. The lattice arguments, elliptic group arguments, binary prime-values theorem, and exhaustive search are outside the kernel.

## An effective test through a prescribed rational point

Fix an integer numerator $A=(A_1,A_2,A_3)$ and reduced denominator $D$ with $F(A)=nD^3$ for a nonzero cube-free, noncube target $n$. Set $C_i=F(A)-A_i^3$. These integers are all nonzero. For an equal-denominator orbit through $A/D$, every prime power $q^m\mid\gcd(d,h_i)$ divides $C_i$. Indeed

$$d^2=-3(h_j^3-h_k^3)^2+6h_i^3(h_j^3+h_k^3)-3h_i^6.$$

Since $2m\le3m$, it follows that $2v_q(h_j^3-h_k^3)\ge2m-v_q(3)$, so $q^m\mid h_j^3-h_k^3$. Primitivity of the normal makes both $h_j,h_k$ units at $q$. Cubing $A_j h_j\equiv-A_k h_k\pmod{q^m}$ gives $q^m\mid C_i$. No prime of $d$ can divide two normal entries. Therefore

$$d\mid3K\prod_i |C_i|,\qquad K=\prod_q q^{\lfloor v_q(|n|D^3)/2\rfloor}.$$

Here $N\mid K$ follows from the index-squared bound. For any $q\equiv2\pmod3$, $q\ge5$, every divisor $q$ of $d$ must already divide $N$. If $q\nmid abc$ this follows from the index formula. Otherwise take $s=v_q(h_i)>0$ at its one divisible coordinate. The displayed identity gives

$$d^2+3(h_j^3-h_k^3)^2=3h_i^3(2h_j^3+2h_k^3-h_i^3).$$

The final factor is a unit because $h_j^3\equiv h_k^3\not\equiv0\pmod q$. Inertness makes the left valuation $2\min(v_q(d),v_q(h_j^3-h_k^3))$. Hence $v_q(d)\ge3s/2>s$ and the index formula again gives $q\mid N$.

Choose an integral basis $V,W$ perpendicular to $A$, with $V\times W=\pm A$. The possible normals $h=Vx+Wy$ are determined by the sextic Thue equations

$$\Delta_A(x,y)=3\bigl(4h_1^3 h_2^3-(h_3^3-h_1^3-h_2^3)^2\bigr)=d^2$$

for the finitely many positive divisors above. The discriminant of this binary sextic is

$$-2^{12}3^{16}F(A)\prod_i C_i^3.$$

To verify the identity, set $A=(p,q,1)$, $h=(x,y,-px-qy)$. The sextic coefficients have degree at most six in each of $p,q$ and their discriminant degree ten in the coefficients. The asserted identity thus has degree at most sixty in each input. The exact interpolation script checks all $61^2$ pairs in the rectangular grid. The general case follows from homogeneity and the transformation law $(\det B)^{30}$ for reparameterizing a binary sextic. One can arrange $A_3\ne0$ by permutation. The sextic is therefore separable for every such $A$. Each nonzero right-hand side has effectively finitely many integer solutions. For an irreducible sextic this is the classical effective Thue theorem. If there are multiple rationally irreducible factors, one can also enumerate their finitely many divisor values and eliminate the two parameters by resultants. Solutions give finitely many candidate normals at every height. Test each for primitiveness and positivity, then compute $R(A/D)$ and $R^2(A/D)$ directly.

For the archived list of 208 numerator triples at 114, direct residue checks on the two other numerator rows exclude 24 of the points at 5, another six at 11, and another one at 17. In each case, a possible partner $B$ must satisfy $F(B)=F(-A-B)=F(A)$ with both rows nonzero modulo the indicated prime. The all-positive normal excludes another 13 archived points with all coordinates positive. These 44 exclusions apply at every normal height. The separate two-cube point $(9109,-901,0)/1878$ lies on no irreducible cyclic radial plane, since its normal would have $9109a=901b$ with $v_{17}(901)=1$ and $v_{17}(9109)=0$, incompatible with even valuations at this inert prime. [Archived point check](known_points.py)

## Full exclusion through $(-36,19,35)/3$

There is no equal-denominator three-cycle on a cyclic radial plane of any height through this rational 114 point. The proof uses two unconditionally solved cubic Thue equations. The table below and the two scripts reproduce the finite steps. [Local and quadratic checks](first_point.py) · [Certified cubic Thue checks](first_point_thue.gp)

Write $A=(-36,19,35)$ and $D=3$. A saturated normal basis is $(3,2,2),(1,-11,7)$. The three pair sums of cubes are $49734,-3781,-39797$. The initial bound gives 512 positive divisors for $d$, while $N\in\{1,3\}$ since $3N^2\mid3078$ whenever $3\mid N$ and no other prime can divide $N$. Enumerate the two charts of primitive local parameters for the sextic in this basis. At $2^7,3^9,7^3,13^3,19^3$, successively impose its square root $d$, odd normal at two, the common sign of the nonzero entries modulo three, and the elementary valuation bound from $d\mid3Nabc$. This gives 27 possible divisors. The inert prime 17 cannot divide $d$ because it cannot divide $N$.

Also $e=v_3(d)\ge5$ is impossible. If all normal entries are units then $e=1$, as follows from their cubes modulo nine. Any divisible entry must be the first because only $C_1$ is divisible by three. If $s=v_3(a)$, the index formula gives $e\le s+2$, thus $s\ge3$. From $19(b-c)=36a-54c$ one has $v_3(b-c)=3$ and $v_3(b^3-c^3)=4$. But

$$d^2+3(b^3-c^3)^2=3a^3(2b^3+2c^3-a^3)$$

has left valuation nine and right valuation at least ten. This leaves precisely $d/3=1,307,61093,718687,13655053$. In each of the five cases $v_3(d)=1$, so $N=1$ by the index formula. All three normal entries are units at three. Indeed if one were divisible then the last equation would have right valuation at least four and left valuation two (the other normals are congruent units modulo three). Since the normal is proportional to $(1,1,1)$ modulo three, every coefficient in the cubic on the saturated plane is divisible by three.

Choose the global Eisenstein basis $V,RV$ of $M=\Lambda$. The restricted cubic divided by three has form

$$g(x,y)=u(x^3-3xy^2+y^3)+v(x^2y-xy^2),\qquad v^2+3uv+9u^2=d/3.$$

The norm identity follows from $\operatorname{disc}(g)=(v^2+3uv+9u^2)^2$ and discriminant scaling. Negating both basis vectors makes $u\ge0$. Interchanging $R$ and $R^2$ replaces $v$ by $-3u-v$, so arrange $2v+3u\ge0$. Consequently the positive definite quadratic norm equation lists every possible $(u,v)$ by taking the square root of $4(d/3)-27u^2$.

If the original numerator has basis parameters $(x,y)$, then $g(x,y)=1026$. Its next numerator has parameters $(-y,x-y)$. The derivative of $g$ at $(x,y)$ in that direction equals $\sum_i A_i^2(RA)_i$, since $3g$ is the sum of the three cubed physical linear forms. The code compares this derivative with all possible integral partner residues modulo 8, 9 and 5. The only surviving cubic equations are

$$6x^3-x^2y-17xy^2+6y^3=1026,\qquad
126x^3+593x^2y-971xy^2+126y^3=1026.$$

Both PARI/GP 2.15.4 calls use `thueinit(f,1)` for unconditional number-field certification. Both `thue(t,1026)` calls return the empty set. The two checks together took under three seconds and 14 MiB in the recorded run. This final Thue computation is outside Lean. [PARI/GP Thue documentation](https://pari.math.u-bordeaux.fr/dochtml/html-stable/General_number_fields.html#thueinit)


## The remaining archived points of denominator two or three

The same method excludes $(-2555,-1026,2609)/3$ and $(-55648340,-14232281,55956937)/2$ from equal-denominator cyclic orbits, at all normal heights. These are statements about the specified numerator triples. The archive supplies no exhaustive classification of all rational triples at either denominator. [Exact divisor and norm enumeration](small_denominator_points.py) · [Final certified cubic equations](first_point_thue.gp)

For the denominator-two input, oddness of the normal implies $d$ is odd. Because every prime of $N$ divides the denominator, the index is one. For the denominator-three input the possible indices are again one and three. The index formula at three gives $N=1$ when $v_3(d)=1$ for either input. In that case the saturated cubic has coefficient content divisible by three. When $v_3(d)>1$, exactly one of the primitive normal's entries is divisible by three. The cubic on the saturated lattice is then primitive at three, because modulo three it is the cube of the coordinate sum, which is nonzero on that plane. At $N=3$ its restriction to $M$ has coefficient content of valuation exactly three, by the index-squared bound with its extra factor three and the inclusion $3\Lambda\subset M$.

More explicitly, divide the stable cubic by $s=N^2$, also including the extra factor three if $3\mid N$ or $v_3(d)=1$. The resulting invariant form $g$ has coefficients $u,v,-3u-v,u$. Its positive norm equation is $v^2+3uv+9u^2=r=3dN^3/s^2$. The code enumerates all these pairs by factoring the norm in the Euclidean ring of Eisenstein integers. At rational primes $q\equiv1\pmod3$ dividing $r$, a primitive such form reduces to a single cube of a linear form times $u$. For example over $\mathbb F_q$ the invariant subspace of cubics is spanned by the cubes of the two linear eigenforms of the order-three matrix, and discriminant zero forces one coefficient to vanish. When $q\nmid 114D$ and $u\not\equiv0$, the value $114D^3/(su)$ must thus be a cube modulo $q$. The code applies this test and the two-parameter polar check described above. The derivative check in general is $s\,dg(P)[RP]=3\sum_i A_i^2(RA)_i$.

The projective residue checks retain 48 discriminant divisors for the denominator-two point and 244 for the second denominator-three point. All norm forms for the first point fail a finite residue test. For the second point precisely the form $(u,v)=(6,2573)$ survives, with $s=3$, $r=6666967=19\cdot211\cdot1663$. The certified PARI/GP calculation gives no integral solution to $6x^3+2573x^2y-2591xy^2+6y^3=1026$. Together with the first denominator-three calculation, this excludes all three specified orbits without a search cutoff on normal height.
