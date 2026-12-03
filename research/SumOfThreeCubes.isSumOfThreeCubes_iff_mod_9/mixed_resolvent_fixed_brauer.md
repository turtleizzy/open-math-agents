# Surface Brauer evaluations on a single prime-coordinate fiber

Let $n$ be cubefree with $n\equiv3,6\bmod9$, put $\sigma=1,-1$ respectively, and take a prime $q>\max(7,|n|)$ with $q\equiv2\bmod3$. Fix $m=-\sigma q$ for odd $n$ and $m=2\sigma q$ for even $n$. Set $D=n-m^3$, which is nonzero, and assume $D\not\equiv\pm3\bmod7$. These hypotheses give integral points on the fixed fiber over every $\mathbf Z_p$ and real points. At two this uses the fixed odd or twice-odd local statements, independently of the more restrictive auxiliary congruence in the original prime selection. At three one has $m\equiv\sigma\bmod3$. [Local prime-coordinate fiber theorems](MixedResolventGoodPlaces.lean) · [Small places](MixedResolventSmallPlaces.lean)

**For every such $n$ there are infinitely many primes $q$ giving a coordinate $m$ for which a single fixed fiber carries an integral adele orthogonal to every Brauer class of the surface.** One more congruence modulo four suffices. The complete criterion below also detects fixed fibers obstructed by those same classes. On a given fiber additional Brauer classes decide the remaining global integral question exactly. The results below use the full surface group calculation in [the companion proof](mixed_resolvent_brauer.md).

## The signature test

On the fiber write $b=u-mk$, $c=u+2mk$, $a=(b+c)/2$; then $bc(b+c)=D$. Integral parameters are characterized by $3\mid 2b+c$ and $3m\mid c-b$. Record the pair of quaternion invariants of $(nm,a/b),(nm,a/c)$ in $G=(\mathbf Z/2)^2$, using $1$ for invariant $1/2$. Write $P=\{00,01,10\}$. Addition below is coordinatewise modulo two and means set addition when applied to sets. Start with the following dyadic set $A$.

| Conditions | $A$ |
|---|---|
| $n$ odd, $v_2(D)=1$ | $G$ |
| $n$ odd, $v_2(D)=2$ | $\{11\}$ |
| $n$ odd, $v_2(D)\ge3$ | $\{00\}$ |
| $e=v_2(n)\in\{1,2\}$, $w=(n/2^e)(m/2)\equiv3\bmod4$ | $\{00,11\}$ |
| $e=1$, $w\equiv1\bmod4$ | $\{00\}$ |
| $e=2$, $w\equiv1\bmod4$ | $\{01,10\}$ |

Let $\delta$ be the parity of the number of primes in $\{7,13\}$ having odd valuation in $n$. The set of all total quadratic signatures equals $A+\{\delta\cdot 11\}$ with the following additions.

- Add $P$ once if $v_5(n)$ is odd.
- Add $P$ once if $nm<0$.
- Add $G$ once if any prime $p=11$ or $p\ge17$ has odd valuation in $n$.

The fiber carries an integral adele orthogonal to $\operatorname{Br}(X_{\mathbf Q})$ exactly when this sum contains $00$. Indeed the order-three surface generator takes all three invariants on the fixed $m$ at three, where the two quaternion invariants always vanish. Hence it can cancel the cubic sum independently. [Kernel-checked triadic slope lift](MixedResolventBrauerArithmetic.lean)

For the positive assertion choose $m\equiv n+2\bmod4$ for odd $n$, giving $v_2(D)=1$. For even $n$ choose $w\equiv3\bmod4$, giving both diagonals, either of which can compensate $\delta$. The other variable local terms all admit $00$. These conditions each prescribe an odd unit class for $q$ modulo four. Combine it with $q\equiv2\bmod3$ and any permissible nonzero class modulo seven by CRT and Dirichlet. The finite seven-class lemma even allows requiring $7\nmid D$. This gives a reduced progression for $q$ with positive relative Dirichlet density among primes. In the converse direction, let $n$ be odd with exactly one of $7,13$ occurring to odd valuation, and with even valuations at all other $p>3$. Then on *every* fiber with $v_2(D)\ge3$ only $00$ is available at 2, and the real place cannot supply $11$. Every such fiber satisfying the hypotheses is locally soluble and fails the surface Brauer test. [Seven residue calculation and Dirichlet selection](MixedResolventPrimeCoordinates.lean)

Combining this progression with the earlier parameter finiteness theorem gives a further distinction for **every** fixed cubefree hard $n$. All but finitely many fibers in this progression have no integral point even though each admits an integral adele orthogonal to every class on the surface. The independent finiteness argument invokes the height theorem of Amoroso–Masser–Zannier, followed by a Laurent continued-fraction argument and Thue's theorem; it is currently a written external-input deduction. No effective final cutoff or integral triple follows here. If $n=g^3 n_0$ is arbitrary with $v_3(n)=1$, the rational isomorphism $(m,u,k)\mapsto(gm,gu,k)$ transports the positive adelic assertion from $n_0$ to common coordinates $gm$, integral at each finite place. [Fixed-level parameter finiteness](mixed_resolvent_thue_finiteness.md)

## Local derivation

For $p>3$ dividing $n$, normalize $(b,c)$ modulo $p$ by scaling by $1/m$. This leaves both ratios unchanged and reduces the cubic to $2abc=-1$, $2a=b+c$. All three factors are units. Each such seed lifts with $m$ fixed, since the partial derivatives of the homogeneous binary cubic cannot both vanish at a nonzero level, by Euler's identity. Even $v_p(n)$ gives $00$. For odd $v_p(n)$ the quadratic signatures are the square/nonsquare indicators of $ab$ and $ac$. For each signature prescribe twists of the two square roots of $a/b,a/c$ on the projective plane cubic $2abc=-m^3$. Each of the four covers over $\mathbf F_p$ is geometrically the same connected genus-four curve, with at most six points over the three flexes at infinity. The Weil bound exceeds six for $p\ge83$. Every signature therefore occurs for such $p$. Testing $5\le p<83$ gives $P$ at 5, only $11$ at 7 and 13, and all four elsewhere. All odd $p\nmid 3n$ give $00$, including $q$. At infinity, if $nm>0$ the signatures are $00$. For $nm<0$ setting $b=c$ realizes $00$, and $b:c=1:-2$ or $-2:1$ gives both off-diagonal signatures. Scale by a real cube root to obtain the exact nonzero $D$. Both ratios cannot be negative because $2a=b+c$.

At 2 the condition on $(b,c)$ is unrestricted for $m$ odd, and is exactly $b\equiv c\bmod2$ for $v_2(m)=1$. For any nonzero trial pair with $v_2(bc(b+c))=v_2(D)$, scale $b,c$ by the cube root of the unit $D/[bc(b+c)]$. This realizes the desired exact fiber, preserves the signatures and preserves the lattice. Consequently finite witnesses of the right valuation suffice. In the following calculations the integral second slots $2(b+c)b,\ 2(b+c)c$ differ from the two original slots by squares.

If $m,n$ are odd let $x=nm\bmod8$. For depth one, $x=3$ or $7$. The following test pairs $(b,c)$ realize the indicated signatures using the usual dyadic Hilbert formula.

| $x$ | $00$ | $01$ | $10$ | $11$ |
|---|---|---|---|---|
| 3 | $(1,1)$ | $(1,2)$ | $(2,1)$ | $(1,5)$ |
| 7 | $(1,1)$ | $(2,3)$ | $(1,6)$ | $(1,2)$ |

At depth two $x=5$, whose Hilbert symbol with any nonzero operand equals its valuation modulo two. Exactly one of $b,c,b+c$ has valuation two and the others are odd. Both second slots have odd valuation. At all depths at least three, $x=1$ and the first slot is a square. These fibers have points, for instance by scaling $(1,2^d)$ at depth $d$.

For $v_2(m)=1$ let $n=2^e s$, $m=2j$ with $s,j$ odd. Then $w=sj$, $v_2(D)=e$ and $b,c$ must both be odd. At $e=1$, $v_2(nm)=2$ and $b+c$ has valuation one, hence $b\equiv c\bmod4$. Both second slots $a/b,a/c$ are units with the same residue modulo four. Their Hilbert bits are both zero for $w\equiv1\bmod4$, and both diagonals occur for $w\equiv3\bmod4$, as witnessed by $(1,1),(1,5)$. At $e=2$ one has $v_2(nm)=3$ and $b+c\equiv4\bmod8$. Therefore $bc\equiv3\bmod8$. The product of the two second slots has squareclass $bc$, and $(2w,3)_2$ is nontrivial exactly for $w\equiv1\bmod4$. Thus only off-diagonals occur for $w\equiv1\bmod4$, both attained by $(1,3),(3,1)$. For $w\equiv3\bmod4$ only diagonals occur and $(1,3),(1,19)$ give both, in an order depending on $w\bmod8$.

## Full Brauer test on the affine fiber

Fix any nonzero integer $m$ and $D=n-m^3\ne0$. On the rational fiber the three functions $b,c,b+c$ are everywhere units. Every integer $M$ divisible by $3|m|$ and exceeding $|D|+2$ gives an effective finite test. An integral adele on that fiber orthogonal to $(b,\chi),(c,\chi)$ for every Dirichlet character $\chi$ modulo $M$ yields an actual integral point. In particular existence of an integral adele orthogonal to the **full fiber Brauer group** is equivalent to existence of an integral fiber point. This is the split-fiber form of the earlier finite-character arguments. [Total-sum test](total_sum_abelian_characters.md) · [Radial flex test](flex_character_integrality.md)

Indeed let $B,C,T$ be signed integers having respectively the finite valuations and real signs of the three idèles $b,c,b+c$. They are integers since all three functions take integral values locally. Their product is $D$ by its valuations and sign. Each normalized idèle, for instance $b/B$, has positive real component and finite components which are units. Global class field theory for $\mathbf Q$ identifies vanishing of all character-pairing sums modulo $M$ with $b_p/B\equiv c_p/C\equiv1\bmod p^{v_p(M)}$ at every $p\mid M$. The normalized idèle of $b+c$ is the inverse of their product and satisfies the same congruences. It follows that $B+C\equiv T\bmod M$. Since $|B|+|C|+|T|\le|D|+2$ by $|BCT|=|D|$, this gives $B+C=T$. Local lattice congruences give $3\mid2B+C$ and $3m\mid C-B$, because $3|m|$ divides $M$. Thus $u=(2B+C)/3,\ k=(C-B)/(3m)$ solve the target over the integers.

For example at $n=21$ take $q=29$, $m=-29$. The dyadic depth is one and all local solubility requirements hold. The fixed fiber passes every surface Brauer test. Yet $D=24410=2\cdot5\cdot2441$ with 2441 prime. One of $b,c,-b-c$ in a hypothetical integer solution would have absolute value at least 2441, while the other two would have nonzero integral product of absolute value at most 10, hence sum of absolute values at most 11. This rules out even an integer pair $b,c$ before imposing the fiber lattice. There is also a **single order-seven fiber Brauer class** obstructing every integral adele at $m=-29$. Let $\chi$ be any Dirichlet character of order seven modulo 29, and evaluate $(b+c,\chi)$. At 29 integrality forces $b=c=u\bmod29$, with $2u^3\equiv21$, hence $u\equiv20$. Thus $(b+c)^4\equiv11^4\equiv25\bmod29$. If the sum of local invariants vanished, the finite unit idèle normalized by the signed divisor $T$ of $24410$ as above would be in the kernel of $\chi$. This kernel has order four, so $T^4\equiv25\bmod29$. But the fourth powers of the signed divisors are precisely $1,7,16,24$. The resulting nonzero sum holds for every integral adele of this fiber. Its class has order seven since the evaluations are nonzero and the class is killed by seven.

In general a prime $q\equiv2\bmod3$ dividing $m$ and prime to $2n$ forces $b+c\equiv2u_q\bmod q$, where $2u_q^3\equiv n$. Thus any character modulo $q$ separating $2u_q$ from every signed divisor of $D$ yields such a single-class obstruction. This can be tested from $n,m$ without first constructing local points.

In contrast, $q=59$, $m=-59$ on the same original level has $D=205400$, dyadic depth three and the forced signature $11$ at seven. This locally soluble fiber already fails the restricted surface test. The original level itself has the integral representation $21=16^3+(-14)^3+(-11)^3$.

The [Lean arithmetic certificate](MixedResolventFixedBrauer.lean) checks the small-prime images, the entire depth-one/two dyadic table, both order-seven congruence statements, the general bound $p(p-1)\le|D|$ for every prime divisor of a nonzero integral $bc(b+c)$, and the absence of integral points at $(n,m)=(21,-29)$. Its printed axioms are among `propext`, `Classical.choice`, and `Quot.sound`. An [independent arithmetic verifier](mixed_resolvent_fixed_brauer_check.py) checks the small-prime images, dyadic witnesses and the two example levels. The Brauer group, class field theory and higher-prime deductions are classical.
