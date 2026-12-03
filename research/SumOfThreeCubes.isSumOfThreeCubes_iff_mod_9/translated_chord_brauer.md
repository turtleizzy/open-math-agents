# Global reciprocity on the fixed-direction chord

Let $V=(76,81,-112)$ and $n\ne0$. A marked secant consists of $R$, $P=R+hV$, $Q=R+jV$ with cube sum $n$. The local and prime-multiple results use the rule that $R$ is integral and the other two affine denominators are exactly 133 and 1089. On this fixed direction the exact integral-terminal claim **fails already at $n=11$ and $n=33$**. At $n=17$ it fails with arbitrary rational offsets through an integral terminal. All three original integers have integral representations. Conversely, for every $n\bmod9\in\{2,3,6,7\}$ a different, fixed allocation of the denominator primes gives a single exact-level unit Thue fiber carrying an integral adele orthogonal to the original-surface Brauer classes of **all three** endpoints simultaneously. This last assertion leaves open the existence of a global integral solution and any extra Brauer classes of the incidence surface or Thue fiber. [Fixed-direction construction](translated_chord_levels.md)

A second single direction gives this simultaneous orthogonality for every nonzero admissible target. [All targets with denominators 27 and 28](translated_chord_flex_brauer.md)

## One identity for three surface classes

Write $K=\mathbf Q(\omega)$, $\omega^2+\omega+1=0$. On the original projective cubic the relevant class at a mark $(x,y,z)$ is
\[
 \mathcal A(x,y,z)=\operatorname{Cor}_{K/\mathbf Q}
 \bigl((x+\omega y)/(x+y),\,n\bigr)_\omega.
\]
It generates the affine Brauer group modulo constants for noncube $n$. A rational first factor contributes zero after corestriction, by conjugation, so one may use $x+\omega y$ itself. At $p\nmid3n$ every projective local point has zero invariant: the cubic and its class have good reduction and the smooth special fiber is geometrically integral; the vertical residue of the symbol is zero since its two entries are units at the generic point of that fiber. At real points the order-three invariant is zero. These facts also follow by purity and evaluating the extending class on the proper smooth model. [Colliot-Thélène–Wittenberg, Propositions 2.1 and 3.1](https://arxiv.org/pdf/0911.3539)

At every place the three endpoint invariants sum to zero. Let $x(t),y(t),z(t)$ be the line coordinates and write $t_\omega,t_1$ for the zero of $x(t)+\omega y(t)$ and $x(t)+y(t)$ respectively. Factoring $F(R+tV)-n$ at its three roots gives
\[
 \prod_{T=R,P,Q}\frac{x_T+\omega y_T}{x_T+y_T}
  =\left(\frac{V_1+\omega V_2}{V_1+V_2}\right)^3
       \frac{z(t_\omega)^3-n}{z(t_1)^3-n}.
\]
Each of the last two entries is a norm from $K(\sqrt[3]n)$. The identity of Brauer classes extends through specializations where the displayed functions cannot be directly evaluated, by unramifiedness or continuity at smooth local points.

## Counterexamples to the universal fixed-direction construction

For the original assignment, $j$ has exact denominator $1089=3^2\cdot11^2$. At three, $Q_x$ has valuation $-2$ while $Q_y=R_y+81j$ is integral. Put $t=Q_y/(Q_x+Q_y)\in9\mathbf Z_3$. The local symbol's first entry is $1+(\omega-1)t$. It is a cube in $K_3$, since its difference from 1 has valuation at least 5 while $2v_{K_3}(3)=4$. Thus Hensel gives $\mathcal A(Q)_3=0$ independently of $n$.

At 11, after multiplying by $j^{-1}$ the mark reduces to $(10,4,9)$ over $\mathbf F_{11}$. Its first entry is $7+5\omega$ in $\mathbf F_{121}$, and $(7+5\omega)^{40}=10+10\omega=\omega^2\ne1$. For either $n=11$ or $33$ the target has valuation one at 11. The tame symbol gives a nonzero cubic invariant; local corestriction preserves the invariant. The only possible other finite places of ramification are three and eleven. This contradicts global reciprocity for $Q$. Both original targets are represented:
\[
 11=(-2)^3+(-2)^3+3^3,\quad
 33=8866128975287528^3-8778405442862239^3-2736111468807040^3 .
\]
The second representation is due to Booker. At a different level $11\ell$ or $33\ell$ with a new prime $\ell\nmid33$, the new place can contribute the opposite invariant. A congruence $\ell\equiv1\bmod M$, even with $33\mid M$, does not determine the cubic character of $(Q_x+\omega Q_y)/(Q_x+Q_y)$ modulo $\ell$. The previously proved prime-multiplier result is consistent with the obstruction. [Booker's original paper](https://arxiv.org/abs/1903.04284)

For $n=17$, $n\equiv-1\bmod9$ is a cube over $\mathbf Q_3$. Thus all three-adic evaluations are zero. At 17, $g=F(V)/3=-144837$ is a unit. Both rational offsets from an integral terminal solve the monic integral equation obtained by dividing $g t^2+B t+A$ by $g$, so both offsets are $17$-integral. All three marks reduce to nonzero vectors on the Fermat boundary since $v_{17}(n)=1$. For an affine mark reducing to $(x,y,z)$ its invariant is zero exactly when $x+\omega y$ is a cube in $\mathbf F_{289}^\times$. The rational factors have no effect since $\mathbf F_{17}^\times$ consists of cubes there. At least one of $x,y$ is nonzero. Exhausting all nonzero projective $R$ on the boundary and both roots of the residual quadratic, including coincident reductions, gives no line on which all three characters vanish. Thus reciprocity at 17 for the three rational marks is impossible, independently of their denominators elsewhere. Nevertheless $17=2^3+2^3+1^3$.

## Repair for every hard target at the level of the original Brauer group

Keep the same $V$. Choose $h$ long at $7,11,19$, and $j$ long only at 3. Thus $D_h=16093=7\cdot11^2\cdot19$ and $D_j=9$. For every $n\equiv\pm3\bmod9$ there are exact-level local marks in the required integral lattices, simultaneously orthogonal to $\mathcal A(R),\mathcal A(P),\mathcal A(Q)$ over all places. No cubefree hypothesis is needed.

First arrange $\mathcal A(Q)_p=0$ at every finite $p\ne3$. The statement is automatic at good places away from $n$. At 2 the primitive seeds used in the fixed-direction proof have $R_x$ odd and $R_y$ even. In the residue field the offset equation is $t^2=0$, so the same parity holds for $Q$. Its first entry reduces to 1 and is a cube over the unramified quadratic extension at two. This continues to hold for the unit scalings of those seeds and in the $32\mid n$ chart. At $p\mid n$ among $7,11,19$, first prescribe the eventual $Q$ to lift the boundary point $(1,0,-1)$. Here $B=76^2-112^2$ is a unit at all three primes. Its original surface invariant vanishes since the first entry reduces to 1. The residual quadratic has a simple integral short root and a long root of valuation $-v_p(g)$. Choose the other short mark as $R$ and the long mark as $P$. Subtracting the short root to reanchor leaves the long valuation unchanged. The second short mark is nonzero modulo $p$ because its value of $B$ is unchanged modulo $p$.

At the remaining odd primes $p\mid n$, $p\ge5$, use a split boundary line with a simple residual root and at least one marked point $Q_0=(x,y,z)$ for which
\[
  x+\omega y\in \mathbf F_p^\times\cdot
       \big((\mathbf F_p[\omega])^\times\big)^3 .
\]
This condition kills the local corestricted cube symbol for any valuation of $n$. Hensel first lifts the boundary point to $F=n$, and then its simple residual root. Mark the lifting of $Q_0$ as $Q$, reanchoring the integral chord at either other mark. All three endpoint reductions are nonzero since the direction is outside the Fermat boundary. The next section verifies existence of the stated residue choice at every such prime. [Kernel-checked rows, covering all 109 required residue characteristics](TranslatedChordBrauer.lean)

Finally $Q$ is long at 3 and its invariant there vanishes by the depth-two calculation. The short mark $R$ at 3 can attain every invariant independently on the specified hard target. To see this write $n=3r d^3$ with $d\in\mathbf Z_3^\times$ and $r\in\{1,2,4\}$, absorbing signs into $d$. In each row of the following table the listed trial marks have level in the same cubic class as $3r$ in $\mathbf Q_3^\times$; scale by a unit cube root to hit the target exactly. They all have $B(R)$ a unit at three. The simple short root supplies $P$. The last three entries are the resulting terminal invariant multiples of $1/3$ in one consistent symbol convention.

| $r$ | Three trial marks for $R$ | Invariant indices |
|---|---|---|
| 1 | $(-1,-1,-1),(-4,-1,2),(-4,2,-1)$ | $0,2,1$ |
| 2 | $(-1,2,-1),(-1,-1,2),(-2,1,1)$ | $0,1,2$ |
| 4 | $(-2,1,-2),(-2,-2,1),(-1,2,2)$ | $0,2,1$ |

Here is an independent way to compute the last column without a formula for the wild Hilbert symbol. Take the first two coordinates $a,b$ of the displayed integer point and divide by their gcd, a rational scalar. Compute the cubic symbol for $(a+b\omega,3r)$ globally and subtract its tame contributions away from three. The possible norms $a^2-ab+b^2$ are $1,7,13$. At 2 use the exponent $v_2(r)$ times the character of $a+b\omega$ in $\mathbf F_4^\times$. At a prime $l=7,13$ dividing this norm, only the prime with $\omega\equiv-a/b\bmod l$ contributes. Its tame residue is $(3r)^{-v_l(a^2-ab+b^2)}$ modulo $l$, evaluated by the exponent $(l-1)/3$. These computations give the three sets in the table. Unit scaling by $d$ has zero local effect on the corestricted symbol. Therefore choose $R$ at three to cancel the sum of its invariants elsewhere. The local three-term identity now cancels the remaining global sum at $P$.

For $n\equiv\pm2\bmod9$ the proof is the same, using the level $-2$ and trial marks $(-1,0,-1),(-1,-1,0),(0,-1,-1)$ with invariant indices $0,1,2$. Their $B$ values are all units modulo 3. [Checked tame symbol equations](TranslatedChordFlexBrauer.lean)

## A zero-character boundary mark at every good dividing prime

For the finite range $5\le p\le625$, $p\nmid g$, the certificate supplies a primitive $(x,y,z)$, a simple root $h$, and projective cube data $x+y\omega=s(u+v\omega)^3$ with $s$ and the quadratic norm of $u+v\omega$ nonzero modulo $p$. This works in the inert field and in the split algebra, so it verifies the actual required character, including at 13.

For $p>625$ let $C$ be the smooth normalization of the ordered triple cover obtained by projecting the Fermat elliptic curve $E$ from $[V]$. It is geometrically connected of genus at most 4, and the map which selects the marked point $Q_0$ has degree two, as in [the fixed-direction proof](translated_chord_levels.md). On $E$ over $\mathbf F_p(\omega)$ the function $s_0=(x+\omega y)/(x+y)$ has divisor three times the difference of two distinct flexes. The difference is nonprincipal on $E$. Adjoining a cube root of $s_0$ gives a geometrically connected étale degree-three cover. It descends with constant deck group even for inert $p$: writing $w^3=s_0$, Frobenius on the quadratic field lifts by $w\mapsto[-z/(x+y)]/w$, since $s_0\overline{s_0}=(-z/(x+y))^3$. This involution commutes with $w\mapsto\omega w$ because it also conjugates $\omega$. A rational point on this cover away from the zero and polar loci gives a cube in the residue algebra; for a split prime the conjugate entry is simultaneously a cube by the norm relation. Pulling back to $C$ leaves it geometrically connected because the function field extension from $E$ to $C$ has degree two, coprime to three. The new cover is étale over the normalization, of genus at most 10.

Exclude the at most twelve geometric points of $C$ over the vanishing of the residual discriminant. Exclude at most six more lying above the three flexes with $z=0$, ensuring both numerator and denominator are units. There are at most 54 excluded points upstairs. Since $p+1-20\sqrt p>54$ for $p>625$, Hasse–Weil supplies a rational point outside them. This proves the required finite-field assertion for every remaining prime. All prescribed evaluations survive sufficiently close choices of the global ruling and primitive lattice vector since the original surface class extends over the smooth projective cubic. One can therefore make the exact unit Thue fiber in the earlier construction retain the same globally orthogonal adele for the three endpoint pullbacks.
