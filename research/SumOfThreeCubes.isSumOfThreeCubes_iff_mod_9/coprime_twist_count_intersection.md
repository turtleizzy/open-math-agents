# An integral point from counts on three represented cube dilates

Fix an admissible nonzero noncube $n$. There are distinct primes $p,q\equiv2\pmod3$ prime to $3n$ for which all three levels $p^3n$, $q^3n$, $(pq)^3n$ are known to have integral points. Choose $p,q$ using the theorem on prime denominators in a prescribed progression. Multiplication by $q$ carries the first integral point to the third level. This step uses the published prime-values theorem for binary cubics. [Prime-denominator supply](prime_progressions_uniform.md)

Write $N_k(B)$ for the number of ordered integral triples of sup norm at most $B$ with cube sum $k$. For every nonnegative integral $H$ the following lower bound holds:
$$
 N_n(H)\ \ge\ N_{p^3 n}(pH)+N_{q^3 n}(qH)-N_{(pq)^3n}(pqH).
$$
Divide by $p$, $q$, or $pq$ on the respective levels to view all three sets as rational points on the original surface in the same real box. The first two sets intersect in exactly the integral points because $p,q$ are coprime; their union lies in the third. The inequality holds for any two coprime positive integers. It also holds on any common subset of the rational points at level $n$, by intersection with that subset before counting. For distinct primes the difference of the three counts equals $N_n(H)$ minus the number of points of exact denominator $pq$ in the same box. This identifies the cancellation that a global estimate has to capture. The unrestricted finite inequality and its implication producing an integral triple are kernel-checked. [Finite sets and the positive margin](CoprimeTwistCountIntersection.lean)

Here the three **total** counts can suffice to prove integrality with no congruence restriction on a point of a dilated level. A single strictly positive right side suffices. As an example, for $n=1851$, $H=13$, $p=2$, $q=5$, the totals at the three dilated levels are $12,9,15$. The lower bound gives six ordered triples on the original level. The sorted triples in the three boxes are respectively
$$
 \begin{split}
 &(-17,16,25),(4,16,22),\\
 &(10,40,55),(13,13,61),\\
 &(-85,80,125),(20,80,110),(26,26,122).
 \end{split}
$$
Both single-prime levels thus have additional points of exact prime denominator. The common integral triple is $(2,8,11)$ up to permutation. Enumeration of sorted $a,b$ in each box and a test for the cube $k-a^3-b^3$ verifies the finite table.

## The numerical hypothesis needed on the three levels

For a fixed admissible $n$, put $r_l=2-l^{-2}$ for $l=p,q$. Suppose that on one common subset of the rational surface the three counts above, in order, are asymptotic to
$$
 c r_p W(H),\qquad c r_q W(H),\qquad c r_p r_q W(H)
$$
for the same $c>0$ and some $W(H)\to\infty$. Then on the original level
$$
 \liminf_{H\to\infty}\frac{N_n(H)}{W(H)}
 \ \ge\ c\big(p^{-2}+q^{-2}-p^{-2}q^{-2}\big)>0 .
$$
Indeed $r_p+r_q-r_p r_q=1-(1-p^{-2})(1-q^{-2})$. One-sided lower bounds for the first two and an upper bound for the third with total error smaller than this gap suffice. The common $cW(H)$ can also be replaced by a positive function with prescribed relative ratios and unbounded limsup. Thus even an unrepresented target would force a failure of these three relative predictions on already represented levels. The sizes and residue patterns of the initial known witnesses do not enter the estimate.

To check the local factor, put $\sigma_l(k)=\lim_h l^{-2h}\#\{F=k\bmod l^h\}$. At an inert $l\nmid3n$, cubing permutes $\mathbb F_l$. Every fiber at level $n$ has $l^2$ points modulo $l$, all smooth, giving $\sigma_l(n)=1$. At level $l^3n$, exactly $l^2-1$ primitive points modulo $l$ lift smoothly and contribute $1-l^{-2}$. The imprimitive branch contributes $\sigma_l(n)=1$ by dividing each coordinate by $l$; at depth $h\ge4$ its count is $l^6$ times the depth $h-3$ count. Thus $\sigma_l(l^3n)=r_l$. At every other finite place multiplication by $l$ is invertible. Real homothety takes the first height box to the dilated one, and the logarithmic leading term is invariant under a fixed change of height by a scalar. [Kernel-checked inert prime-power counts](InertPrimeCancellation.lean)

Browning and Wilsch give a published prediction with $W(H)=\log H$ for all admissible noncube levels, explicitly including noncubefree levels in the statement of their Heuristic 5.2. Their count omits points on accumulating $\mathbb A^1$-curves. For the displayed inference one uses the same omitted locus on the common rational surface. In the polynomial parametrization convention, compatibility follows directly. A rational polynomial path through an integral point at a rational parameter $t_0$ becomes an integral polynomial path with that constant term after $t=t_0+Ls$ for a sufficiently divisible positive integer $L$. Homothety transports all such rational paths. Equivalently one may state the three numerical hypotheses for a fixed common mask without any convention on models. The product of local densities at all other places is identical for these three predictions. The conditional inference needs only their positive common normalization, and does not require a separate formula on the original level. Browning and Wilsch also discuss possible Brauer corrections: the points here all live on one rational surface and the chosen primes are away from $3n$. The arithmetic inference itself assumes the three indicated numerical ratios and makes no assumption about the actual closure of integral points in an adelic space. [Browning and Wilsch, (1.9), Lemma 5.1, Heuristic 5.2 and discussion](https://arxiv.org/pdf/2407.16315#page=27)

These local calculations do not prove the three global asymptotics. The finite inequality can certify an individual level when its right side is positive. Its logarithmic use remains conditional.

## One fixed prime and an averaged one-sided test

Define $R_d(H)=N_{d^3n}(dH)$. Keep one supplied inert prime $p$ fixed, and take $H$ large enough to contain its known rational point, so $R_p(H)>0$. For any finite nonnegative weights on integers $q$ coprime to $p$ of total mass one,
$$
 N_n(H)\ge R_p(H) - \mathbb E_q[R_{pq}(H)-R_q(H)].
$$
The weights and their support can change with $H$. If $n$ is unrepresented, **every** such normalized mean $\mathbb E_q[R_{pq}-R_q]/R_p$ is at least one. If it is below one at just one height, an actual integral representation exists. This observation also applies to counts with a common mask, provided $R_p(H)>0$ in that mask.

For inert prime $q\nmid3np$, the predicted relative increment from the three local factors is
$$
 \frac{r_p r_q-r_q}{r_p}\le\frac{2(1-p^{-2})}{2-p^{-2}}
       =1-\frac1{2p^2-1}.
$$
Thus there is a fixed positive tolerance independent of how large $q$ becomes. A one-sided estimate for this normalized *mean* with additive excess strictly less than $1/(2p^2-1)$ over the displayed upper value suffices. There is no need for an asymptotic for $R_p$ itself in this test. Applying three separate fixed-level predictions is one sufficient input. Their nonuniform statements do not by themselves imply an estimate uniform for a moving support.

## How often the finite test passes unconditionally

Write $F(s)=s_1^3+s_2^3+s_3^3$, and let $E_d(n,H)$ count rational points of **exact** common denominator $d$ in the box of height $H$. The numerator after clearing $d$ is unrestricted apart from its gcd with $d$ being one. Set $H=\lfloor(X/3)^{1/3}\rfloor$ and restrict $n$ to the window
$$
 I_H=(2H^3,5H^3/2]\subset (X/2,X]
$$
for large $X$. A point in $[-H,H]^3$ on a level in this window has all coordinates positive.

**Three unrestricted totals.** Fix distinct primes $p,q\equiv2\pmod3$ and an arithmetic progression $a\bmod M$ with $(M,pq)=1$ admitting a triple modulo $M$. For $\gg_{M,p,q,\epsilon}X^{5/6-\epsilon}$ distinct levels in $I_H$ in that progression the unrestricted inequality $R_p+R_q>R_{pq}$ holds. In fact put $V=\operatorname{vol}\{s\in[-1,1]^3:2<F(s)\le 5/2\}$ and $c_M=V\#\{F=a\pmod M\}/M^3>0$. Lattice counting in this fixed bounded region with piecewise smooth boundary gives $\sum_n N_n(H)=c_MH^3+O_M(H^2)$ over the indicated levels. For exact denominator $pq$ the numerator box is dilated by $pq$ and the residue condition at $M$ is transported by multiplication by $pq$. At $l=p,q$ the primitive zero fiber has $l^2-1$ rows modulo $l$ because cubing is bijective. Every row is smooth and has $l^4$ lifts to the zero fiber modulo $l^3$. Multiplying this local density by the archimedean dilation $l^3$ gives $1-l^{-2}$. The Chinese remainder theorem now gives
$$
 \sum_n(N_n-E_{pq})=c_M\big[1-(1-p^{-2})(1-q^{-2})\big]H^3+O_{M,p,q}(H^2).
$$
By orthogonality and interpolation of Hua's fourth and eighth moment bounds for the cubic Weyl sum, $\sum_{n\in I_H}N_n^2\ll_\epsilon H^{7/2+\epsilon}$. On the levels with positive difference, that difference is at most $N_n$. Cauchy–Schwarz gives the claimed number of levels.

**Two fixed primes and squarefree levels.** Take $p=2$, $q=5$, $a_0\in\{3,6\}$, and restrict to $n\equiv a_0\pmod9$, $n\equiv1\pmod {10}$. There exists a common finite mask for which $R_2+R_5>R_{10}$ on $\gg X^{1-0.24871567/3}$ distinct **squarefree** levels in $I_H$ in each of these two progressions. Each strict inequality certifies an individual integral triple with positive coordinates. The input is Wooley's mixed sixth moment, originally used to bound the number of values represented by three positive cubes. [Wooley, Theorem 1.2](https://arxiv.org/pdf/1502.01944#page=2)

Choose a constant $0<\eta<1$ small enough for that theorem and set $Y=H^\eta$. Require each rational coordinate to belong to $(0.90H,0.94H]$, and the reduced numerators of the second and third coordinates to have all prime factors at most $Y$. This box lies on levels in $I_H$. On each of the four integer models $d=1,2,5,10$ the mask is the same as requiring integer numerators $d x_i\in(0.90dH,0.94dH]$ with the last two $Y$-smooth, since $2,5\le Y$ for large $H$. Let $A_n$ be the integral count with this mask, and $B_n$ its exact-denominator-ten count. The tested difference is $A_n-B_n$.

For fixed $0<b<c$ and fixed modulus $L$, the count of $Y$-smooth positive integers in $(bH,cH]$ in each residue class modulo $L$ is $(c-b)\rho(1/\eta)H/L+o(H)$, where $\rho$ is Dickman's function and $\rho(1/\eta)>0$. For the total count this is the fixed-power smooth-number asymptotic, using continuity of $\rho$ to allow the constant multiples of $H$. For distribution among residues, apply finite inclusion-exclusion on products $e\le cH$ of distinct primes exceeding $Y$. For large $H$ each $e$ is coprime to $L$. The discrepancy of its multiples in any one fixed residue from $1/L$ times the total is $O(1)$. There are $O_{c,\eta}(H/\log H)$ such products. Indeed each has $O_\eta(1)$ prime factors. After fixing all but one prime with product $t$, the last has $O_{c,\eta}(H/(t\log H))$ possibilities by Chebyshev when $cH/t\ge Y$. The sum of the reciprocals of the possible $t$ is bounded in terms of $c,\eta$, by Mertens' bound on $\sum_{Y<l\le cH}1/l$ and the bounded number of factors. This also proves the assertion for nonunit residue classes. [Hildebrand, smooth-number asymptotic](https://www.sciencedirect.com/science/article/pii/0022314X86900132)

For fixed $K\ge5$, impose the finite sieve $l^2\nmid n$ for primes $l\le K$. Counting the product of three independent coordinate sets in each permitted residue row gives
$$
 \sum_{n\text{ passing the finite sieve}} A_n\sim c_K H^3,
 \qquad
 \sum_{n\text{ passing the finite sieve}} B_n\sim (1-2^{-2})(1-5^{-2})c_K H^3 .
$$
The conditions on $n$ already exclude the squares of $2,3,5$. At $3$ the permitted modulus-nine rows exist by taking all three cubes $1$, or all three $-1$, as appropriate. At $l=2,5$ the integral rows with $n\equiv1\pmod l$ have density $1/l$. For the exact-denominator-ten count one needs $F(10x)\equiv10^3\pmod {l^4}$, with $10x$ primitive modulo $l$. Each of the $l^2-1$ nonzero rows on $F=0\pmod l$ has $l^6$ lifts to this prescribed right side. Including the real factor $l^3$ gives $(1-l^{-2})/l$. At every other sieve place the transformation $x\mapsto10x$ preserves the corresponding density. For $l>5$, there are at most $3l^2$ rows with $F=0\pmod l$, by fixing two coordinates. The nonzero rows each have $l^2$ lifts to $F=0\pmod {l^2}$, and the zero row has $l^3$ such lifts. Therefore the excluded density is $O(l^{-2})$. Every individual factor of the retained product is positive, as witnessed by a coordinate unit vector. This proves $\inf_{K\ge5}c_K>0$.

It suffices to remove the remaining squareful levels from the positive count $A_n$, since $B_n\ge0$. For $K<l\le H^{1/3}$ the $O(l^4)$ zero rows modulo $l^2$ give $O(l^4(1+H/l^2)^3)=O(H^3/l^2)$ triples even without the smoothness mask. Their union costs $O(H^3/K)$. The number of levels divisible by some $l^2$ with $l>H^{1/3}$ is $O(H^3\sum_{k>H^{1/3}}k^{-2})=O(H^{8/3})$. Orthogonality and Wooley's theorem give $\sum A_n^2\ll H^{3+\delta}$ for $\delta=0.24871567$. The shorter intervals only remove solutions to the associated equal-sums equation. Cauchy–Schwarz bounds the cost of these large squares by $O(H^{(8/3+3+\delta)/2})=o(H^3)$. Taking $K$ sufficiently large and then $H$ large proves
$$
 \sum_{n\ \mathrm{squarefree}}(A_n-B_n)\gg H^3.
$$
A second application of Cauchy–Schwarz on the positive terms yields $\gg H^{3-\delta}$ distinct successful squarefree levels. All sums in this proof retain the two target progression conditions.

The three **unrestricted** totals at $p=2,q=5$ also pass on $\gg_\epsilon X^{5/6-\epsilon}$ squarefree levels in each of these progressions. Use the full region of volume $V$ and the same finite sieve. To compensate for the larger unmasked sixth moment, cut the square tail at $l=H^{3/4}$. A primitive row modulo $l>5$ has a unit coordinate. After fixing the other two integer coordinates, there are at most three possible residues for this unit coordinate modulo $l^2$, by simple-root lifting. With the rows divisible throughout by $l$ also included, the bound for a single prime is $O(H^2(1+H/l^2)+(1+H/l)^3)$. For $K<l\le H^{3/4}$ this sums to $O(H^3/K+H^{11/4})$. The remaining squares divide only $O(H^{9/4})$ possible targets, so their unrestricted positive-side weight is $O_\epsilon(H^{23/8+\epsilon})$ by the classical sixth moment. The surviving mean is $\gg H^3$.

**Unrestricted totals at the same exponent.** There also exists one fixed squarefree $D>1$ such that **only unrestricted dilated-level counts** give individual certificates on $\gg X^{1-\delta/3}$ squarefree levels in each of the two progressions. This version uses more dilates. Choose an even number of distinct primes in $D$, all coprime to $90$. For any $n$ the finite inclusion-exclusion identity reads
$$
 N_n(H)-E_D(n,H)=-\sum_{d\mid D,\ d>1}\mu(D/d)R_d(H).
$$
Indeed $R_d=\sum_{e\mid d}E_e$ by exact denominator, and $\mu(D)=1$ cancels the integral-level coefficient. The right side involves only levels $d^3 n$ with $d>1$.

For a good prime $l>5$ let $a_l=l+1-\#E(\mathbb F_l)$ for the projective Fermat cubic $E:F=0$. The affine primitive zero fiber has $(l-1)\#E(\mathbb F_l)$ rows. Thus for fixed $D$ and all levels in $I_H$ in either progression, with the squarefree restriction dropped,
$$
 \sum_n E_D(n,H)\sim c_{90} H^3\prod_{l\mid D}\alpha_l,\qquad
 \alpha_l=\frac{(l-1)\#E(\mathbb F_l)}{l^2}
          =1-l^{-2}-(1-l^{-1})a_l/l.
$$
Here $c_{90}$ is the positive unrestricted volume and residue factor from the first part for the chosen progression. Smooth lifting modulo $l^3$, lattice counting, and the Chinese remainder theorem give the formula, with no uniformity in $D$ needed. Complex multiplication provides positive natural density among the primes for $a_l\ge\sqrt l$, since the corresponding trace interval has positive measure on split primes. Their reciprocal square roots have divergent sum. Consequently the displayed product can be made arbitrarily small, still using an even number of primes. [CM trace distribution on the Fermat cubic](split_ruling_height_barriers.md)

The squarefree first moment $\sum A_n\gg H^3$ proved above is independent of $D$. Choose the product small enough for both progressions to obtain $\sum_{n\ \mathrm{squarefree}}(A_n-E_D)\gg H^3$. The mask is needed only on the positive side of this proof. Wherever $A_n>E_D$, one has $N_n>E_D$, so the displayed test in unrestricted totals is strictly positive. Its successful set contains $\gg H^{3-\delta}$ levels by the same mixed sixth moment. The choice of $D$ can depend on fixed density constants and stays fixed as $X$ grows.

These frequency estimates are paper deductions. The Lean file above checks the unrestricted two-dilate inequality and the extraction of an individual integral representation from a positive difference. The finite tests can be evaluated for a prescribed $n$, while the frequency arguments leave the success of that test at any separately prescribed unrepresented level open.
