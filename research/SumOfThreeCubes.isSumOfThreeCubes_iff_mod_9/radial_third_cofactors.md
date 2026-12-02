# Global radial thirds and their origin poles

Fix a nonzero target $n$ and choose the pair $x,y$. On its radial flex plane $Jz=I(x+y)$ write $S=x+y$ and $W=x-y$. All formulas refer to the group with origin $[1:-1:0:0]$. If the point and its triple are affine, put
$$
 d=n-SW^2,\qquad r=d/n,\qquad D(r)=1+3r-r^3 .
$$
The exact tripling formulas, up to swapping the two output coordinates, are
$$
 S_3=U S,\quad z_3=U z,\quad W_3=V W,\qquad
 U={3r^2\over D(r)},\quad
 V={(2r+1)(r^3+6r+2)\over3rD(r)}.
$$
In particular a rational third is an effective *global* test at fixed target and given point. On the short model $Y^2=X^3+B$ with old point $(X_0,Y_0)$, the candidate abscissas $X$ are the rational roots of
$$
 X^9-96BX^6+48B^2X^3+64B^3
     -9X_0X^2(X^3+4B)^2=0 .
$$
Exclude $X(X^3+4B)=0$. When $Y_0\ne0$, each surviving root gives a rational third up to sign. Over an algebraic closure choose the ordinate so the triple is the old point. A conjugate with the same abscissa is either this point or its negative, and the negative triples to the opposite of the old point. Thus the chosen point is rational. At a prime-denominator source from the nonzero boundary construction, $X_0$ is integral: $g=\gcd(a+b,c)$ divides $np^3=a^3+b^3+c^3$ and is prime to $p$, so $g\mid n$. Every candidate abscissa is consequently an integer divisor of $64B^3$.

For an explicit inverse let $t=B/X^3$ and $F=1-96t+48t^2+64t^3$. The equation becomes $B/X_0^3=t[9(1+4t)^2/F]^3$. The ordinate follows from
$$
 F^3+729t(1+4t)^6=(1+t)(1-8t)^2(64t^3+48t^2+228t+1)^2.
$$
Applying the two chord slopes gives the numerator and denominator of the degree-nine equation. Substituting $t=-((x+y)^3+4z^3)/(4n)=-(1+3r)/4$ gives $U,V$ above. The sign of $V$ is fixed by the formal parameter at the origin, where $t$ tends to zero and $V$ tends to $1/3$. Interchanging $x,y$ changes only that sign. [Checked chord and parameter identities](RadialThirdParameter.lean)

## A uniform finite integral test

Suppose $H=(x,y,z)$ is integral and $[3]H$ has denominator $p^e Q$, with $p$ prime, $p\nmid Q$, reducing at $p$ to a boundary point different from $O$. In particular at least one of $S_3,z_3$ is nonintegral at $p$ if the reduction is different from $O$. Write $r=a/b$ in lowest terms, $b>0$, $d=ga$, $n=gb$ with $g$ signed. Then
$$
 a\mid 2QW,\qquad a^2\mid4Q^2g,\qquad d^2\mid4Q^2 n^3.
$$
For the first assertion, $D=b^3+3ab^2-a^3$ is coprime to $a$ and $b$. If $p\mid a$ then $U=3a^2b/D$ is integral at $p$, contrary to the output reduction. The formula for $V$ gives
$$
 a\mid p^e Q W(2a+b)(a^3+6ab^2+2b^3).
$$
Reducing the right side modulo $a$ and cancelling $p^e b^4$ gives $a\mid2QW$. Now $SW^2=g(b-a)$ and $a$ is coprime to $b-a$. Squaring the divisibility proves the rest. If only $QH$ is required to be integral, apply the single-pole result to $QH$, with target $Q^3n$ and distinguished prime $p$. [Checked arithmetic divisor bound](RadialThirdDivisor.lean)

For each fixed $n,Q$ this is a finite, effective test of every possible integral third of this kind, across all choices of plane. Enumerate nonzero signed $d$ with $d^2\mid4Q^2 n^3$, then the nonzero squares $W^2\mid n-d$, and set $S=(n-d)/W^2$. Check that $S,W$ have the same parity and that $(n+3d-S^3)/4$ is an integral cube $z^3$. The two coordinates are $(S+W)/2,(S-W)/2$. Apply the tripling formula to inspect the actual denominator. The cases $W=0$ give two-torsion with integral triple, and $S=0$ gives a cube target and does not define a nondegenerate flex radial plane. The case $d=0$ gives tripling to the boundary. Thus none is a missing single nonidentity-boundary pole. For rational thirds of denominator dividing $Q$ repeat the single-pole test at $Q^3n$. The exact enumerator returns just the $p=163$ transfer at $n=42,Q=2$ up to swapping $x,y$, just $683$ at $n=44,Q=2$, and no prime at $n=594705214639,Q=1$. It takes a nonzero target and a positive cofactor as inputs. [Finite search](radial_third_search.py)

For prime targets $\ell>7$ and $Q=1$ this leaves only $d\in\{1,-1,2,-2\}$. Indeed $d^2\mid4\ell^3$ implies $d=e$ or $d=\ell e$ with $e$ in that list. In the second case $SW^2=(1-e)\ell$. If $e=1$ this is the degenerate case just discussed. Otherwise $\ell\nmid W$ and $\ell\mid S$. Then $S^3+4z^3=(1+3e)\ell$ gives $\ell\mid z$ and hence $\ell^2\mid1+3e$, impossible.

There are infinitely many admissible primes where every candidate fails. Choose
$$
 \ell\equiv 5378773663\pmod {36832902561}.
$$
This is a reduced progression with $\ell\equiv1\bmod9$. In the order $d=1,-1,2,-2$ take $q=7,13,19,37$. Then $\ell+3d\equiv q\bmod q^2$, and $4$ has respective $(q-1)/3$ powers $2,9,11,10$ modulo these primes. Hence $S^3+4z^3=\ell+3d$ would imply $q\mid S,z$ and contradict valuation one. Dirichlet supplies arbitrarily large primes in the progression. Lean proves that these prime targets are admissible and that the necessary integer equations have no solution, using Mathlib’s Dirichlet theorem directly. [Prime candidate exclusion](RadialThirdPrimeProgression.lean) · [Infinite progression in Lean](RadialThirdDirichlet.lean) For all these fixed targets the distinct p-adic thirds at infinitely many sole denominator primes still exist as described in [the fixed-target local result](radial_smooth_descent.md).

The obstruction persists at **each prescribed** cofactor $Q$. Scale to $Q^3\ell$ and write $d'$ for the scaled integer. For primes $\ell$ sufficiently large in terms of $Q$, $d'^2\mid4Q^9\ell^3$ gives either $d'=e$ or $d'=\ell e$ with $e\mid 2Q^5$. In the latter case $S'W'^2=\ell(Q^3-e)$. If $Q^3=e$ this is degenerate. Otherwise $\ell\nmid W'$, $\ell\mid S'$ and $\ell^2\mid Q^3+3e$ by the same argument. Its only remaining possibility is $Q^3+3e=0$, in which case $S'^3=-4z'^3$ forces $S'=0$, also degenerate. For every signed nonzero divisor $e$ of $2Q^5$, select a different prime $q\nmid6Qe$ where $4$ is a noncube. Such primes exist by Chebotarev, taking the three-cycle conjugacy class in the splitting field of $X^3-4$. Prescribe $Q^3\ell+3e\equiv q\bmod q^2$ and $\ell\equiv1\bmod9$. CRT and Dirichlet give the required infinite progression of prime targets. This proof allows the cofactor to contain three. Assign distinct primes to each of the finitely many pairs $(Q,e)$ to exclude an entire prescribed finite menu of cofactors in one reduced progression. In particular no bounded cofactor, or squarefree cofactor supported on a fixed finite prime set, works uniformly by radial tripling.

## Exact squarefree transfer on infinitely many target cube classes

The fixed ratio $r=1/7$ gives $U=7/163$, $V=981/163$. Take integral $S,W,z$ with
$$
 3(S^3+4z^3)=5SW^2,\qquad
 n=7SW^2/6.
$$
The old point $H=((S+W)/2,(S-W)/2,z)$ has cube sum $n$. Its radial triple is
$$
 [3]H=\left({7S+981W\over326},{7S-981W\over326},{7z\over163}\right).
$$
At $(S,W,z)=(4,-3,-1)$ these points are $(1,7,-2)/2$ and $(-2915,2971,-14)/326$ on target $42$. The latter reduces to $O$ at two and to a different boundary point at $163$. The exact third therefore cancels the largest prime while retaining the other denominator prime: the integral output at $2^3\cdot42$ is $(1,7,-2)$.

There are infinitely many target cube classes with this exact transfer. The projective curve is birational to $Y^2=X^3+54000$ by $X=60z/S,\ Y=300W/S$. The displayed seed gives $G=(-15,-225)$. Its double has abscissa $129/4$, hence $G$ is nontorsion by Nagell–Lutz. Take infinitely many integer multiples tending to $G$ in the product of the compact groups at $2,3,163$. Such multiples exist since some positive multiple belongs to any prescribed open subgroup. In primitive homogeneous coordinates they retain $2\mid S,\ 2\nmid W,\ 3\mid W$ and $163\nmid SW$. The target is integral, the old denominator is exactly $2$, and the two poles of the triple are exactly $2$ and $163$ with the same reductions as the seed. A global sign of a primitive coordinate tuple does not affect these conditions. Also $n/S^3=(7/6)(W/S)^2$. Fixing the cube class of $n$ fixes the class of $W/S$ since squaring is injective on cube classes. Writing $W/S=c u^3$ leaves $5c^2 u^6=3+12(z/S)^3$. This is a degree-three cover of the $u$-line with six distinct finite branch points, all of index three, and is unramified at infinity. Its smooth projective model has genus four, hence finitely many rational points by Faltings. Consequently the exhibited rational points span infinitely many target cube classes. The scaled cube identities, local primitivity, actual example and source curve are verified in [RadialSquarefreeTransfer.lean](RadialSquarefreeTransfer.lean). Both Nagell–Lutz and Faltings are external here. [Silverman, VIII.7](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf) · [Faltings, Satz 7](https://math.uchicago.edu/~drinfeld/Deligne%27s_conjecture_Manin_conf/Faltings_argument/Faltings.pdf#page=17)

Removing the residual factor two requires leaving this radial plane for the above primitive tuples. Indeed any integral point on it would have pair sum $uS$ and pair difference $vW$ for $u,v\in\mathbb Q_2$. Since $W$ is odd and its new pair difference integral, $v$ is integral. The fixed target then requires $5u^3+9uv^2=14$. A negative valuation of $u$ would make its cubic term strictly dominant and nonintegral. Hence $u$ is integral, so the new pair sum $uS$ is even. Its difference $vW$ must be even as well. If $v$ is even then an odd $u$ makes the left side odd, whereas an even $u$ makes it divisible by eight. Neither gives $14$.

## A squarefree two-step descent reaching denominator one

A different direction curve gives a complete two-step descent for infinitely many target cube classes:
$$
 5(S^3+4z^3)=S W^2,\qquad r=-1/4,\qquad n=4SW^2/5 .
$$
For primitive integral $(S,W,z)$ in the projective congruence classes of $(1,-5,1)$ at $2,3,5,17,31,53,109$, put $K=((S+W)/2,(S-W)/2,z)$. It is integral. The duplication formula gives scalings of $S,W$ by
$$
 U_2=(1-r)/(1+2r)=5/2,\qquad
 V_2=(r^2+4r+1)/((r-1)(2r+1))=-1/10 .
$$
These follow from the usual tangent slope $3X^2/(2Y)$ on the short model. After doubling the ratio is $r_2=1-(1-r)U_2 V_2^2=31/32$. Applying the tripling formula at $r_2$ gives total scalings $U_6=230640/98209$, $V_6=-13432177/45667185$. In every step the third coordinate scales with the pair sum. At the seed the three successive points are
$$
 K=(-2,3,1),\qquad [2]K=(3,2,5)/2,\qquad
 [6]K=(34881697,8017343,42899040)/18266874 .
$$
Here $18266874=2\cdot3\cdot17\cdot31\cdot53\cdot109$ is squarefree; the largest prime $109$ is a nonidentity boundary pole. Since the three maps are given by fixed rational linear expressions in $(S,W,z)$ on this direction curve, primitivity at the finitely many denominator primes and the exact reduced denominators persist in sufficiently small projective congruence neighborhoods of the seed. The only primes in the fixed scalar denominators are those listed in the congruence conditions. In particular the successive rational third and half eliminate all poles on the exact original target.

The direction curve is $Y^2=X^3+2000$ by $X=20z/S$, $Y=20W/S$. The seed gives $(20,-100)$, whose third has abscissa $-95/9$, hence is nontorsion. Its multiples meeting the stated local conditions give infinitely many admissible targets modulo cubes by the preceding genus-four argument, now using $W^2/S^2=5+20(z/S)^3$. [Kernel-checked sextuple scalings, source equation, discriminating denominator data and seed](RadialSquarefreeTransfer.lean)

One limit on combining such constant-ratio families is visible before doing any elliptic division. Each rational representation with $r$ fixed satisfies
$$
 S^3+4z^3=(1+3r)n .
$$
At any prime $q>3$ where $4$ is a noncube this binary form has valuation divisible by three, by dividing out the lesser of the two input valuations. For any finite list of nondegenerate rational ratios take such a $q$ outside all the numerator and denominator supports of $1+3r$. Admissible integer targets $n$ with $v_q(n)=1$ then have no rational representative in any of the listed ratios. The exceptional ratio $r=-1/3$ would imply $S^3=-4z^3$ and is unavailable on a nondegenerate radial plane.

## Adaptive cofactors for every fixed target

For any fixed admissible $n\ne0$, use the uniform prime-denominator theorem, with its stated Heath-Brown–Moroz input, to obtain a rational point $H_0$ of exact prime denominator $r>3$ with $r\equiv2\bmod3$ and $r\nmid n$. Choose the radial plane as in [the fixed-target local theorem](radial_smooth_descent.md), so $H_0$ reduces to nonzero boundary three-torsion at this good prime. This point has infinite order. Otherwise $[3]H_0$ would be torsion in the formal group over $\mathbb Q_r$, which is torsion-free. The point $H_0$ would then be the unique three-torsion lift of its reduction. That lift is a boundary point with $X=0$, in contradiction to affineness.

Set $P_j=[3^j]H_0$ for $j\ge1$. The points are distinct. They have denominator divisible by $r$ from reduction to $O$; the original depth persists because $3$ is an $r$-adic unit and translation at the nonzero flex has the same simple-pole depth. The set of primes at which some $P_j$ has a nonzero boundary pole is unbounded even after discarding the finitely many primes dividing $6nJ(J^3+4I^3)$. In fact if $u=1/X(P_j)$ were always integral outside a finite set, $v=Y(P_j)/X(P_j)^2$ would be as well, since $v^2=u+B u^4$. This smooth affine genus-one curve has only finitely many such points by Siegel. Away from the discarded primes a pole of $1/X$ gives precisely nonzero boundary reduction. Every immediate predecessor $[3^{j-1}]H_0$ is integral there, since tripling takes every boundary flex to $O$. [Siegel's finiteness theorem](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=290)

In particular the largest prime $p$ in the reduced denominator of $P_j$ becomes arbitrarily large along a subsequence. Write that denominator as $p^e Q$, with $p\nmid Q$. Once $p>r$, we have $r\mid Q$, so $QH_0$ is integral. The triple $QP_j$ has reduced denominator $p^e$ at the exact same target $Q^3n$, and $QH_0$ gives its genuine global cancellation by division on the rescaled plane. Every new nonzero boundary pole disappears as well on division all the way to $H_0$. This argument does not determine whether the globally largest prime is of that boundary type, does not force $e=1$ or squarefree $Q$, and does not remove the original factor $r$ to reach $n$.

## Prescribed split poles of exact exponent one at every fixed target

For every nonzero admissible $n$, there is a positive-density set of primes $p\equiv1\bmod9$ with the following property. Prescribe any finite list from this set. There are infinitely many rational $H$ of **prime** reduced denominator $q$ on the given target such that $[3]H$ has every prescribed $p$ as a nonidentity boundary pole of exact exponent one. It also has an origin pole of exact depth one at $q$. Thus one global third removes all the new poles and leaves exactly $q$. The other poles of $[3]H$ are unrestricted. Neither squarefreeness of its entire denominator nor the ordering of the prescribed primes relative to $q$ follows.

The residual prime $q$ can also be required to lie in any one prescribed reduced residue class $a\bmod M$. Choose the uniform tangent family for that class first and retain its parameter lattice in the CRT step below. The positive-density set of available distinguished primes may then depend on $n,M,a$.

Take one of the established binary tangent families supplying prime denominators for $n$, with primitive integral parameter pair and irreducible cubic denominator $g$. Its numerator cubics have no common geometric zero with $g$, since the irreducible denominator is coprime to at least one numerator. The boundary line of the tangent plane contains no rational Fermat flex by construction. The three conjugate parameter zeros of $g$ therefore have three distinct images. Each image's field of definition has degree dividing three, and a rational image would be a forbidden rational boundary point. No image satisfies $x+y=0$, since that would be the rational flex $O$. If one satisfied $x-y=0$, its three conjugates would make the boundary line equal to $x=y$. A tangent boundary line with rational squared coordinate coefficients cannot have normal proportional to $(1,-1,0)$. Thus $S$ and $W$ each have a simple pole at every zero of $g$. [Tangent denominator construction](prime_progressions_uniform.md)

In the affine parameter coordinate the ratio $r$ is $f/g^3$, with $\deg g=3$, $\deg f\le9$ and $(f,g)=1$. The polynomial
$$
 N=g^9+3fg^6-f^3
$$
has degree exactly $27$. If $\deg f=9$, the only possible leading cancellation would give a rational root of $1+3r-r^3$, which has none. Also $N$ is coprime to $g$. It has a simple geometric root. Indeed at a zero of multiplicity $e$ the derivative of $r$ has a zero of order $e-1$, since $1+3r-r^3$ is separable. Its numerator $L=f'g-3fg'$ has degree at most eleven and is nonzero because $r$ is nonconstant. If every $e\ge2$, then $N\mid L^2$, contradicting the degree bound. Choose an irreducible factor $b$ of multiplicity one in $N$. At its roots $S,W$ are nonzero: otherwise $r=1$ and $1+3r-r^3=3$.

Let $K$ contain the splitting field of $b$ and the ninth roots of unity. Outside finitely many excluded primes every prime splitting completely in $K$ has a residue root of $b$ at which $g,S,W$ are units and $N$ has a simple zero. These primes form a positive-density set by Chebotarev. Infinitude alone also follows from Schur's theorem on prime divisors of nonconstant polynomial values, applied to the minimal polynomial of an integral primitive element for $K$: outside the finite discriminant and index primes a residue root gives a degree-one prime in this Galois field. At each prescribed $p$, fix the second homogeneous parameter to $1\bmod p^2$, and lift the first root modulo $p^2$ so $v_p(N)=1$. Exclude the factors of $6n$ and all initial moduli and resultants. Then $S_3$ has a pole of depth one because $U=3r^2/D(r)$, and $V$ has at most that pole depth. The nonzero residue of its pair sum detects nonidentity boundary reduction.

Impose these parameter classes by CRT together with the original lattice conditions. The tangent denominator is nonzero modulo every prescribed prime, so introducing these lattice classes creates no fixed prime divisor. At primes outside the enlarged modulus the lattice still surjects on parameter pairs. Heath-Brown and Moroz's translated binary-cubic prime-values theorem supplies infinitely many positive prime values $q$ of $g$ with the required parameters. They are reduced denominators by the same resultant argument as in the original family. All sufficiently large such $q$ are outside the common resultants of $g$ with the numerators of $S,W$. At such a $q$ both $S,W$ have valuation $-1$ and $v_q(r)=-3$. The leading terms give $v_q(U)=3$ and $V\equiv-2/3\bmod q$. Thus $S_3,z_3$ are integral and $W_3$ has valuation $-1$, the asserted origin pole of depth one. The positive-density input, the prime-values input and the geometric-to-arithmetic application are outside the Lean kernel. [Original prime-values theorem](https://ora.ox.ac.uk/objects/uuid%3Af9bbed32-c170-427e-b683-8fd72a426827/files/m98f5c889f0f41496bdbd5f3cfca2b711)

Both kinds of reduction occur on smooth radial planes. At a prescribed $p$, the ratio $z/S$ is integral, and
$$
 1+4(z/S)^3=n(1+3r)/S^3
$$
is a unit because $1+3r\equiv r^3\ne0\pmod p$. At $q$ the valuations of $1+3r$ and $S^3$ are both $-3$, which gives the same conclusion. These computations use $p,q\nmid6n$. The no-fixed-divisor hypothesis for the enlarged two-dimensional lattice is exactly the one quantified in [TranslatedPrimeValues](PrimeDenominatorClasses.lean). Lean checks the Wronskian identity and the simple-root deduction over a characteristic-zero splitting field from the cubic degree bounds, coprimality and degree $27$ for the norm. [Simple-root proof](RadialThirdSimplePole.lean)

An independent example uses target $20$, tangent center $(-2,3,1)$, and tangent directions $(u,v,-4u-9v)$. At $(u,v)=(-3,2)$ one obtains $H=(-148,177,-61)/47$. Direct addition on its short Weierstrass model gives $[3]H$ of squarefree common denominator
$$
 3\cdot41\cdot47\cdot613\cdot1511\cdot4813\cdot24606929377.
$$
The largest factor is $1\bmod9$, is a simple root prime for the norm at this parameter, and gives nonidentity boundary reduction. The factor $47$ gives an origin pole. The exact script checks the symbolic surface equation and the degree-$27$ squarefreeness for this tangent, tests each listed prime by trial division, and compares the two independent calculations of the tripled coordinates. [Reproduce the example](radial_staged_example.py)
