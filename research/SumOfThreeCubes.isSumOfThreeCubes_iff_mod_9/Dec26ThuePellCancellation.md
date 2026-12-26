# Keeping the same integer pair sum in split-prime cancellation

Let $p$ be a prime congruent to $1$ modulo $3$. Consider an old numerator pair $(c+X,c-X)$ and a new integer pair $(c+A,c-A)$. They have the same integer sum $2c$. The third coordinate after cancellation is also preserved. For $c\ne0$ the old pair represents $p^3$ times the new pair's cube sum precisely when
$$
 X^2=p^3 A^2+(p^3-1)c^2/3. \tag{1}
$$
This condition compares the integer sums of the two pairs before division of the old coordinates by $p$. At $c=9d$ the common target has the form $27m$, where
$$
 m=b^3+54d^3+2dA^2. \tag{2}
$$
An integer solution gives the two explicit triples
$$
 (9d+X,9d-X,3pb),\qquad (9d+A,9d-A,3b).
$$
When $p\nmid d$, the old rational triple has exact denominator $p$.

For example, take $p=97$, $d=33$, $X=228002$, $A=166$, $b=1$. The old numerator pair is $(228299,-227705)$, the new pair is $(463,131)$, and the core is $m=3759295\equiv4\pmod9$.

## Integral families

The conic (1) has a rational point for every split $p$. Write $p=u^2-uv+v^2$ and $(u+v\omega)^3=H+J\omega$ in the Eisenstein integers. Then $L=2H-J$ satisfies $L^2+3J^2=4p^3$ and $J\ne0$ since $p^3$ is nonsquare. A seed is
$$
 c=3J,\qquad X=2p^3-L,\qquad A=2-L.
$$
For each Pell unit $t+r\sqrt{p^3}$ of norm one, the substitution
$$
 (X,A)\longmapsto (tX+p^3rA,\ rX+tA)
$$
fixes $c$. One can start with $X>0$, $A\ge0$, after changing signs, since the equation makes $X\ne0$ when $c\ne0$. Infinitely many Pell units are $1$ modulo any given integer. The positive transformed differences are unbounded. An integral seed that meets prescribed congruences therefore gives infinitely many such seeds at exactly the same integer pair sum. Turning these into a fixed target still requires (2).

## A fixed split prime works locally at every target

Fix any prime $p\equiv1\pmod{96}$, for instance $97$. For **every** integer $m$ equations (1) and (2), with $c=9d$, have simultaneous solutions in each $\mathbb Z_\ell$ and over the reals. At $\ell=p$ one can require $p\nmid d$. This is a local assertion about one fixed auxiliary surface at the prescribed $m$.

At two set $A=1$ when $m$ is odd or $4\mid m$, and $A=2$ when $m\equiv2\pmod4$. For odd $m$ take $d=0$ and take the odd cube root $b$ of $m$. For $4\mid m$ solve $27d^3+d=m/2$ with $d$ even and $b=0$. For $m\equiv2\pmod4$ solve $27d^3+4d=m/2$ with $d$ odd and $b=0$. Both equations have simple indicated roots modulo two. The right side of (1) divided by $A^2$ is $1$ modulo eight in all cases since $32\mid p-1$.

At three set $A=1$, $b=0$. Solve $54d^3+2d=m$ by the simple root modulo three. The right side of (1) is $1$ modulo three and hence a square unit. Real points are obtained from any $d,A>0$ by real square and cube roots.

Now let $\ell\ge5$ and use $c$ in place of $9d$. Suppose first that $\ell\equiv1\pmod3$ and $\ell\mid m$. Take $c=1,b=0$. Solve $2+6A^2=27m$ near $A^2=-1/3$ modulo $\ell$. Equation (1) then has a square-unit root $X$, including when $\ell=p$.

For the other cases choose a local conic slope $c=1$, $A=a$, $X=x$ with $x$ and $U=2(1+3a^2)/27$ units. When $\ell=p$, $3x^2=-1$ modulo $p$ and $a=0$ works. When $p^3\equiv1\pmod\ell$ the conic allows $x=a$, with at most two additional forbidden $a$ for $U$. Otherwise the smooth projective conic has $\ell+1$ points. Delete the at most two at $c=0$, two at $x=0$, and four over the roots of $1+3a^2=0$. For $\ell\equiv2\pmod3$ there are no roots in the last deletion, so this works already for $\ell=5$. For split $\ell\ge13$ the same count suffices. Simple lifting in $x$ gives the required slope.

Scaling the slope by $k$ reduces the target equation to $b^3+Uk^3=m$. At inert $\ell$ choose a nonzero $k$ with $m-Uk^3$ a unit and lift its cube root. At split $\ell\ge13$ with $\ell\nmid m$, the smooth diagonal cubic $b^3+Uk^3=mh^3$ has at least $\ell+1-2\sqrt\ell>6$ points by Hasse's bound. At most six have $kh=0$. An affine smooth point with $k$ a unit lifts, also at $\ell=p$.

At seven, if $p^3=1$ in the residue field choose $a=x=2$; if $p^3=-1$ choose $a=0,x=2$. In both cases $U\in\{2,-2\}$ modulo seven. The values $Uk^3+b^3$ at $k\ne0$ cover all six units. The point lifts in $k$ even if $b=0$. This finishes the remaining case.

## Prime cores in each reduced progression

In fact for **every** split prime $p$, every $M\ge1$ and $r$ coprime to $M$, there are infinitely many primes $m\equiv r\pmod M$ with actual primitive integral old and new triples of the displayed shape, $p\nmid d$. Here $m$ varies. One can choose a fixed $c_0=9d_0$, and infinitely many distinct rational Pell slopes at $c_0$, each of which produces infinitely many such prime cores after scaling the pair.

Choose local conic seeds at all odd primes dividing $3pM$. At $3$ choose $A=1$ and $d$ a unit, so that $B=54d^3+2dA^2$ equals $r$ modulo nine if $3\mid M$, or equals one modulo nine otherwise. This works since $54d^3+2d$ is a bijection on $\mathbb Z_3$. At the other odd primes choose unit $c$ and $B$ as in the preceding local argument. If $p=7$ the slope $a=0$, $x^2=-1/3$ gives $B=-2$ modulo seven. At two the eventual binary form represents every odd unit by its $b^3$ term with the other variable even; no unit condition on $B$ at two is needed. Choose an additional prime $q\equiv1\pmod{12p}$ avoiding the previous primes and $M$. Such a prime exists by Dirichlet's theorem. At $q$, choose $d=q$, $A=1$. The conic has a unit root in $X$ since $p$ is a square modulo $q$. This gives $v_q(B)=1$.

The smooth affine cone away from its vertex has weak approximation since its projective conic has a rational seed: rational projection parametrizes the conic and a free scaling parametrizes the cone on a dense open. The finitely many local open conditions above can therefore be realized simultaneously, also requiring $d>0$ over the reals. Clear denominators by an integer multiple of the common denominator congruent to one to the required precision at the named finite primes. This is possible because the three coordinates are integral there. In particular $d$ is integral and $p\nmid d$. Now $B>0$ and $v_q(B)=1$, so $B k^3+b^3$ is an irreducible binary cubic over $\mathbb Q$.

At each $\ell\mid M$ the preceding diagonal-cubic argument gives $B k^3+b^3=r$ locally, taking $k$ a unit if $\ell=p$. At three the quotient $r/B$ is $1$ modulo nine and hence a cube unit, if three divides $M$. If $p\nmid M$, impose $k=1,b=0$ modulo $p$ since $B$ is a $p$-unit. The Chinese remainder theorem puts $(k,b)$ in one translated lattice on which the form is $r$ modulo $M$ and $p\nmid k$. The form takes a unit value at every prime of the lattice modulus. At every other prime use $k=0,b=1$ modulo that prime. Thus there is no fixed prime divisor, and the translated binary-cubic prime-values theorem applies. If $3\nmid M$, add $k=1,b=0$ modulo three; if $3\mid M$, the choice of a unit cube root already gives $k$ a unit there. Each output prime is represented using $(d,A,X)=(k d_0,k A_0,k X_0)$. Discard $m=3,p$. Only three can divide all new coordinates, and only three or $p$ can divide all old coordinates, by their cube sums. Since $A_0,X_0,k$ are units at three and $2c_0k$ is a unit at $p$, both triples are primitive. Pell units preserving the local congruences and $v_q(B)=1$ give the additional slopes. [Heath-Brown and Moroz, Theorem 1](https://ora.ox.ac.uk/objects/uuid%3Af9bbed32-c170-427e-b683-8fd72a426827/files/m98f5c889f0f41496bdbd5f3cfca2b711)

At fixed nonzero $m$ the projective equations are a quadric and a cubic in five variables. Varying a Pell slope with $d$ fixed leaves the condition $b^3=m-54d^3-2dA^2$. This is an integral-point problem on a Mordell curve, with only finitely many integral points if $d(m-54d^3)\ne0$, by Siegel's theorem. The everywhere-local result and the supply of variable prime cores do not establish an integral solution on each prescribed fiber.

## The slope fibration has a section exactly at cube levels

Fix a split prime $p$ and a nonzero rational $m$. Let $K$ be the rational function field of the conic of slopes
$$
 3x^2=3p^3a^2+(p^3-1).
$$
There are $b,k\in K$, including the possibility $k=0$, satisfying
$$
                 b^3+2(1+3a^2)k^3=m                                  \tag{3}
$$
if and only if $m$ is a rational cube. The two scalars $k,b$ absorb the rational constants in (2). Thus even the choice of split prime cannot produce a section over the unaltered rational slope parameter at a noncube level.

Adjoin to $K$ a cube root $2t$ of $2(1+3a^2)$. The smooth projective curve $C$ with that function field is the biquadratic cover of the $t$-line
$$
 3a^2=4t^3-1,\qquad 3x^2=4p^3t^3-1 .
$$
The square classes of the two right sides are independent over $\overline{\mathbb Q}(t)$ by their distinct nonoverlapping simple zeros. The triple cover of the slope conic is also connected: at $a^2=-1/3$ the conic has $x^2=-1/3\ne0$, so the function being cubed has simple zeros. A solution of (3) gives the map $C\to E_m : u^3+v^3=m$ with $(u,v)=(b,2tk)$. If $k\ne0$ this map is nonconstant, since $2tk$ is changed by the triple covering group while $b,k$ are unchanged. If $k=0$, $b^3=m$ already forces $m$ to be a rational cube because the slope conic is geometrically integral.

The three index-two quotients of the biquadratic cover are the two elliptic curves displayed in the preceding equations and the genus-two curve
$$
            G_p : y^2=(4t^3-1)(4p^3t^3-1).
$$
The Jacobian of $C$ is rationally isogenous to the product of their Jacobians. Indeed, the three quadratic characters give disjoint eigenspaces of differentials, of dimensions $1,1,2$. The entire cover has genus four by Riemann–Hurwitz: the six distinct finite branch points and infinity each have geometric inertia order two. Each elliptic quotient is isomorphic to $E_1$ over $\mathbb Q$. On the first the map is $(u,v)=((1+a)/(2t),(1-a)/(2t))$, with inverse $t=1/(u+v)$, $a=(u-v)/(u+v)$. Use $pt$ and $x$ on the second.

Choose a prime $q>3$ dividing $p^2+p+1$. Such a prime exists since $p^2+p+1$ is odd, exceeds $3$, and $v_3(p^2+p+1)=1$. The standard double cover of the projective line defining $G_p$ is proper and flat over $\mathbb Z_q$; the leading coefficient is a unit. The geometric special fiber is the union of the two projective lines $y=\pm(4t^3-1)$, meeting transversely at the three simple zeros of $4t^3-1$. Their two points above infinity are distinct. This is a stable fiber, with dual graph consisting of two vertices and three edges. The Jacobian has toric rank two, which persists after finite extensions by stable base change. In particular no elliptic curve having potentially good reduction at $q$ can occur in the Jacobian's geometric isogeny decomposition: after finite extension such a factor would have toric rank zero and its complementary elliptic factor has toric rank at most one. Toric rank is additive on products and invariant under isogeny. [The dual graph and the toric rank of a Jacobian](https://ems.press/content/serial-article-files/52620?nt=1#page=19) · [The Néron ranks and isogeny, with the SGA reference](https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/blms.12952)

Now $E_m$ has $j=0$ and potentially good reduction. A nonconstant rationally defined map $C\to E_m$ supplies a nonzero rational homomorphism on Jacobians, whether or not $C$ has a rational point. The only possible contributions come from the first two factors, so $E_m$ is rationally isogenous to $E_1$. Their short coefficients are $-432m^2$ and $-432$. The rational CM-isogeny criterion for $j=0$ curves forces their ratio to be a rational sixth power or $-27$ times one. Positivity leaves only the first choice, forcing $m$ to be a rational cube. In the opposite direction take $b=\sqrt[3]m$, $k=0$. [Rational CM-isogeny argument](sylvester_pair_sum_isogeny_bound.md)

The boundary at $h=0$ on the projective fixed-level model has no rational points for prime $p$. Any such point with $c\ne0$ would give a rational point of $C$: its two images on $E_1$ must each be rational Fermat flexes. In affine $t$ coordinates this forces $t=1$ and $pt=1$ by Fermat's theorem at exponent three, an impossibility. More explicitly the boundary equation is $27b^3=-2(1+3a^2)c^3$, so the parameter above is $t=-3b/(2c)$. At $c=0$ we would have $b=0$ and $X^2=p^3A^2$, also impossible in projective rational coordinates. Isolated finite rational or integral specializations are compatible with the obstruction to a section.

### Every nontrivial positive ratio and the exact index

The same argument applies to *every* fixed rational ratio $\rho>0$, $\rho\ne1$, between actual pair sums. No primality hypothesis on $\rho$ is necessary. Indeed, if two rational pairs have the same nonzero cube sum, their sums have equal signs, since $x^3+y^3=(x+y)(x^2-xy+y^2)$. For ratio one their common sum and their cube sum determine the two entries up to interchange. For any different positive ratio, normalize each difference by its own pair sum. Equality of the two cube sums gives the conic $1+3x^2=\rho^3(1+3a^2)$ and equation (3) after a constant rescaling of $k$.

Write $\rho=u/v$ in lowest positive terms. The integer $u^2+uv+v^2$ is odd and exceeds three. If three divides it, then $u\equiv v\not\equiv0\pmod3$, and $(u-v)^2+3uv$ has valuation exactly one. Thus some $q>3$ divides $u^2+uv+v^2$ but not $uv$, giving $\rho^3\equiv1\pmod q$. The same stable genus-two fiber, elliptic quotients and isogeny obstruction apply with $p$ replaced by $\rho$, including when the slope conic lacks a rational point.

At any rational noncube $m$ the smooth projective generic fiber (3) therefore has **index three** over the function field of the slope conic. To include its points at infinity observe that $U^3+2(1+3a^2)V^3=0$ would force a rational cube in the function field even though the coefficient has a simple geometric zero. A plane section gives a rational divisor of degree three. A point over any finite extension of degree prime to three would produce, by pushforward and Bézout, a rational divisor of degree one. Genus-one Riemann–Roch then gives an effective divisor of degree one and hence a rational point, which was excluded above. Conversely adjoining $\sqrt[3]m$ produces a point of degree three, since the base is geometrically integral. This calculation excludes all finite base changes of degree prime to three at once, including towers of arbitrary double covers. It is an obstruction over the slope function field; it does not apply to an isolated rational slope.


## Verification

[Dec26ThuePellCancellation.lean](Dec26ThuePellCancellation.lean) checks the exact equivalence for a supplied pair, the two represented levels, the numerical example and the six-unit calculation at seven. Its predicate spells out the three integer witnesses and is definitionally the integer instance of the project predicate. [Dec26ThuePellOrbit.lean](Dec26ThuePellOrbit.lean) checks the existence of a seed for every split prime and arbitrarily large Pell differences at the same integer pair sum and congruences. The split-prime norm and Pell input use the elementary arguments from the earlier research modules with reduced imports. [Dec26ThueRatioPrime.lean](Dec26ThueRatioPrime.lean) checks the existence and residue properties of a prime greater than three at every nontrivial positive ratio. These modules pass Lean 4.33.1 with only `propext`, `Classical.choice`, and `Quot.sound`. The all-place lifting, prime specialization, stable reduction and index arguments above are on paper.
