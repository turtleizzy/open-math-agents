# A single progression of everywhere integrally soluble sum planes

For every integer $n\not\equiv\pm4\pmod9$ there is an effectively specified residue $s_0\bmod 1890$ such that for **every** integer $S\equiv s_0\pmod {1890}$ and **every** prime $p$ the equations
$$
 x+y+z=S,\qquad x^3+y^3+z^3=n
$$
have a solution over $\mathbb Z_p$. The modulus $1890=2\cdot5\cdot7\cdot27$ is independent of $n$. A real solution always exists, since on the line $x=y$ the remaining cubic has odd degree. For $9\mid n$, one may replace $27$ by $3$ in the modulus. The congruence $3\mid S$ is then both necessary and sufficient for solubility at 3.

## Every prime at least eleven

Fix $p\ge11$ and reduce $S,n$ modulo $p$. Set $K=(S^3-n)/3$. The three pair sums $A,B,C$ have sum $2S$ and product $K$. Conversely $x=S-A,y=S-B,z=S-C$ reconstruct the original coordinates. If $K=0$, the equation in $x,y$ is $(x+y)(S-x)(S-y)=0$. The three lines are distinct even at $S=0$, so take a point on one missing the other two. It lifts by simple Hensel.

For $K\ne0$ put $X=1/A$ and $Y=(B-C)/A$. Then
$$
 Y^2=f(X)=(1-2SX)^2-4KX^3.
$$
Conversely $A=1/X$ and $B,C=(2S-A\pm AY)/2$. These changes are inverse morphisms on the affine open $X\ne0$ (equivalently $ABC\ne0$). A smooth point there lifts.

If $f$ is squarefree, its smooth projective completion has one point at infinity and the two points $(0,\pm1)$. Hasse's bound gives more than three points for $p\ge11$. There is also an elementary proof requiring no bound for elliptic curves. If no $X\ne0$ works, then all $f(X)$ there are nonzero nonsquares, and with $m=(p-1)/2$,
$$
 f^m=(X^{p-1}-1)Q-1,\qquad \deg Q=m.
$$
Differentiate and multiply by $f$. Comparing terms of degree below $p-2$ gives $fQ'=mf'(Q+1)$, since both sides of this last identity have degrees at most $m+2<p-2$. At each simple root of $f$ the order $j$ of $Q+1$ must satisfy $j\equiv m\pmod p$, by comparing the lowest coefficients in the derivative identity, including the case $j=0$. Thus $j=m$, since $\deg Q<p$. Three different roots would give degree at least $3m$. The case $Q+1=0$ is impossible from the original equation at $X=0$.

If $f$ is singular, it cannot be a cube of a linear polynomial: comparing the $X,X^2$ coefficients with $(1-aX)^3$ would force $S=a=0$ and then $K=0$. Therefore $f=h(X-e)^2(X-r)$ with $h\ne0$, $e,r\in\mathbb F_p$ distinct. The parametrization $X=r+v^2/h$, $Y=v(X-e)$ excludes at most four $v$ from $X=0,e$. This yields a smooth affine point. The argument covers all residues of $n$ and $S$, including $p\mid n$. The exceptional characteristic-zero plane $S^3=n$ already gives $(S,0,0)$, and $S^3=9n$ gives $(S/3,S/3,S/3)$ because $3\mid S$.

## The four small primes

At 2 take $S\equiv n$. At 5 take $S\equiv0$ for every $n$. At 7 take $S\equiv1$ for every $n$. On each fiber there is a point for which $x^2-z^2$ or $y^2-z^2$ is nonzero in the residue field. These simultaneous assertions are finite kernel computations in [TotalSumLocalSeeds.lean](TotalSumLocalSeeds.lean). Simple Hensel in the corresponding coordinate preserves $S$.

At 3 choose $(a,b,c)$ with $a^3+b^3+c^3\equiv n\bmod729$ according to this table. The first column is $n\bmod9$, and $a$ lifts the indicated unit $r\bmod3$.

| $n\bmod9$ | $r$ | $b$ | $c$ |
|---|---:|---:|---:|
| 0 | 1 | −1 | 0 |
| 1 | −1 | 4 | 1 |
| 2 | 1 | 1 | 0 |
| 3 | 1 | 4 | 1 |
| 6 | −1 | −4 | −1 |
| 7 | −1 | −1 | 0 |
| 8 | 1 | −4 | −1 |

A unit congruent to $r\bmod9$, $r=\pm1$, has a cube root modulo 729. Explicitly write $a=r(1+3k)$ and solve $t=k+3k^2+3k^3\bmod81$ by iteration of $k\mapsto t-3k^2-3k^3$ beginning at $t$. Three iterations suffice. The Lean table checks all residues of $n\bmod729$.

Fix $S\equiv a+b+c\pmod{27}$ and write $c'=S-a-b$. Then $a^3+b^3+(c')^3\equiv n\pmod{81}$. If $c=0$, the integer $b^2-(c')^2$ is a unit at 3. Move $(b,c')$ to $(b+3t,c'-3t)$. The change in cube sum divided by 9 is $(b^2-(c')^2)t+3(b+c')t^2$, a surjective function on $\mathbb Z_3$ by simple Hensel. In the other cases $b=4c$ and $c=\pm1$. Put $j=(b-c')/3$; both $j$ and $b+c'$ are units. Moving to $(b+9t,c'-9t)$ gives, after division of the change by 81, $(b+c')jt+3(b+c')t^2$, again surjective. These are the two checked quadratic lifting lemmas.

If $9\mid n$, every $S\equiv0\bmod3$ works, including when $n$ is highly divisible by 3. Start with $(1,-1,S)$; its cube sum is $S^3\equiv n\pmod9$, and the mixed quadratic lift applies since $1-S^2\equiv1\pmod3$. Necessity follows from $x^3\equiv x\pmod3$. Thus this case admits the fixed first coordinate 1 over $\mathbb Z_3$. The Chinese remainder theorem combines these four prescriptions.

## Consequence for the unresolved signed sum

For nonzero $n$ choose any nonzero integer $\ell$ in the resulting residue class. Restrict the [spectral strip](total_sum_spectral_ranges.md) to squarefree $d\equiv1\pmod {1890}$ coprime to $6n$. The total sum $S=\ell d$ then lies in the specified progression, so *every* plane used by this count has integral local points everywhere. Its mod-$d$ congruence still has the same complete cubic sums. Both previously proved bounds survive restriction to this progression, since they bound the absolute sum over $d$ after grouping harmonics along each ray. The diagonal retains positive constant. For $M=1890$ and the previous $g$, harmonic summation in a reduced class gives
$$
 C_M=\frac{p_0}{M}\prod_{p\nmid M}(1-1/p)(1+g(p)/p)>0.
$$
Indeed writing $g=1*f$, terms with $a\mid d$ and $(a,M)=1$ contribute $f(a)/a$ times the harmonic series in the single class $a^{-1}\bmod M$. Its leading coefficient is $1/M$ and the remainder stays bounded after convolution since $\sum |f(a)|\log(2a)/a<\infty$.

Consequently a negative signed term of size $-C_M\log B$ on this family could no longer be explained by one plane having no $\mathbb Z_p$ point for some $p$. The count still requires a single common integral point in the chosen real sector. Local existence for each individual plane does not control the phases of the remaining high frequencies, or imply a prescribed global Brauer class vanishes.
