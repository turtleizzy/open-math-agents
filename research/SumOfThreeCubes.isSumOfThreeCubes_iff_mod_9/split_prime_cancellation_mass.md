# The proportion of triples divisible by a split prime

Let $p\equiv1\bmod3$ be prime, $F(x,y,z)=x^3+y^3+z^3$, $n\in\mathbb Z$, and $h\ge4$. At least one third of all solutions to $F\equiv p^3n\bmod p^h$ have all three coordinates divisible by $p$. At $p=7$ the proportion is exactly one third whenever $n\bmod7$ is a noncube unit, at every such depth. This is a count of residue classes.

## Lifting the two types of solutions

Write $T_j(s)$ for the number of triples modulo $p^j$ with $F=s$ there, $N(s)=T_1(s)$, and $B=N(0)-1$. Every nonzero vector on a level modulo $p$ has some nonzero derivative $3x_i^2$. For each lift through one further power of $p$, the next three digits satisfy one nontrivial linear equation. There are exactly $p^2$ lifts, for any prescribed lift of the target.

The number of solutions to the stated congruence with at least one coordinate prime to $p$ is therefore $B p^{2h-2}$. For solutions with all coordinates divisible by $p$, substitute $(x,y,z)=p(X,Y,Z)$. The new coordinates are taken modulo $p^{h-1}$ and their cubes sum to $n\bmod p^{h-3}$. The count is exactly $p^6 T_{h-3}(n)$.

If $p\mid n$, the nonzero vectors on the zero level alone give $T_{h-3}(n)\ge Bp^{2h-8}$, hence the fraction is at least $1/2$. Here $B>0$, for example from $(1,-1,0)$. For $p\nmid n$, every residue-level solution is smooth and the exact fraction is
\[
\frac{N(n)}{B+N(n)}.
\]
It remains to show $2N(s)\ge B$ for all $s\ne0$.

## The cubic exponential sums

Set $e(v)=\exp(2\pi i v/p)$ and $S(t)=\sum_{x\bmod p}e(tx^3)$. Negating $x$ shows that every $S(t)$ is real. On the nonzero $t$ these sums take values $a,b,c$ on the three cosets of the cube subgroup, each with multiplicity $(p-1)/3$. We list the three entries with their cosets even when entries coincide.

Orthogonality gives $\sum_t S(t)=p$, so $a+b+c=0$ after removing $S(0)=p$. The equation $x^3+y^3=0$ has $1+3(p-1)$ solutions, since each nonzero $x$ supplies three choices for $y$. Hence $\sum_t S(t)^2=p(1+3(p-1))$, which gives $a^2+b^2+c^2=6p$ and $ab+bc+ca=-3p$. Each entry solves $X^3=3pX+D$ with $D=abc$. The discriminant is $(a-b)^2(b-c)^2(c-a)^2=108p^3-27D^2\ge0$, so $|D|\le2p^{3/2}$.

Let $r(s)$ be the number of cube roots of $s$ in $\mathbb F_p$. Fourier inversion gives $pN(s)=\sum_t S(t)^3e(-ts)$ and $p r(s)=\sum_t S(t)e(-ts)$. Substitute the cubic identity at nonzero frequencies; the sum of $e(-ts)$ over those frequencies is $-1$ for $s\ne0$ and $p-1$ for $s=0$. Thus
\[
N(s)=p^2+3p(r(s)-1)-D/p \quad(s\ne0),\qquad B=p^2-1+(p-1)D/p.
\]
In particular
\[
2N(s)-B\ \ge\ p^2-6p+1-(p+1)D/p.
\]
For $p\ge19$ use $D/p\le 2\sqrt p\le p/2$. The lower bound is at least $(p^2-13p+2)/2>0$. For the remaining two primes, direct enumeration of the residue triples gives the following counts.

| $p$ | $B$ | $N(s)$, nonzero cube | $N(s)$, noncube unit | Smallest fraction for a unit target |
|---:|---:|---:|---:|---:|
| 7 | 54 | 90 | 27 | $1/3$ |
| 13 | 108 | 252 | 135 | $5/9$ |

## Removing higher powers of one prime

For $e\ge1,\ k\ge0$, iteration of the recurrence yields
\[
T_{3e+k+1}(p^{3e}n)=p^{6e}\big(T_{k+1}(n)+e p^{2k}B\big).
\]
Indeed each iteration removes a factor $p^6$ and adds one further copy of $p^{2k}B$ after all factors have been taken out. The triples divisible by $p^e$ contribute exactly $p^{6e}T_{k+1}(n)$. For $p\nmid n$ their fraction is therefore $N(n)/(N(n)+eB)$. For $p\mid n$ their fraction is at least $1/(e+1)$ by smooth lifting. The uniform split-prime lower bound is $1/(2e+1)$, and every noncube unit at $p=7$ attains equality.

The full split-prime theorem, including the finite-field Fourier calculation and arbitrary-depth digit lifting, is kernel-checked in Lean. The prime-seven equality is checked for all four noncube unit classes. The repeated-power proportion follows by applying the finite-field bound in the combined theorem to the general repeated-power count. These results concern residue classes and supply no lower bound for the number of exact integer triples at a fixed target. [Complete one-third theorem](SharpSplitPrimeCancellation.lean) · [Sharpness at seven](SmoothPrimeCancellationSeven.lean) · [Exact lifting recurrence](SmoothPrimeCancellationMass.lean) · [Repeated prime powers](SmoothPrimeCancellationPower.lean)
