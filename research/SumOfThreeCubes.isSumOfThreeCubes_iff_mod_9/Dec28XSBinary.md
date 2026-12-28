# Finite tests with power bounds on the number of failures

The Lean modules in this note use namespace ThreeCubesResearch.XS.Binary except where stated. The claims below have compiled with axiom dependencies contained in propext, Classical.choice and Quot.sound.

## A sufficient test with one unrestricted update

Write $F(x,y,z)=x^3+y^3+z^3$. For a signed integer $n$, fix any $J$ with $|n|<2^J$. A finite row $T_0,\ldots,T_N$ consists of signed integer triples with $\|T_j\|_\infty<2^j$ and $T_{j+1}\equiv T_j\bmod 2^j$.

[**single_switch**](Dec28XSSwitch.lean) proves that $n$ is represented by $F$ if and only if there exists such a finite row satisfying the following conditions.

* At the end $2^N\mid F(T_N)-n$.
* At every update from $J$ onward except at most one, each coordinate either stays fixed or increases from a nonnegative value by exactly $2^j$. The one unrestricted update can affect all three coordinates.
* Write $W$ for the number of indices $0\le j\le N$ where $2^{j+\lfloor\sqrt j\rfloor}\nmid F(T_j)-n$. Define
  $$
   H(u)=u+4u^2,\qquad
   g_W(u)=9H(u)+8+3\big(H(u)+2W\big)^3.
  $$
  The length condition is $N\ge g_W(g_W(g_W(g_W(J))))$.

The Lean statement permits any finite set containing the failures. Its cardinality takes the place of $W$. The fourfold iterate is a polynomial of degree $648$ in $W$ for fixed $J$. In particular a sufficiently small constant times $N^{1/648}$ failures is permitted at sufficiently large $N$. This rate uses the specific update rule above. The [general finite-row paper criterion](Dec28XSFinite.md) allows arbitrary bounded signed digits with a logarithmic budget.

The forward direction uses the least nonnegative residues of an exact triple until all three entries fit, then switches at one depth to the exact signed entries and stays there. The cutoff can be chosen arbitrarily large after the switch. The backward direction uses only the finite conditions. The formal witnesses are sequences of type Short, and the proof [freezes them](Dec28XSSwitch.lean) beyond $N$.

## Positive carries

[**carry_bound**](Dec28XSCarryBound.lean) says that if $0<v<2^k$ and $2^N\mid v+\sum_{i=1}^w2^{e_i}$ with all $e_i\ge0$, then $N<k+w$. Indeed if $N\ge k$ there has to be some $e_i<k$ by reduction modulo $2^k$. Add that term to $v$, increase $k$ by one and repeat.

Suppose $n$ has no signed representation. For nonnegative integers $x,y,z$ write $w(x)$ for the number of ones in the binary expansion. [**positive_bound**](Dec28XSPositive.lean) gives
$$
  2^N\mid F(x,y,z)-n
    \quad\Longrightarrow\quad
  N<3J+2+w(x)^3+w(y)^3+w(z)^3.
$$
For $N\ge J$ truncate each coordinate to its least nonnegative residue modulo $2^J$. Then $v=F(x',y',z')-n$ is a nonzero multiple of $2^J$, greater than $-2^J$ and less than $2^{3J+2}$. Thus $v>0$. The difference from the full sum is a sum of at most $w(x)^3+w(y)^3+w(z)^3$ powers of two, by expanding the cubes and discarding the terms already used. This proves the estimate.

A version with [small signed coordinates](Dec28XSPositive.lean) allows each entry either to have absolute value below $2^J$ or to be nonnegative with at most $D$ ones. Truncate the latter entries at $3J+2$ bits. All other entries stay unchanged. The same argument gives $N<9J+8+3D^3$.

## From failed congruences to digit counts

Call an update clean when each coordinate stays fixed or increases from a **strictly positive** value by $2^j$. For any coordinate, once it is nonzero it cannot subsequently be zero by the size and coherence conditions. Thus there is at most one activation from zero per coordinate. At depth $J$ at least one coordinate is already nonzero if $N\ge J$ and $n$ is unrepresented, by the terminal congruence. There are therefore at most two activations to consider from $J$ onward, besides the unrestricted update. See [**triple_activation**](Dec28XSActivation.lean).

On a clean interval $[u,L)$ take $j\ge H(u)$. If both $j$ and $j+1$ pass the extra-bit test, Taylor expansion shows
$$
            2^{2u}\mid 3\sum_{i\in I} T_{j,i}^2
$$
where $I$ is the set of coordinates that increase at $j$. A sum of at most three integer squares divisible by four has all entries even. Iterating this observation gives $2^u\mid T_{j,i}$ for each $i\in I$, so $T_{u,i}=0$ by coherence and size. A clean interval freezes a zero coordinate. Hence there is **no increase** at this step. The proof is [**stationary**](Dec28XSSquare.lean).

At most $2W$ steps from $H(u)$ to $L$ can therefore change the row. Each negative coordinate at $H(u)$ stays fixed, and the others have at most $H(u)+2W$ ones at $L$. The terminal congruence at $N$ gives the same congruence modulo $2^L$ at $L$. The small signed estimate proves $L<g_W(u)$ whenever $H(u)\le L\le N$, assuming no representation. This is [**surplus_window**](Dec28XSSquare.lean).

Each interval $[u,g_W(u))$ must contain an unclean update. Four consecutive intervals force a contradiction to the at most three such events. [**transition_bound**](Dec28XSRawBound.lean) permits any finite number of unrestricted transitions, with one extra iterate per transition, and arbitrary extra-bit schedules given suitable threshold functions. [**support_recover**](Dec28XSBudget.lean) instead takes the set of all changes directly without any extra-bit tests.

## Quantitative upper and lower bounds for ordinary binary residues

Take the row $T_j$ to be the least nonnegative residues of an ordinary triple modulo $2^j$. There is no unrestricted update. For unrepresented $n$, terminal precision $N$ and the square-root schedule, [**raw_sqrt_bound**](Dec28XSRawBound.lean) gives $N<g_W(g_W(g_W(J)))$, of degree $108$ in $W$. For the schedule $r(j)=\lfloor\log_2 j\rfloor$ with $r(0)=0$, [**raw_log_bound**](Dec28XSRawBound.lean) gives the same threefold bound with $H(u)=2^{2u}$, and $W$ now counts failures of $2^{j+r(j)}\mid F(T_j)-n$. In particular $W=\Omega_n((\log\log N)^{1/3})$ as $N$ tends to infinity.

For every odd $n$, including both forbidden classes modulo nine, [**raw_log_schedule** and **raw_sqrt_schedule**](Dec28XSRawSchedule.lean) construct rows satisfying the terminal congruence with
$$
        W\le 3r(r(N))+11
$$
for the corresponding two schedules. Every failure is before this depth. Thus $O(\log\log N)$ failures suffice for the logarithmic schedule, while $O(N^{1/4})$ suffice for the square-root schedule.

Here is the [two-stage construction](Dec28XSRawStair.lean). Let $a=r(N)+4$ and $b=r(r(N))+3$, so $0<b\le a$. For any odd $n$ choose
$$
 n=x^3+2^{3b}w,\qquad w=d^3+2^{3a}v
$$
with $w,v$ odd, $0\le x\le 2^{3b+1}$ and $0\le d\le 2^{3a+1}$. This uses [the scalar lift with a prescribed odd quotient](Dec27CRGreedyLift.lean). Set $y=2^b d$ and $z=2^{a+b}t$ for a cube root $t$ of $v$ modulo $2^{N+1}$. At depths $j\ge3b+2$ the first entry is fixed and the remaining two entries are multiples of $2^b$. Their $j$-bit prefixes preserve the cubes modulo $2^{j+2b}$. At $j\ge3a+b+2$ the first two entries are fixed and the last gives $2(a+b)$ extra bits. These two ranges cover all required precisions for $j\ge3b+2$.

The [centered analogue](Dec28XSStair.lean) instead chooses the first two scalar lifts around zero. [**Sparse.log_schedule** and **Sparse.sqrt_schedule**](Dec28XSSchedule.lean) prove the centered [finite annulus tests](Dec28XSShell.md) with budget $3r(r(2L))+11$ at cutoff $L$. The desired conclusion for general admissible $n$ would follow from a constant bound in those annulus tests. Neither of the upper constructions supplies that bound or uses the condition modulo nine.
