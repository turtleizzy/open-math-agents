# Three short cubes at prime powers

Let $p$ be a prime congruent to two modulo three. Assume $p\nmid nabc$.
For any positive $j$ and any three integer centers $u,v,w$ there are
integers $x,y,z,t$ such that
\[
 n=ax^3+by^3+cz^3+p^{19j}t,\qquad p\nmid t,\qquad
 \max(|x-u|,|y-v|,|z-w|)\le p^{9j}.
\]
The [Lean proof](Dec27CRGreedy.lean) needs only the three allowed axioms.

Write $P=p^j$. First choose $x$ with $n-ax^3=P^9m$, keeping $m$ a unit
at $p$. Next choose $r$ with $m-br^3=P^6l$ and $l$ a unit.
Finally choose $s$ with $l-cs^3=P^4t$ and $t$ a unit. Use
$y=P^3r$, $z=P^5s$. In each step the unit cube root exists and lifts.
The two consecutive representatives bracketing the chosen center
differ by the modulus before scaling. The normalized remainders differ
by a unit modulo $p$, so [one of the two works](Dec27CRGreedyLift.lean).

Taking $a=b=c=1$ and forgetting $p\nmid t$ gives short congruences
for any nonzero level at all such primes away from the level.
At level zero the zero triple works for a box centered at zero.
Even in that centered setting the estimate alone does not force
an exact solution. The individual cubes can have size $P^{27}$
and the modulus is $P^{19}$.
