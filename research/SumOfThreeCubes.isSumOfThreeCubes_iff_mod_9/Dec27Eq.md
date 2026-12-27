# A quadratic orbit at every signed level

Let $M$ be the [integral matrix space](Dec26GCMatrix.md). An integral
matrix $U$ satisfies $\operatorname{Row}(n,e,U)$ when
$$
 \det U=n,\qquad \operatorname{tr}U=\operatorname{tr}(U^2)=0,\qquad
 \operatorname{tr}(U M(e_i))=e\quad(1\le i\le3),
$$
where $e_i$ are the standard basis vectors. At $e=0$, existence is
[exactly the formal conjecture's representation predicate](Dec27EqUniversal.lean).

For **every** $n\in\mathbb Z$ there is an integral $U$ satisfying
$\operatorname{Row}(n,1,U)$ and a quadratic $f(h)=a h^2+b h+1$ such that

* for each integer $h$, $f(h)>h^2$ and an integral conjugate of $U$
  satisfies $\operatorname{Row}(n,f(h),\cdot)$,
* for any signed integers $m,L$, there is an integer $h$ with
  $m\mid f(h)$ and $f(h)>L$ if and only if all positive prime divisors
  of $m$ are $1\bmod3$.

See [orbit_moduli](Dec27EqOrbit.lean) in the Lean namespace
$\mathrm{ThreeCubesResearch.EqualTests}$. The classification of moduli
applies to the indicated polynomial. It places no restriction on other
conjugates. In particular it applies even to levels that fail the mod-nine
test. The lower bound precludes an actual zero anywhere in this family.

## Construction

Write $R=3j^2-3j+1$ and $b_0=j(1-3j)$. The [seeds](Dec27EqSeed.lean)
have common test one at the levels $b_0^3+R(3u-2)$ and $-6(u+1)$.
The first family covers both unit classes modulo three with $j=0,1$.
For $n=6k+3$, take $j=9k+5$ and use the
[quartic formula](Dec27EqUniversal.lean) for $u$.

With $J=M(1,-1,0)$ and $J^3=0$, put
$$
 G(h,c)=I+hJ+(c/3)J^2,\qquad G(h,c)^{-1}=G(-h,3h^2-c).
$$
These are integral since $3$ divides $J^2$ entrywise. The
[conjugation identities](Dec27EqMove.lean) use an explicit cubic
$c(h)$ for the first family and $G(2h,c'(h))$ for the second. They give
respectively
$$
 f(h)=27Rh^2+9(2j-1)h+1,\qquad f(h)=108h^2+1.
$$

In both cases $4a-b^2=3d^2$ for $d=3$ or $12$. Consequently
$$
 4 f(h)=(2+b h)^2+3(dh)^2.
$$
All values are $1\bmod18$. At each prime $p>3$ congruent to two modulo
three, the norm on the right can only vanish if $h=0$ and $2=0$ modulo
$p$, a contradiction. See [support and growth](Dec27EqSupport.lean).

At a power of any prime $p\equiv1\bmod3$, choose a square root $j'$ of
$-3$ and sign such that $p\nmid b+d j'$. The congruence
$(b+d j')h=-2$ at that prime power suffices. Use the Chinese remainder
theorem and take $h$ large in the resulting progression.
See [quadratic congruence](Dec27EqSplit.lean) and
[roots of minus three](Dec27CRSplitPrime.lean).
