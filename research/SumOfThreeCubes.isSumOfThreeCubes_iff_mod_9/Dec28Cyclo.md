# A size obstruction for two factors of a cubic difference

Fix a nonzero signed level $n$ and one rational representation
\[
                  A^3+B^3+C^3=nD^3,\quad P=B+C,\quad G=B-C,
                  \quad PDG\ne0 .
\]
Fix an integer $\ell\ne0$. We consider integral representations
\[
 x^3+y^3+z^3=n,\qquad p=y+z,
\]
with the additional equations
\[
 rW=P^2+PDp+D^2p^2,\quad L=P-Dp,\quad E=LW,\qquad
                 Px=Ap+\ell E.                                      \tag{1}
\]
Here $r,W$ are integers, $r>0$. In particular $rE=P^3-D^3p^3$.
The letter $p$ denotes a signed pair sum and need not be prime.

**Theorem.** Let $b,e$ be fixed positive integers. Impose $r^2\le b|p|$.
If both $L$ and $W$ are a prime power times a nonzero integer of
absolute value at most $e$, then $r$ is bounded in terms of the fixed
data. Exponent zero is allowed. The primes can vary. The result has
no coprimality hypotheses.

The [direct Lean statement](Dec28CycloIntegral.lean) is
`ThreeCubesResearch.CycloGap.integral`. The theorem concerns (1), with
the rational representation and $\ell$ fixed. It gives no restriction
on representations outside these rows. The proof actually rules out
four natural ways of making the local roots compatible on the two
factors, even if both factors have many prime divisors.

## The two choices of sign

Write $\delta=y-z$, $K=\delta^2$, so
\[
                       3pK=4n-4x^3-p^3.
\]
Assume for now an additional divisibility with $N$ fixed,
\[
                            p\mid r^3-N .                           \tag{2}
\]
We will remove it by scaling. For any fixed nonzero $q$, suppose that
for each $m\in\{L,W\}$ one has
\[
         m\mid q(P\delta-Gp)\quad\text{or}\quad m\mid q(P\delta+Gp).
                                                                    \tag{3}
\]
The signs may differ. Under $r^2\le b|p|$ these conditions already
bound $r$. [Lean proof for all four combinations](Dec28CycloChoices.lean)

By negating $\delta$ if necessary, take the plus sign on $W$. On $L$
use $P\delta-(2i-1)Gp$ with $i=0,1$. Set
\[
 R=G\big(2iP^2+(2i-3)PDp+2iD^2p^2\big).
\]
Then $q(3P^2D\delta-R)$ is divisible by $L$ and by $W$.
Since $3P^2=rW+L(2P+Dp)$, multiplying again by $3P^2$
yields divisibility by $E$ even without coprimality. Therefore
\[
                (Et+R)^2=9P^4D^2 K                                \tag{4}
\]
has a rational root $t$ of bounded denominator when $E\ne0$.

Multiply $P,D,A,G$ by $Q=3P^2q$. Replace $r,N$ by
$Q^2r,Q^6N$, leaving $p,W,x,\ell$ unchanged. This preserves
(1) and (2), with $E$ multiplied by $Q$ and $R$ multiplied by $Q^3$.
It makes $Q^2 t$ an integer root of the new (4). The quadratic bound
changes only by the fixed factor $Q^4$.
[Scaling and divisibility](Dec28CycloScale.lean)

## The main estimate

In the original notation, suppose now that $t$ in (4) is integral.
For all sufficiently large $r$ we prove the stronger inequality
\[
                             p^2\ll r^3 .                          \tag{5}
\]
The constants throughout depend only on the fixed data, including
$N$. This contradicts $r^2\le b|p|$ once $r$ is sufficiently large.
[Lean statements](Dec28CycloGap.lean) · [Constants](Dec28CycloConstants.lean)

It suffices to work with $p^2>r^3$ and large $r$. We have
$|E|\asymp |p|^3/r$ by (1), so $|E|/p^2$ tends to infinity.
Then $|x|\asymp |E|$, $K\asymp |E|^3/|p|$ and $|R|\ll p^2$. In
particular $R^2/K$ tends to zero. Thus (4) forces
\[
                          rt^2\asymp p^2.                           \tag{6}
\]
Lean proves this with explicit inequalities after cancelling $E$,
controlling the cross term by a square. [Shift](Dec28CycloShift.lean) ·
[Cross term](Dec28CycloEnergy.lean) · [Error](Dec28CycloError.lean) ·
[Bounds](Dec28CycloEstimate.lean) · [Comparison](Dec28CycloRange.lean)

Use $4A^3+P^3+3PG^2=4nD^3$ and
$R^2=9G^2P^2D^2p^2+4iG^2LrE$.
Substitution in (4) and cancellation of $E$ give
\[
\begin{aligned}
 0={}&p(Et^2+2Rt+4iG^2Lr)+36PD^2A^2\ell p^2\\
    &+36PD^2A\ell^2pE+12PD^2\ell^3 E^2-12nPD^2r.
\end{aligned}
\]
Multiply by $D^3p$ and reduce modulo $W$, using
$D^2p^2\equiv-P^2-PDp$ and $D^3p^3\equiv P^3$. We get an integer $z_0$
satisfying
\[
 kt=\alpha+\beta r+\gamma rp+z_0 W,
\]
where
\[
\begin{aligned}
 k&=6GP^4D\ne0, &\alpha&=36P^4D^2 A^2\ell,\\
 \beta&=-8iG^2DP^3, &\gamma&=-4iG^2D^2P^2-12nPD^5 .
\end{aligned}
\]
[Cancellation](Dec28CycloBase.lean) · [Congruence](Dec28CycloLinear.lean)

The useful integer is $H=\gamma r^2+z_0D^2p$. Directly,
\[
\begin{aligned}
 (P^2+PDp+D^2p^2)H
  &=D^2pkrt-D^2\alpha pr+(\gamma PD-D^2\beta)pr^2+\gamma P^2r^2,\\
 H^3&\equiv\gamma^3N^2\bmod p .
\end{aligned}
\]
The congruence uses (2). If $p^2/r^3$ were unbounded as $r$ grows,
pass to a sequence where it tends to infinity. The first term on the
right has magnitude comparable to $p^2\sqrt r$ by (6). The other
terms are $O(|p|r^2)=o(p^2\sqrt r)$. Therefore $|H|\asymp\sqrt r$.
This gives $0<|H^3-\gamma^3N^2|<|p|$ eventually, a contradiction.
[Auxiliary integer](Dec28CycloAux.lean) · [Coefficient estimates](Dec28CycloQuadratic.lean) ·
[Size bounds](Dec28CycloBounds.lean) · [Strict inequality](Dec28CycloSmall.lean) ·
[Combination](Dec28CycloFit.lean)

## Prime powers and automatic divisibility

The original equations imply
\[
             E\mid 3P^4 (P\delta-Gp)(P\delta+Gp).
\]
Indeed, expansion gives the divisibility with $3Pp$ in place of
$3P^4$, and multiplication by $D^3p^2$ lets us replace $D^3p^3$
by $P^3$ modulo $E$. If a prime power divides a product $muv$, it
divides $mu^2$ or $mv^2$, hence divides $m(v-u)$ times one of $u,v$.
Here the difference is $2Gp$. Replacing $p$ by $P^3$ in the multiplier
once more shows that every prime power dividing $E$ satisfies (3)
with $q=6GP^7$. If both $L,W$ have the required form, multiplying
$q$ by $e!$ suffices for (3) on both. [Prime power lemma](Dec28CycloPrime.lean) ·
[Product argument](Dec28CycloProduct.lean) · [Cofactors](Dec28CycloPower.lean)

Finally $x^3\equiv n\bmod p$ and $rPx\equiv\ell P^3\bmod p$
give $nP^3r^3\equiv\ell^3P^9\bmod p$. Scale the original data by
$Q=nP^3$ as before. Now (2) holds with $N=Q^5\ell^3P^9$.
The size of the permitted cofactor for $L$ need only be multiplied
by $|Q|$, while $W$ is unchanged.
[Automatic congruence](Dec28CycloLevel.lean) ·
[Conclusion](Dec28CycloIntegral.lean)
