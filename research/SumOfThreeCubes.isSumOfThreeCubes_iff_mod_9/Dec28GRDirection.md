# Pell coefficients and the cubic direction

The [Lean theorem](Dec28GRDirection.lean)
`ThreeCubesResearch.GRDirection.direction` gives
$$
    A^3+4Y^3=3R,\quad 3\nmid R,\quad X^2+ARd^2=4
                \quad\Longrightarrow\quad 9\mid d
$$
for integers $A,Y,R,X,d$. There is no square assumption on $R$.
The file compiles, and the printed axioms are `propext`,
`Classical.choice` and `Quot.sound`.

For example, in the [two Pell equations](Dec28GRCriterion.md)
suppose $3\nmid a$ and $R=3r$ with $3\nmid r$.
Apply the theorem to $A=-a$, residual $r$, $X=2u$ and $d=6v$.
Thus $3\mid v$ is compulsory in that particular order.

## Proof

First assume $A,Y$ coprime. Elementary reduction at three gives
$AR\equiv-1\bmod3$ and $3\nmid X$.
Start with the triple
$$
       (XA+Rd,\ XA-Rd,\ 2XY).
$$
Its cube sum is $24XR$. Normalize the three entries by dividing
by $k$, and call the resulting entries $x,y,z$. Use the following
choices, in which $x^3+y^3+z^3=3nt^3$.

| Condition | $k$ | $n$ | $t$ |
|---|---:|---:|---:|
| $A,X$ odd | $1$ | $XR$ | $2$ |
| $A$ odd, $X$ even | $2$ | $XR$ | $1$ |
| $A$ even | $4$ | $XR/8$ | $1$ |

When $A$ is odd, $R$ is odd. With $X$ even the norm forces $d$
even, and $X/2,d/2$ have opposite parity, so $x,y$ are odd.
For even $A$ one has $Y$ odd, $R/4$ and $X/2$ odd integers,
and the last row is integral.

Put $B=x^2-xy+y^2$. Every prime of $n$ divides
$(x+y)(x-y)$ and is prime to $B$. The table handles two.
For an odd prime $p\mid n$ use
$$
 k^2 B=X^2 A^2+3R^2d^2,\qquad
 k^2(x+y)(x-y)=4AdXR.
$$
If $p\mid X$ the norm forces $p\nmid Rd$. If $p\mid R$
the norm forces $p\nmid X$, and $p\mid A$ would imply $p\mid Y$.

Now apply the [homogeneous cubic reciprocity theorem](Dec26RationalReciprocity.lean)
and [the removal lemma](Dec26Cassels.lean). The factor at each
prime of $n$ is trivial because the imaginary coefficient of the
squared Eisenstein factor is $-(x+y)(x-y)$. Thus $9\mid x-y$,
and $k(x-y)=2Rd$ gives the assertion. The lemma `split_pair`
in the new file isolates this use of reciprocity.

For general $A,Y$ remove their gcd $g$. It is prime to three, the
new residual is $R/g^3$, and the norm equation takes the same form
with second coordinate $g^2d$. This proves the assertion.

This constrains Pell orbits. It does not construct an arbitrary
prescribed trace or settle the integer cube problem.
