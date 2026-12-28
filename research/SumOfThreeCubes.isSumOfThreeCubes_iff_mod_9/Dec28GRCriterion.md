# One congruence between two Pell equations

Let $n$ be any integer. The following alternatives together are
equivalent to $n$ being a sum of three integer cubes.

1. There is a triple with $x^2,y^2,z^2\le16|n|$.
2. Choose $M=\pm n$ and integers $a,Y$ with $a>0$. Set
   $R=4Y^3-a^3,\ D=3aR$ and require $D>4n^2$.
   There are integers $u,v,g,d$, all greater than one, such that
   $$
   u^2-Dv^2=1,\qquad Rg^2-3ad^2=4M,\qquad
   2\mid d-3ag,\qquad 3av\mid g^2-1.                \tag{1}
   $$

The second alternative can equivalently require fixed $M,a,Y$
for which $v,g,d$ exceed any prescribed threshold and $v$ is a multiple
of any prescribed positive integer. The converse only needs a single
row. There is no upper bound on the fundamental unit or on the
size of $g$.

[Lean proofs](Dec28GRCriterion.lean) are
`ThreeCubesResearch.GRReduce.iff_test` with bound $1$ and modulus $1$,
and `ThreeCubesResearch.GRReduce.iff_supply`.
They use [Pell descent](Dec28GRReduce.lean),
[the height and square calculation](Dec28GRHeight.lean) and
[large Pell units](CubicGapPell.lean). All three new modules compile
and their printed axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Why the one congruence suffices

Write $b=3a$. More generally choose any $N>1$ with
$$
              N\mid bv,\qquad 2|M|(u+1)\le RN .       \tag{2}
$$
Use only $N\mid g^2-1$. In (1) take $N=bv$. Indeed $D>4M^2$
implies $2|M|v\le u-1$, so (2) follows by multiplying by $u+1$.

Replace $g,d$ by absolute values. They retain the norm, parity and
congruence, and $g\ne0$ since $N>1$. Use
$$
                   g'=ug-bvd,\qquad d'=ud-Rvg.
$$
The norm is unchanged. Parity follows from $2\mid b^3-R$.
The identity
$$
        (g')^2-g^2=bv(Rvg^2-2ugd+bvd^2)
$$
preserves the congruence. When $g>1$ we have $g^2>N$, whence
$Rg^2>2|M|(u+1)$. The two comparisons
$$
\begin{aligned}
 R((bvd)^2-((u-1)g)^2)&=2(u-1)(Rg^2-2M(u+1)),\\
 R(((u+1)g)^2-(bvd)^2)&=2(u+1)(Rg^2+2M(u-1))
\end{aligned}
$$
give $|g'|<g$. Repeating with absolute values reaches $g=1$.
Then $((-a+d)/2,(-a-d)/2,Y)$ gives $M$. Negate the triple
if necessary.

## Why every solution gives a certificate

The zero target meets the first alternative. For $n\ne0$, choose
a triple outside the box and let $H=|x|$ be the maximum height,
so $H^2>16|n|$. One of the other coordinates, say $y$, satisfies
$4(x^2-y^2)>H^2$. Otherwise the three absolute values are each
at least $5H/6$. Two terms have a common sign, giving
$216|n|\ge34 H^3$, a contradiction. Since $H\ge4$,
$4|n|+24H<9H^2$. It follows that
$$
 D=-3(x+y)(4z^3+(x+y)^3)=9(x^2-y^2)^2-12n(x+y)>4n^2.
$$

Every such $D$ is nonsquare. If $D=k^2$, put $s=x+y\ne0$.
Then
$$
          (3s^2+k)^3+(3s^2-k)^3+(6sz)^3=0 .
$$
Fermat at exponent three gives $s+z=0$.
Now $n=3xyz$, hence $x,y$ are nonzero,
$|z|=|x+y|\le2|xy|$ and $D=9z^4\le4n^2$.

Change all signs if needed so that the chosen sum is $-a<0$.
Call the resulting third coordinate $Y$, the level $M$ and the pair
difference $d_0$. The norm equation holds at $g=1,d=d_0$.
Choose a large positive unit $u+v\sqrt D$ with $v$ divisible by
the specified modulus. Starting at $g=1,d=-|d_0|$ and applying
the displayed transformation and absolute values gives
$g=u+bv|d_0|,\ d=u|d_0|+Rv$. Both exceed the chosen threshold.
The congruence is automatic.

## Remaining task

This criterion still asks for simultaneous exact norm points and
a congruence whose modulus depends on the other point. It gives
a descent for that congruence and no construction of such rows for
all admissible $n$. In particular neither separate local solvability
nor an arbitrary Pell point on the second conic is enough.
