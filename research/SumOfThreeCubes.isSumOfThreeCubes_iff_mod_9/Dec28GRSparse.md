# A necessary superpolynomial gap in a Pell formulation of three cubes

All bounds through (5) below and the full-level equivalence are proved
in Lean. The logarithmic asymptotics are on paper. These results
restrict a search through companion norm points. They do not establish
a triple for every admissible level.

## The norm equation in one direction

Take integers $A,h>0$, $M\ne0$ and $8|M|\le A$. Write
$$
    R=Ah^2+4M,\qquad P=R-2M,\qquad D=AR.
$$
Thus $R>0$ and $P>Ah^2/2$. The equation
$$
                          Rg^2-Ad^2=4M                              \tag{1}
$$
already has the solution $(1,h)$. There is a sharp test for the
existence of a second solution of moderate size.

**Gap.** Assume $M\nmid Ah^2$. For every integer solution of
(1) with $g>1$ and every positive unit $u^2-Dv^2=1$ with $u>1,v>0$,
$$
     g>\left(\frac P{2|M|}\right)^k,
     \qquad 3u>\left(\frac P{2|M|}\right)^k
     \quad\text{if}\quad 16M^2(2|M|)^{2k}\le A,\quad k\ge0.        \tag{2}
$$
The two bounds hold independently. In particular, at fixed $M$ and
as $A$ tends to infinity, even allowing $h$ to vary,
$$
 \log g,\ \log u\ \ge\ \frac{(\log A)^2}{2\log(2|M|)}-O_M(\log A).
$$
This follows by choosing the largest available $k$ and using $P>A/2$.

**Dichotomy.** If $64M^4\le A$, then
$$
       M\mid Ah^2
       \quad\Longleftrightarrow\quad
       \exists (g,d)\in\mathbb Z^2\text{ satisfying (1) with }
                      1<g\le\frac{P^2}{4M^2}.                       \tag{3}
$$

The proofs are in [Bracket](Dec28GRBracket.lean),
[Power](Dec28GRPower.lean) and [Sharp](Dec28GRSharp.lean).
The principal results are `Data.gap`, `Data.unit_gap` and
`Data.small_iff` in `ThreeCubesResearch.GRGap`.

## Proof by two determinants

Begin with $(s,t,L)=(1,h,1)$ and successively apply
$$
   s'=Ps+Aht,\quad t'=Pt+Rhs,\quad L'=2|M|L.
$$
The identity $P^2-Dh^2=4M^2$ gives $Rs^2-At^2=4ML^2$ throughout.
All entries are positive. Write $s_j,t_j,L_j$ for the $j$th row.
In particular $s_j\ge P^j$ and $L_j=(2|M|)^j$.

Take any solution of (1) with $g>1$, changing the sign of $d$ as
necessary to make it nonnegative. We show that $g>s_j/L_j$ for
the initial row and for every subsequent row reached using
$16M^2L^2\le A$ at each step. Suppose $g>s/L$ but $g<s'/L'$.
The integers $c=gt-ds$ and $c'=gt'-ds'$ have opposite signs, by
$$
           A(gt-ds)(gt+ds)=4M(s^2-g^2L^2).
$$
On the other hand,
$$
            4M^2c^2-2Pcc'+(c')^2=16M^2h^2L^2.                     \tag{4}
$$
Indeed $c'-Pc=h(Rgs-Adt)$ and the difference
$(Rgs-Adt)^2-ARc^2$ is the product of the two norms.
The left side of (4) is at least $2P>Ah^2$ and the right side is
at most $Ah^2$, a contradiction.

It remains to rule out $g=s'/L'$. Write $P=ep$, $M=em$, with
$(m,p)=1$ and $|m|>1$. The latter is precisely the nondivisibility
hypothesis. Put
$$
        s_j=(2e)^j S,\qquad t_j=(2e)^j h(2W-S).
$$
Starting with $S=W=1$, the recurrence becomes
$$
       S'=pW+m(S-2W),\qquad W'=pW+m(S-W).
$$
Both are coprime to $m$ at every step. Hence $s_j/L_j$ cannot
be integral for $j>0$. This argument includes the factor two even
when $m$ is even.

The bound for $g$ now follows. A positive unit produces the
solution $g=u+Ahv$, $d=hu+Rv$ of (1), and $g\le3u$ since
$Ah^2\le4R$. This gives the other bound. For (3), take two steps
of the determinant argument, which needs the height hypothesis only
at $j=0,1$. In the divisible case set $b=Ah^2/M$. The companion
$g=|b+1|$, $d=h(b+3)$ satisfies (1) and the stated bound.

## How often the hypothesis is forced

Let $n=x^3+y^3+z^3$ and $H=\max(|x|,|y|,|z|)$. The following
statement holds for **every** such triple. Suppose $n$ is neither
a cube nor three times a cube and $H>64|n|$. After a permutation,
$$
       16|x+y|>H,\qquad n\nmid 3(x+y)(x-y)^2.                        \tag{5}
$$

First, if the divisibilities for $x+y$ and $x+z$ both hold then
$n$ is a cube or three times a cube. Otherwise remove one factor
three from $n$ if possible, and take a prime $p$ of the remaining
absolute value. If $p\ne3$, then $x\equiv\pm y\equiv\pm z\bmod p$,
and the equation forces all three to be divisible by $p$. At $p=3$
we have $9\mid n$. Again the pair congruences imply that either all
are multiples of three or all are units. The latter is impossible
since three signed units modulo nine cannot sum to zero. Divide
all coordinates by $p$ and $n$ by $p^3$. Both divisibilities persist,
and descent proves the assertion.

Second, there cannot be two pair sums of absolute value at most
$H/16$. For example if $x+y,x+z$ are both small then $|x|\ge3H/4$
and
$$
 |x|^3\le |x^3+y^3|+|x^3+z^3|+|n|
          \le3H^3/8+|n|<27H^3/64 .
$$
Together these arguments prove (5). See
[Prime](Dec28GRPrime.lean) and [Pair](Dec28GRPair.lean), theorems
`two_pairs` and `wide`.

Negate all coordinates if needed to make $x+y<0$. Denote the
resulting level by $M=\pm n$, and put
$$
      a=-(x+y),\quad A=3a,\quad h=|x-y|,\quad R=4z^3-a^3.
$$
Then $R=Ah^2+4M$, $h>0$, $A>3H/16>8|M|$ and $M\nmid R$.
Thus (2) applies. In terms of the original problem a norm point
with $2\mid d-ag$ gives a triple
$$
     \left(\frac{-ag+d}2,\frac{-ag-d}2,gz\right)
$$
at level $gM$. Consequently for a fixed nonexceptional level, every
sufficiently tall triple has a pair in which rescaling this direction
and the level by the same integer $g>1$ requires superpolynomial $g$
in the height of the original triple.

## Strengthening the full-level criterion

[Dec28GRSparse.lean](Dec28GRSparse.lean) proves `iff_search`
for every signed integer $n$. A triple at $n$ exists if and only if
one of the following holds.

* There is a triple in the box $H\le64|n|$.
* There are $M=\pm n\ne0$, $a>0$, $Y\in\mathbb Z$ with
  $A=3a$, $R=4Y^3-a^3$, $AR>4M^2$, $8|M|\le A$, **$M\nmid R$**,
  and integers $u,v,g,d>1$ with
  $$
     u^2-ARv^2=1,\quad Rg^2-Ad^2=4M,\quad
       2\mid d-Ag,\quad Av\mid g^2-1 .
  $$

One can impose any prescribed positive divisor on $v$ and any lower
bound on $v,g,d$. For necessity the two exceptional families already
meet the box. Otherwise (5) allows the construction of arbitrarily
large points from the [Pell criterion](Dec28GRCriterion.md) with the
added restrictions. Sufficiency is the same integral descent.
The new condition $M\nmid R$ is visible before doing any Pell search.
Every successful direction outside the box now obeys both lower
bounds (2), with $P=R-2M$, even on units and secondary norm points
without the parity or congruence restrictions. See `Sparse.norm_gap`
and `Sparse.unit_gap`.

All named Lean theorems have printed axioms contained in propext,
Classical.choice and Quot.sound.
