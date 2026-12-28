# A stronger obstruction at a radius of half-integral weight

Use the notation of [the outer disc](Dec28GROuter.md). The following
argument does not need the bound on the degree or the root multiplicity.
Suppose $r=1/2+j/3$ for $j\ge0$ integral and in
$T=T_0(1+3^r U)$ we have $v(a)=-1/2$, $v(s)=v(z)=0$.
Then **every root** of the leading polynomial $A$ of $3^{1/2}a$
has multiplicity divisible by 243.

The valuation argument is on paper. The two successive multiplicity
comparisons are proved in [Dec28GRMultiplicity.lean](Dec28GRMultiplicity.lean)
as `first_order` and `second_order` with printed axioms propext,
Classical.choice and Quot.sound.

Write $P,Q$ for the parts of weight zero of $s,S$ and $c=-\bar u$.
As in [the common root argument](Dec28GROuter.md),
$$
 A^2 P+Q^3=0,\qquad (A,P)=1.
$$
The pair norm support gives steps of at least $1/2$ above the
initial weights of $s$ and $a$. For $S$ the only possible term
strictly between weights zero and $1/2$ occurs at $r=5/6$, at
weight $1/3$, and its polynomial is divisible by $A$ by the
angular cancellation. At weight $1/2$ in
$$
        3sa^2-3s^3/4+3s^2S-3sS^2+S^3=T
$$
we have $2P a_0+A s_{1/2}=0$, writing the subscripts for the parts
of the indicated absolute weights. Hence $A\mid a_0$.

At a root $\alpha$ of $A$ of multiplicity $k$, translate by an
unramified lift and retain only degrees below $k$. In these degrees
$a$ has strictly positive weight, since its parts at $-1/2$ and
zero are divisible by $A$. The polynomial $Q$ has order $2k/3$.
Thus $sS^2$ has positive weight in these degrees. For $S^3/3$,
the possible part at $1/3$ of $S$ vanishes in these degrees.
Terms of $S$ below index $2k/3$ after translation therefore have
weight at least $1/2$. Their divided pure cubes have positive
weight. Any mixed term of degree below $k$ has at least two
factors from below $2k/3$ and has no denominator. Consequently
the equation divided by three at weight zero gives
$$
                   P^2Q\equiv(P-c)^3\pmod A.
$$
Translation and reduction commute in this argument. Cancellations
within a single weight at a lifted root gain at least one in valuation.

The polynomial $P$ is a cube $C^3$ in the residue field by pair
norm support. Comparing orders at each root now gives
$$
          2k/3=9\operatorname{ord}_\alpha(c-C),
$$
so $27\mid k$. This is the first Lean comparison, with $-Q$ in
place of $Q$ and $L=c-C$. Over the algebraic closure write
$A=D^{27}$ and $c-C=D^2 L$. The formula for the order makes
$L$ a unit at every root of $D$. Also $Q=-C D^{18}$ and
$$
                          D^9\mid C^7-L^9.
$$
Put $t=\operatorname{ord}_\alpha D$. The difference
$C^7-c^7$ has order $2t$, since $7c^6\ne0$. As $2t<9t$,
the difference $L^9-L(\alpha)^9$ has the same order.
This is $(L-L(\alpha))^9$, proving $9\mid t$ by the second
Lean comparison. Thus $243\mid k$.

This gives a second contradiction in the degree-54 argument,
since there the order of $A$ at zero is exactly 27.
