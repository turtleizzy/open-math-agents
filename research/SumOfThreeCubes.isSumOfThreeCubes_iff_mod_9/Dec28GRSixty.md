# An extension to degree 66

The following is on paper and uses the preceding
[outer radius argument](Dec28GROuter.md) and
[multiplicity theorem](Dec28GRMultiplicity.md).
A hard specialization as there requires degree at least 66 and
an ordinary coefficient of valuation at most $-99$.

Assume either the degree is below 66 or all ordinary valuations
are at least $-98$. Then at any depth at least $1/2$, terms of
index at least 66 are absent or of weight at least one.
Use [the first integral depth](Dec28GRArtin.md), with $27\mid q$.
Now $q=27$ or $54$. Let $P,A,H,c$ denote the first residues as
in [the scalar calculation](Dec28GRScalar.md).
All of $P,A$ have degree below 66 in $U$.

Write $w=U^q$. If $A$ has a nonzero root in $w$, it is simple
since $A(0)=0$ and its degree in $w$ is at most two. But
$A^2P=(P-c)^3-w^\epsilon H_0(w)^3$ with $(A,P)=1$
rules this out. Differentiation forces $H_0$ to vanish there,
and then $P-c$ vanishes too, giving order at least three on
the right and order two on the left. The same proof holds for
each half-difference after permuting the coordinates. Indeed, since the reduced total is zero in characteristic
three, the cyclic half-differences have identical reductions.
In particular they are all nonconstant.

In particular $A=m U^d$ with $d=27$ or $54$. One can arrange
$P=c$ by permutation. Indeed $P$ has no term distinct from indices
zero and $d$. For $d=27$, a term at 54 would make the top degree
on the right in $A^2P-P^3=-c^3-w^\epsilon H_0^3$ a multiple of
three in $w$, impossible. If $d=54,q=27$, a term at 27 would give
a term of degree five in $w$ in $A^2P$, whereas the only allowed
nonconstant exponent class off multiples of three is one, by the
term of degree four from $A^2 P(0)$. At index $d$, the slopes of
the three pair sums sum to zero and are distinct, so one vanishes.

## Excluding d equal to 54

Here $H$ has order 36 and $P=c$. For $q=27$, the
[scalar argument](Dec28GRScalar.md) still gives $A\mid P^2H-c^3L^3$.
Hence $L$ has order 12 and $a_1=A L$ has a term of index 66,
impossible.

For $q=54$ take digits in powers of $3^{1/18}$. The same truncation
through weight $4/9$ works, since the contributing indices are
divisible by three. Write $s_i,a_i$ for these digits and $J_i$
for those of $S$, so $J_6=H$. At digit one $s_1=P L_1,a_1=A L_1$.
Only indices below 12 are possible for $L_1$, and $jp\equiv3\bmod54$
at each such index $j$. Since $p$ is prime to 54 and
$36p\equiv18\bmod54$, this is impossible. Indeed $j$ is an
odd multiple of three not divisible by nine, so $j=3$ in that range,
forcing $p\equiv1\bmod3$ instead of two. Thus $L_1=0$.

Digits two and four give proportional pairs as before, say
$s_2=P L$, $a_2=A L$, $A\mid a_4$. At digit seven modulo $A$,
the only surviving term is $P^2 J_7$, hence $A\mid J_7$.
Digit three then gives $A\mid a_3$ by
$A^2s_3-APa_3+J_7^3=0$. Digits six and eight modulo $A$
now give the same two congruences as before with $J_8$ replacing
$J$. Thus $L$ has order 12, again impossible.

## The remaining case

Here $d=q=27$, $p\equiv5\bmod9$ and the first scalar $L$
at weight $1/9$ has order six. Its only possible additional
term is at index 33, since $a_1=A L$ and all its indices are below 66.

If that term is absent, at $r=h-1/54$ the only possible new
weight below $-1/2$ is $-1$ at indices 54 or 60. Index 54
would require an initial term of weight zero and index 60 a term
of weight $1/9$. Neither occurs. For indices not divisible by
three the inner support bound alone gives weight above $-1$,
and the outer pair norm support then gives weight at least
$-1/2$ at such indices. The proof in the outer disc now
applies unchanged. The initial polynomial of the high
half-difference has order 27 at zero, contradicting
the multiplicity theorem.

Otherwise put $r=h-1/297=(11p-1)/297$. The denominator of
$r$ divides 33 and $r\ge17/33$. The weights of $a,s$ are now
$-1/11,0$, with initial forms
$$
       m U^{27}(1+bU^{33}),\qquad c(1+bU^{33}),\qquad b\ne0.
$$
Indeed only weights zero and $1/9$ can affect these initials,
since $65/297<2/9$. At weight $1/9$ the index-six term of $L$
enters $s$ at weight $1/9-6/297>0$ and enters $a$ at
weight $1/9-33/297=0$. Its index-33 term enters $s$ at
weight zero and $a$ at weight $1/9-60/297=-1/11$.
The total $S$ has weight $3/11$ by
$S^3=T+3s(x+z)(y+z)$, and its initial form vanishes wherever
$1+bU^{33}$ does. At an unramified lift of any such root,
the three weights rise to at least $0,1/11,4/11$, respectively.
For indices divisible by three use the steps of $1/11$.
The others have weight at least $\min(1,r)-1/11>4/11$ by pair norm
support. Thus every term on the right in
$T=S^3-3s(x+z)(y+z)$ has valuation strictly above one,
a contradiction.
