# A specialization at a hard level forces a denominator divisible by 27 in the radius

Suppose $x,y,z\in\mathbb Q[T]$ and
$$
                x^3+y^3+z^3=T .
$$
Assume all three values are integral at three for some $T_0=3u$
with $u$ a rational 3-adic unit. Write $v(3)=1$ and consider the
substitution
$$
            T=T_0(1+3^h U).
$$
Let $h$ be the smallest real parameter for which all three substituted
polynomials have nonnegative Gauss valuation. Then
$$
             h>1/2,\qquad h=p/q\text{ in lowest terms},\qquad
             27\mid q.
$$
In particular the degree of the section is at least 27 and some
coefficient of the original triple has valuation at most $-41$.
These bounds refer to the actual section at a hard specialization.
They do not require normalization at zero. The [centered bounds](Dec27IDWeights.md)
apply to the normalized triple.

The valuation argument below is on paper. The obstruction in the
residue field is checked in [Dec28GRArtin.lean](Dec28GRArtin.lean).
This is a condition on a hypothetical uniform formula, and leaves the
integer conjecture open.

## The integral radius

Write $s=x+y$, $a=(x-y)/2$ and $S=x+y+z$. One has
$$
  s a^2-s^3/4+s^2 S-s S^2+S^3/3=u(1+3^h U).                 \tag{1}
$$
At $U=0$, cubing modulo nine shows that the three values have
equal nonzero residues modulo three. In particular $s(0)$ is a unit,
while $a(0),S(0)$ vanish modulo three. Here and below the argument
zero refers to the substituted variable $U$.

If the three polynomials are integral at weight $1/2$, then $S$ has
valuation at least $1/3$ by (1) and therefore at least $1/2$.
Reduction modulo the maximal ideal gives
$\bar s(\bar a^2-\bar s^2)=\bar u$, forcing $\bar s$ constant and
$\bar a=0$. At weight $1/2$ in (1) only the terms $s^2 S$,
$S^3/3$ and the linear term on the right can contribute. Indeed
the nonconstant part of $s$ has valuation at least $1/2$, and its
mixed cube terms have an extra factor three. Thus the reduction $J$
of $S/3^{1/2}$ satisfies
$$
                   J^3+\bar s^2 J=\bar u U,
$$
which is impossible by degree. The minimum $h$ exists, since the
constant values are integral, and is a rational number greater than
$1/2$ by the finitely many coefficient conditions. At least one
nonconstant coefficient is a unit at this minimum.

Now take this $h=p/q$. We use compatible rational powers of three.
Let $P,M$ be the reductions of $s,a$ and $H$ the reduction of
$S/3^{1/3}$. All reductions here have coefficients in $\mathbb F_3$.
As before $v(S)\ge1/3$. The equation becomes
$$
             M^2 P=(P-c-H)^3,\qquad c=-\bar u\ne0.             \tag{2}
$$
If $H=0$, the preceding constant-product argument forces all three
reductions constant. Thus $v(S)=1/3$ and $3\mid q$. The exponents
of $P,M$ are multiples of $q$, whereas those of $H$ are congruent
to $i=\epsilon q/3\bmod q$, with $\epsilon=1$ or $2$. In particular
$M\ne0$ by (2), and $M(0)=0$ so $M$ is nonconstant.
The polynomial $a$ has a unit coefficient of index $j\ge q$ after
substitution. Before substitution, its corresponding Taylor coefficient
about $T_0$ has valuation $-j(1+h)$. Since $T_0$ is integral at three,
an ordinary coefficient has valuation at most this value.

Also $M,P$ are coprime. In the variable $w=U^q$ write $P=P_0(w)$,
$M=M_0(w)$ and $H=U^i H_0(w)$. Then
$$
   P_0(M_0^2-P_0^2)=\bar u-w^\epsilon H_0(w)^3 .
$$
The right side is squarefree by differentiation, since $\bar u\ne0$.
This excludes any common factor of $P_0,M_0$ and hence of $P,M$
by substituting in a Bézout identity.

## Exponents coming from norms

Each of the three pair sums is a nonzero constant times the norm of
a polynomial $g(t)$ under $t^3=T$. Indeed a pair sum divides
$T-z(T)^3$ for the corresponding remaining coordinate $z$. Over each
root $\beta$ of the pair sum use the root $z(\beta)$ of $t^3=\beta$
with the same multiplicity to define a monic $g$. Galois invariance
gives rational coefficients and $N(t-z(\beta))=T-\beta$.

Write $g=g_0(T)+t g_1(T)+t^2g_2(T)$ and use the shifted Gauss
valuation. The terms of
$$
          N(g)=g_0^3+Tg_1^3+T^2g_2^3-3Tg_0g_1g_2
$$
have minimum weight $3b$ for $b=\min_j(v(g_j)+j/3)$. To see there
is no cancellation, an active term of $g_j$ at exponent $r$ has
$v(\text{coefficient})\equiv rh\bmod1$ and
$v(\text{coefficient})+j/3=b$. The possible $j$ is therefore unique
for each $r$. Each active pure cube contributes at exponent $3r$
and all mixed terms and contributions from the shift in $T$ are
strictly heavier. In fact all coefficients at exponents not divisible
by three have valuation at least $3b+\min(1,h)$.

Each pair sum has weight zero, since all three coordinates are
integral and the pair sums at $U=0$ are units. Thus the same
support bound, with threshold $\min(1,h)>1/2$, holds for $s,a,S$
by expressing them as linear combinations of the pair sums using
halves. In particular the exponents of $H$ are divisible by three,
so $9\mid q$.

## Deflating the variable

Discard in $s,a,S$ all terms whose exponents are not divisible by
three, and write the resulting polynomials in $W=U^3$. Denote
them by $s_1,a_1,S_1$ and their reductions at weights $0,0,1/3$
by $P_1,M_1,H_1$. The identity (2), the coprimality and the
nonconstant $M_1$ persist in this variable. Equation (1) gives
$$
 s_1 a_1^2-s_1^3/4+s_1^2 S_1+S_1^3/3
                    = u \quad\text{up to weight strictly above }1/3 .
$$
Indeed the discarded terms have valuation greater than $1/2$.
For $S^3/3$ the cube of such an error has weight greater than
$3/2-1=1/2$, and the mixed terms have no denominator.

Differentiation in $W$ cannot decrease valuation. Consequently the
derivative of $s_1a_1^2$ has weight at least $1/3$ and its reduction
at that weight is $-P_1^2 H_1'$. This derivative is divisible by
$a_1$, of weight zero, so $M_1\mid P_1^2 H_1'$.
If $27\nmid q$, the exponents of $H_1$ are all congruent to
$d=\epsilon q/9\not\equiv0\bmod3$. Then $W H_1'=d H_1$,
so $M_1\mid H_1$ by coprimality.

## The residue obstruction

This last divisibility is impossible. The argument works over any
field of characteristic three. Suppose
$$
           A^2P=(P-c-H)^3,\quad A\mid H,\quad c\ne0,\quad\deg A>0.
$$
Divide $P-c-H=R+AQ$ with $\deg R<\deg A$. Then
$$
             R^3=A^2(R+c+A L)
$$
for a polynomial $L$. The degree of the left side forces $L=0$.
Also $R+c$ cannot vanish. But $\deg(R+c)\ge\deg R$ when $R+c$
is nonzero, contradicting this last identity. The case $R=0$
also gives an immediate contradiction.

The Lean theorems GRArtin.obstruction and GRArtin.differential check
this argument and the Euler derivative step. Their axiom checks use
only propext, Classical.choice and Quot.sound. The case $27\mid q$
survives these arguments, as $H_1'$ then vanishes.
