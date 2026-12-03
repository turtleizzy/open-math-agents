# A fixed quadratic splitting field on every integral congruence neighborhood

Fix any integer $n\equiv\pm3\pmod9$. Then the following are equivalent.

1. $v_{13}(n)\ne1$.
2. There is a positive integer $C=C(n)$ such that, for **every** $M\ge1$, infinitely many distinct positive pairwise-coprime triples $(C,y,z)$ have $F(C,y,z)=n'\equiv n\pmod M$, and the **actual** monic pencil of the represented level $n'$, in coordinate order $(C,z,y)$, has splitting field exactly $\mathbb Q(\sqrt{-3})$.

One may also impose $n'\equiv n\pmod9$ for all $M$. For each fixed $M$ the triples can be taken on a single arithmetic progression in $y,z$. The parameter $C$ is independent of $M$. In particular the subfamily has a precise obstruction in the finite integral topology. The statement supplies positive represented levels approaching the prescribed integer in that topology, without bounding the ordinary difference $|n'-n|$.

Write
$$
 F(x,y,z)=x^3+y^3+z^3,\qquad Q(x,y,z)=4(x^2-y^2+z^2)-3(x+y+z)^2 .
$$
On the line $R+sV$ with $V=(1,-1,1)$, the residual quadratic after the root at $R$ has discriminant $-3Q(R)$. Thus an integer root with the prescribed splitting field has $Q(R)$ a nonzero integer square. A nonzero rational square which is an integer is an integer square. Permuting the last two coordinates recovers the original direction $(1,1,-1)$ and its monic polynomial in the total $T$. [Original pencil and positive prime levels](MonicDirectionEisenstein.md)

## Necessity at thirteen

Over $\mathbb F_{13}$, $F=0$ and $Q=c^2$ imply $c=0$ and either $z=0,\ x+y=0$, or $x=0,\ z+y=0$. In the first case write $y=-x+13v$, $z=13w$ integrally. Modulo $169$ one has $F=39x^2v$ and $Q=104xv$. In particular $8F=3xQ\pmod{169}$. A square $Q$ divisible by $13$ is divisible by $169$, and $8$ is a unit there. The second case follows by symmetry. Taking $M=169$ proves necessity. For example $17823=1^3+13^3+25^3=3\cdot13\cdot457$ is a represented hard level with this obstruction. The argument works for every ordering of an arbitrary representing triple. [Lean finite-field table and global divisibility implication](MonicDirectionThirteen.lean)

## Fixed local first coordinates at the small primes

Assume $v_{13}(n)\ne1$. At each prime $p\le200$ we produce a local triple on the **exact** level $n$ in $\mathbb Z_p^3$. At most one coordinate is nonunit, $Q$ is a nonzero square in $\mathbb Q_p$, and the rational ruling chart below is defined. The local first coordinate may differ from prime to prime.

* For odd $p\nmid3n$ use the everywhere unit-surjective, pairwise-coprime binary cubic $P$ of the [positive prime family](MonicDirectionEisenstein.md) to give $P=n/3$ over $\mathbb Z_p$. This also works at two when $n$ is odd and at three because $n/3$ is a unit there. The local points can be perturbed on $P=n/3$ to avoid $Q=0$ and any exceptional linear coordinate or chart locus. Indeed this cubic is smooth in characteristic zero and geometrically irreducible, since the binary cubic has three distinct roots and the level is nonzero. Every linear restriction is nonconstant or nonzero on this plane curve. The local inverse function theorem gives an arc on it, and each excluded affine line meets the curve in only finitely many points.
* For $5\le p\le200$ dividing $n$, with $p\ne13$, the [finite certificate](MonicDirectionSmallPlaces.lean) gives residues $x=1,y,z$ with $1+y^3+z^3=0$, $Q(1,y,z)$ a nonzero square, $y,z$ not both zero, and $(1+y)(2+4y+3z)$ a unit. Lift a unit coordinate from $y,z$ to solve $F=n$ and then lift the nonzero square root. These two nonvanishing linear factors ensure that the ruling parameter and its denominator can be chosen nonzero.
* For $13^2\mid n$, write $N=n/169$. Set $x=1$, $y=-1+169v$, $z=13w$. Now $F/169=3v-507v^2+28561v^3+13w^3$ and $Q/169=8v+w^2-1183v^2-78vw$. Pick $w$ so that $w^2+8N/3$ is a nonzero square modulo thirteen. For a nonzero shift this follows by factoring $b^2-w^2$ and choosing a factor outside the at most two choices making $b=0$. For zero shift take $w\ne0$. Lift $v\equiv N/3$ to solve $F/169=N$ using its unit derivative. Then $Q/169$ is a nonzero unit square. Within the same $w$ residue class one can avoid $1+y=0$, since that equality forces $(13w)^3=n$. The second linear factor $2+4y+3z$ is a unit.
* At two with $4\mid n$, use the ruling slope $l=-5$ and parameters $t$ odd and $u=2w$ from the variable ruling in the linked proof. This gives $x=-72t+10w$, $y=57t-8w$, $z=-33t+4w$. The last two coordinates are odd. One has $Q=(72t-10w)^2$ and $F/4=-55998t^3+22653t^2w-3060tw^2+138w^3$. The latter is $t^2w$ modulo two, with unit derivative in $w$ for odd $t$. Solve $F/4=n/4$ by Hensel and perturb $t$ among the odd integers in $\mathbb Z_2$ to avoid the exceptional linear loci. No affine line lies on this nonzero level: a homogeneous binary cubic constant and nonzero on an affine line is a scalar times a cube of a linear form, whereas this cubic factors modulo two as $t^2w$. Primitivity at two rules out a nonprimitive pure cube after reduction.
* At two with $n\equiv2\pmod4$, the [finite table](MonicDirectionSmallPlaces.lean) gives for each of the sixteen such classes modulo $64$ a triple $x$ even and $y,z$ odd with $F\equiv n\pmod{64}$ and $Q\equiv16\pmod{128}$. Holding $x,z$ fixed, lift the odd $y$ within its class modulo $64$ to give $F=n$. The change of $Q$ is divisible by $128$, as its derivative in $y$ is even. Therefore $Q/16\equiv1\pmod8$ is a unit square in $\mathbb Z_2$.

In the last case and in any case needing a generic chart point, with $F=n$ fixed one may perturb the point slightly on the smooth two-dimensional surface over $\mathbb Q_p$ to avoid $x+y=0$ and $2x+4y+3z=0$, retaining all the open integrality, unit and nonzero-square conditions. Neither plane contains this surface. The same reasoning permits choosing $y,z$ nonzero as field elements. This generic step uses the elementary fact that a nonzero regular function on an irreducible smooth variety over a local field cannot vanish on an entire open neighborhood of a smooth local point. It also follows by the inverse function theorem and the identity theorem for convergent power series.

At each such small prime the local first coordinate can vary over an open neighborhood while retaining an exact local solution with those conditions. Fix one of $y,z$ and solve for the other using its nonzero cube derivative over $\mathbb Q_p$. Nonzero squares form an open subgroup, so an actual nearby square root of $Q$ persists. All original integrality and unit conditions persist after shrinking. Choose one positive rational integer $C$ in these finitely many neighborhoods by CRT. Also take $C\equiv1$ at every prime $p>200$ dividing $n$, a further finite list. In particular $C$ is a unit at three and $3C^3\equiv n\pmod9$ if the first neighborhood is chosen sufficiently small there.

## Local points at every large prime for this one $C$

Fix $p>200$, let $k=n-C^3\pmod p$, and first suppose $k\ne0$. On the smooth plane cubic
$$
 E:\ Y^3+Z^3=kW^3
$$
form the degree-two cover by a square root of
$$
 H=4(C^2W^2-Y^2+Z^2)-3(CW+Y+Z)^2.
$$
It is geometrically integral. Otherwise $H/W^2$ is a square in the geometric function field of $E$. Its square root times $W$ then defines a regular global section of $\mathcal O_E(1)$, since its square is regular and $E$ is nonsingular. All global sections of $\mathcal O_E(1)$ come from plane linear forms, by restricting linear forms to the cubic. Thus $H=L^2$ on $E$, which would be an identity of quadratic polynomials since no nonzero quadric vanishes on a smooth plane cubic. For $p\nmid C$, the symmetric coefficient matrix of $H$ has determinant $-16C^2\ne0$. For $p\mid C$, one has $H=(Z+Y)(Z-7Y)$ with distinct factors. Both cases preclude a square.

The smooth projective normalization has genus at most four. In the degree-two extension only the at most six geometric points of $H=0$ on $E$ can ramify, since $W^2$ has even order. Riemann–Hurwitz gives the bound. The Weil lower bound is therefore $p+1-8\sqrt p$. Exclude $H=0$ and the five lines $W=0$, $Y=0$, $Z=0$, $CW+Y=0$, and $2CW+4Y+3Z=0$. Together they exclude at most $2(6+5\cdot3)=42$ points on the normalization. The lower bound exceeds $42$ for $p>200$. A remaining point has affine unit coordinates $y,z$ and a nonzero square root of $Q(C,y,z)$. Lift $z$ and the square root at their unit derivatives to get an integral solution for exact $n$. [Weil, Sur les courbes algébriques et les variétés qui s’en déduisent](https://excerpts.numilog.com/books/9782402625296.pdf)

If $k=0$, then $C$ is a unit since no prime $>200$ divides both $C$ and $n$. Over $\mathbb F_p$ take $z=-y$ and $y\notin\{0,-C,-2C\}$. This gives $Q=C^2$, both unit derivatives needed for lifting, and avoids both excluded chart lines. Thus all large primes supply exact local solutions for the one previously fixed $C$.

## Realizing the neighborhoods by actual integral triples

For a local point $R=(C,y,z)$ and $V=(1,-1,1)$ put $U=2R-3(C+y+z)V$, with $c^2=Q(R)$. Then $U_1^2-U_2^2+U_3^2=c^2$. Our exclusions ensure $U_1+U_2=2(C+y)\ne0$ and $U_2-U_1=2(2C+4y+3z)\ne0$. The local ruling coordinates
$$
 l=(U_3+c)/(U_1+U_2),\qquad
 t=(U_2-U_1)/(6l),\qquad u=U_1
$$
are therefore defined with $l\ne0$. Indeed $(U_3+c)(U_3-c)=(U_2-U_1)(U_2+U_1)$. They recover $U=(u,u+6lt,lu+3(l^2+1)t)$. At every large prime the denominators here are units; for the small primes the resulting parameter or slope may have denominators, although $R$ is integral.

Let $S$ consist of the primes $\le200$, and put $A=\mathbb Z[1/\prod_{p\in S}p]$. For the specified $M$, prescribe these local slopes to sufficient precision at $S$ and the primes dividing $M$. At any $p\mid C$ outside this union prescribe $l\equiv0\pmod p$. By elementary CRT after clearing a supported denominator there is $l\in A$ satisfying all those conditions and $l<-3$ in the real embedding. Use the rational row formulas in [the variable ruling](MonicDirectionEisenstein.md). They belong to $A$. The first row $(-9(l+1)^2/2,-(3l+5)/2)$ generates the unit ideal in $A$, since at an odd prime outside $S$ the two entries cannot both vanish. Therefore the equation $x=C$ has an $A$-point and all its $A$-points are parametrized by one $\lambda\in A$ along the primitive direction $(-X_u,X_t)$.

At each prime with a prescribed local triple, choosing $l$ sufficiently close to the local slope lets this *exact* $x=C$ line approach its given local parameters: one coefficient of the first row is nonzero over the local field, so solve for that parameter continuously while holding the other fixed. Open neighborhoods then guarantee $R$ integral, at most one nonunit, and $F(R)\equiv n\pmod{p^{v_p(M)}}$. This step only requires finite accuracy for $F$, as the assertion specifies. At each remaining prime $p\mid C$ the two minors with $x$ are units by $l\equiv0$, so exclude the single line parameter reducing to the zero vector. At any further $p\nmid C$ outside $S$, a common prime of $y,z$ must divide the numerator of the nonzero minor $-3(l+1)(l+2)/2$. The other two minors cannot both vanish there, since $l=-3$ would give $l^2+3l+4=4$. Thus at most one residue of $\lambda$ must be excluded at each of these finitely many primes. Use CRT once more in $A$ to meet the local neighborhoods and the remaining elementary exclusions. All parameters may be advanced along a positive integer period without disturbing these conditions.

The resulting coordinate values are in $A$ and are integral at every prime of $S$, hence are ordinary integers. Both $y,z$ increase along this arithmetic progression because the $xy$ and $xz$ minors are positive at $l<-3$. Their common denominator is one, and the local restrictions make all three coordinates pairwise coprime. The form $c=lu+3(l^2-1)t$ cannot vanish identically on $x=C\ne0$, so remove at most one member to get the exact splitting field. This finishes the implication from condition 1.

The proof also yields a simpler statement for an independently prescribed $C>0$ with $3\nmid C$: if $M$ has only prime factors $>200$ coprime to $C$, then one can approximate **any** prescribed $n$ modulo $M$ by such triples while keeping that $C$. Use just the large-prime argument and choose the integral slope $l\equiv7\pmod{12}$ as in the elementary prescribed-coordinate proof to handle the other primes. In this version the achieved residue modulo nine is $3C^3$.

The local tables, thirteen-adic order obstruction, the two auxiliary lifting polynomials and the global ruling identities are kernel-checked in the [small-place certificate](MonicDirectionSmallPlaces.lean), [thirteen-adic certificate](MonicDirectionThirteen.lean), and [ruling certificate](MonicDirectionEisenstein.lean). The covering-curve argument, Weil bound, local analytic deformation, CRT construction over $A$ and infinite assertion are paper arguments.
