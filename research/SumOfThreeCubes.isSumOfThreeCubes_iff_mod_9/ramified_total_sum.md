# Selecting a total coordinate sum

For a prescribed integer total $s=x+y+z$, put $a=s-x$, $b=s-y$, $c=s-z$. The identities $a+b+c=2s$ and $3abc=s^3-n$ give a finite divisor test whenever $s^3\ne n$. Enumerate signed divisors $a$ of $K=(s^3-n)/3$ and check whether the quadratic with sum $b+c=2s-a$ and product $bc=K/a$ has integer roots. The two mixed pairings both prescribe $s=w+d$. Allowing $s$ to vary gives the full three-cube equation. [Identity in Lean](RamifiedTotalSum.lean)

For $K\ne0$ the Weierstrass equation over the rationals is $Y^2+2sXY+KY=X^3$. The maps are $X=-ab$, $Y=a^2b$, $a=-Y/X$, $b=X^2/Y$, $c=-K/X$. A rational point with $XY\ne0$ gives the three desired integers precisely when these three quotients are integral. Its invariants are $c_4=16sn$ and $\Delta=K^3(9n-s^3)$. The three points at infinity on the original plane cubic give its rational subgroup of order three.

## A locally soluble progression

Suppose $n\equiv3\pmod9$. Choose the unique $z_0\in\{1,4,7,\ldots,25\}$ with $65+z_0^3\equiv n\pmod{81}$. The following conditions prescribe a single class of $s$ modulo 1890 by the Chinese remainder theorem.

| Modulus | Residue of $s$ |
| --- | --- |
| 2 | $n$ |
| 27 | $5+z_0$ |
| 5 | $n^3$ |
| 7 | $0,1,2,4,3,5,6$ respectively for $n=0,1,2,3,4,5,6$ |

Every sum in this progression admits an affine point over every $\mathbb Z_p$. At two take residues $(1,0,n-1)$. At five take $(n^3,0,0)$ for $n\ne0$ and $(1,-1,0)$ at zero. At seven use the triples $(1,-1,0)$, $(1,0,0)$, $(1,1,0)$, $(1,2,1)$ and their negatives. In each case some two squared coordinates differ. Thus a partial derivative after fixing the sum is nonzero, and Hensel's lemma applies.

At three take initial coordinates $1,4,Z$ with $Z=s-5$. The cube sum $65+Z^3$ is $n$ modulo 81. Select $B\in\{1,4\}$ whose residue differs from $Z$ modulo 9. Then $(B^2-Z^2)/3$ is a 3-adic unit. Replace $B,Z$ by $B+9t,Z-9t$. Subtracting $n$ from the new cube sum and dividing by 81 gives an integer polynomial with constant term $(65+Z^3-n)/81$, unit linear coefficient $(B^2-Z^2)/3$ and quadratic term $3(B+Z)t^2$. A simple root modulo 3 lifts. Negation transfers the entire progression to $n\equiv-3\pmod9$.

For primes $p\ge11$ consider $ab(2s-a-b)=K$. When $K=0$ modulo $p$ the triangle of lines has smooth affine points. When $K\ne0$ the plane cubic is geometrically irreducible. A putative line factor either lies at infinity (impossible) or has affine points where one of the three factors $a,b,2s-a-b$ vanishes. To avoid all three it would have to be parallel to all three lines over the algebraic closure. The three points at infinity are distinct and smooth. If the cubic is smooth, Hasse's bound gives at least $p+1-2\sqrt p>3$ projective points. Any singular point has $a=b=2s-a-b$, as follows by differentiating. When a singular point exists it is rational, has two distinct tangent directions over the algebraic closure (the quadratic term is proportional to $u^2+uv+v^2$), and its normalization is a rational curve over the residue field by projection from the node. Removing the three points at infinity and at most two preimages of the node leaves an affine smooth point. Hensel lifting treats both cases. Over the reals one can always solve $ab(2s-a-b)=K$ by taking $a$ sufficiently negative and solving the quadratic in $b$. This local argument is external to Lean. [Hasse's bound, Silverman, Theorem V.1.1](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf)

For $n=114$ the progression obtained by negating the one for $-114$ is $s\equiv-306\pmod{1890}$. At $s=-306$, $K=-9550910$. A PARI two-descent returns rank zero with rational torsion of order three. The only rational points are the three points at infinity, although affine points exist over every completion. Run **gp -q ramified_total_sum_rank.gp** for the rank, torsion and unconditional certification of the auxiliary number field. This excludes one sum for 114.

## The rational section obstruction

For every nonzero noncube $n$ the fixed-sum cubic has just its three points at infinity over $\mathbb Q(s)$. This geometric argument is external to Lean. Let $V$ be the smooth projective cubic $X^3+Y^3+Z^3=nT^3$ and write $H$ for its hyperplane class. Over $\overline{\mathbb Q}$ the 27 lines generate its Picard group. They are obtained by permuting the three variable pairs in $X+\zeta_3^iY=0$, $Z=\zeta_3^j\sqrt[3]{n}\,T$. Each set of nine lines splits into two Galois orbits of sizes 3 and 6. The first orbit sums to $H$ since it is cut out by $X+Y=0$, and the sum of all nine equals $3H$. Averaging over the finite Galois group therefore puts every rational curve class in $\mathbb QH$. Intersection with one geometric line shows its coefficient is an integer. [Colliot-Thélène and Loughran, geometric generation by lines](https://arxiv.org/abs/1704.05109)

The planes $X+Y+Z=sT$ have three distinct, simple, rational base points on $V$. Blow them up, with exceptional divisors $E_i$, to obtain the fixed-sum fibration with fiber class $F=H-\sum E_i$ and canonical class $-F$. The three exceptional curves give sections. Any further rational section would extend to a smooth copy of $\mathbb P^1$ and push down to a curve of class $mH$, $m>0$. Write $e_i$ for its multiplicities at the base points. Intersecting its strict transform with $F$ gives $\sum e_i=3m-1$. The tangent plane at the $i$-th base point cuts three lines through it, with strict transform of class $H-3E_i$. Each such line is vertical since its fixed-sum value is a cube root of $n$. Nonnegative intersection gives $e_i\le m$. The multiplicities must therefore be $m,m,m-1$ in some order. The section then has self-intersection $3m^2-\sum e_i^2=2m-1$. Adjunction on the smooth rational section gives self-intersection $-1$, contradicting $m>0$. This excludes a rational formula across all $s$ for fixed noncube $n$. Special values of $s$ can still have affine rational or integral points. [Arithmetic last step](RamifiedTotalSum.lean)
