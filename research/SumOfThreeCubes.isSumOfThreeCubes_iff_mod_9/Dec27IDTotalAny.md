# Prescribing the exact incoming denominator, with independent points on one sum plane

Fix any nonzero integer $n\not\equiv\pm4\bmod9$ and **any** positive integer $D$. The two auxiliaries below select a rational plane through the affine origin. On every rational point of integer cube sum on this plane a fixed linear switch deletes exactly the gcd of $D$ with its common denominator. It preserves the coordinate sum as well. In particular the plane need not lose its last-three deletion property at levels $3,6\bmod9$.

Here are two existence results. The second varies the target by **one prime**.

1. We can choose the auxiliaries so that at **every completion** on the original level $n$, there is a local input with denominator exponents exactly those of $D$ and an integral output.
2. Fix any modulus $M_0\ge1$. With a single choice of the two auxiliaries there are
\[
                 \gg X^{2/3}/(\log X)^C
\]
distinct primes $p\le X,\ p\equiv1\bmod M_0$ with the following properties on level $np$. The first point $P$ has exact denominator $D$, the image $Q$ is integral, and they are independent on their smooth common sum-plane elliptic curve. The third collinear point $R$ has a fixed denominator $E>1$ coprime to $D$, independent of $p$. Thus $P+R=-Q$ is integral with a choice of boundary flex as origin. One can prescribe the exact exponents of $E$ at any finite list of primes $q\ge37$ prime to $nD$, with arbitrary positive exponents. Other prime factors of $E$ are allowed. All constants can depend on the fixed data.

The denominator and transfer identities, absence of rational boundary points, several local calculations, collinear formulas and cubic character calculations are verified in Lean. Local lifting, elliptic geometry and the analytic prime-values step are on paper. These results do not show that level $n$ itself has the required global input.

## The two scales

Write $P$ and $Q$ by their respective triples of complementary pair sums, with the same coordinate sum $S$. In other words a row $(A,B,C)$ represents the triple $(S-A,S-B,S-C)$, with $A+B+C=2S$ and cube sum $S^3-3ABC$. Take distinct coprime positive integers $L,M>1$, also coprime to $D$, and use
\[
\begin{array}{c|ccc}
 &A&B&C\\ \hline
 P& X/D& Y/D & D^2LMZ\\
 Q& LX & MY & Z .
\end{array}
\]
The plane conditions are
\[
      X+Y+D^3LMZ=2DS,\qquad LX+MY+Z=2S .                       \tag{1}
\]
Both cube sums equal
\[
                 F=S^3-3LMXYZ.
\]
For integral $X,Y,Z,S$ with $(X,D)=1$, $P$ has exact denominator $D$ and $Q$ is integral. [Lean transfer and exact-input theorem](Dec27IDTotalAny.lean)

Write $d=DL,\ e=DM$ and $(A,B,C)=(LX,MY,Z)$. Equation (1) is equivalently
\[
        A/d+B/e+deC=A+B+C=2S.                                \tag{2}
\]
For arbitrary rational parameters giving integer level, the exact law is
\[
                  D(Q)=D(P)/\gcd(D(P),D).
\]
Indeed a multiplier clears a point precisely when it clears any two of its complementary pair sums, by [the monic cubic argument](Dec27IDTotalSwitch.md). If $kD$ clears $P$, then $k$ clears $A,B$, hence $Q$. Conversely if $k$ clears $Q$, then $kX,kY$ have denominators dividing $L,M$ respectively, and $k(X+Y)$ is integral by (1). Coprimality forces both $kX,kY$ integral, so $kD$ clears $P$. [Lean denominator law](Dec27IDTotalAnyLaw.lean)

Over $\mathbb Q$ the binary cubic obtained by restricting $F$ to (1) has no nontrivial zero. Indeed Fermat for exponent three gives $S=0$ at any such zero and the product formula then gives $ABC=0$. In (2) the multipliers $1/d,1/e,de$ are pairwise distinct, so the remaining two coordinates vanish as well. This also proves irreducibility over $\mathbb Q$. [Lean boundary proof](Dec27IDTotalAny.lean)

## The third collinear point

Put $a=d-1,\ b=e-1,\ c=de-1$. The third row of complementary sums is
\[
       R=\left(-\frac{Ma^2X}{bc},-\frac{Lb^2Y}{ac},\frac{c^2Z}{ab}\right).
                                                                    \tag{3}
\]
The multipliers relative to $Q$ are
\[
      -\frac{ea^2}{dbc},\quad -\frac{db^2}{eac},\quad\frac{c^2}{ab}.
\]
Their product is one. They are obtained by adding one to the three entries of
\[
 \frac{c^2-ab}{abc}\,(1/d-1,1/e-1,de-1),
\]
so (2) proves collinearity and equality of sums. The level is unchanged. In particular $R$ has denominator dividing $|abc|$ for integral parameters in (1). This bound is coprime to $D$. [Lean identities](Dec27IDTotalThird.lean)

We will prescribe finitely many positive valuations of $D(R)$. Include an extra prime if needed so this list is nonempty. Once $d,e$ are fixed, the other valuations of $D(R)$ can be held constant just by tying the four integral parameters to their local values modulo sufficiently high powers of the finitely many primes of $abc$.

## Selecting the auxiliaries

In the local checks below we need $F=n$ on (1) with $X,Y,Z,S$ integral locally, $X$ a unit at each prime of $D$. We choose $L,M$ successively. Each is a product of one or two distinct large primes $\equiv2\bmod3$, outside the fixed set of primes dividing $2310nD$ or prescribed in (3). They can be chosen in any specified invertible classes at the fixed set. Indeed use one prime or two according to the desired sign modulo three, applying CRT and Dirichlet's theorem to the individual primes. Ensure the two products are coprime. Conditions below on $d,e$ at primes not dividing $D$ amount to invertible conditions on $L,M$.

The following choices are made simultaneously.

* For $p\mid D$, take $L\equiv1$. At two choose $M\equiv1\bmod4$ unless $n\equiv2\bmod4$, when $M\equiv-1\bmod4$. At three take $M\equiv1\bmod27$ if $9\mid n$ and $M\equiv-1\bmod27$ otherwise. Use the same moduli for $L$. At every $p\ge5$ of $D$ take $M\equiv 1\bmod p$ if $p\mid n$ and $M\equiv-1\bmod p$ otherwise.
* At two outside $D$ set $(d,e)\equiv(3,-3)\bmod32$ for $n\equiv2\bmod4$ and $(1,-1)\bmod32$ otherwise. At three outside $D$ use $(d,e)\equiv(1,-1)\bmod81$ if $9\mid n$ and $(1,4)\bmod81$ otherwise.
* Outside $D$ at seven take $(d,e)\equiv(3,-3)\bmod7$. At $p=5,11$ outside $D$ and every $p\ge13$ of $n$ outside $D$, take $(d,e)\equiv(-1,-1)\bmod p$.
* At the primes prescribed for $E$ use the conditions given below.

To address all remaining primes, first fix $L$, so $d$ is known. The normal in (2), in complementary coordinates, is
\[
        (\alpha,\beta,\gamma)=(1/d-1,\ 1/e-1,\ de-1).
\]
At primes with $de$ a unit, the product $(1+\alpha)(1+\beta)(1+\gamma)$ equals one. Consider primes $p\ge13$ outside the fixed set and outside $L$. Avoid a zero normal or triple-root binary reduction as follows. In the original coordinates the normal is $(\beta+\gamma,\alpha+\gamma,\alpha+\beta)$. A triple root would make the line a flex tangent to the Fermat cubic. Its flexes have one zero coordinate by the Hessian determinant, so up to permutation this demands $\alpha+\beta=0$ and $(\beta+\gamma)^3=(\alpha+\gamma)^3$. Together with the product condition this gives either the zero normal, or
\[
  \alpha^4+\alpha^2+1=\beta^4+\beta^2+1=9\gamma^4-3\gamma^2+1=0.
\]
Indeed if $\alpha\ne0$ then $\alpha^2+3\gamma^2=0$ and $(1-\alpha^2)\gamma=\alpha^2$. [Lean criterion](Dec27IDTotalFlex.lean)

It therefore suffices to examine the prime divisors of the numerator of the nonzero rational number
\[
               \alpha(\alpha^4+\alpha^2+1)(9\alpha^4-3\alpha^2+1).
\]
At each such remaining prime choose $e\equiv1$ if $d\ne1\bmod p$, and $e\equiv2$ otherwise. This makes exactly one of $\alpha,\beta$ zero, excluding both failures. These are just further invertible conditions on $M$. Primes eventually dividing $M$ are handled separately along with the primes of $L$.

## Local verification

All computations use ordinary Hensel lifting. Some chart identities and small-prime tests have [Lean proofs](Dec27IDTotalAnyLocal.lean). The [one-parameter switch](Dec27IDTotalSwitch.md) provides the referenced few finite computations.

**At primes of $D$.** Put
\[
 Z=\frac{2(1-DM)S-(L-M)X}{1-D^3LM^2},\qquad
 Y=2DS-D^3LMZ-X.                                                  \tag{4}
\]
All coefficients are integral locally. For $p\ge5$ dividing $n$, the reduced equation is $S^3+6SX^2=0$. Use $S=0,X=1$, a simple solution. If $p\ge5$ does not divide $n$, the reduction is $S^3-6SX^2+6X^3=n$. At $p=5,11$ choose $S=X$ a unit cube root. The seven-table in [TotalAnyLocal](Dec27IDTotalAnyLocal.lean) gives every nonzero value with $X$ a unit. At $p\ge13$ the binary form is separable with discriminant $-108$, so the genus-one projective cubic has at least $p+1-2\sqrt p>6$ points by the [Hasse–Weil bound](https://george-mitchell.github.io/documents/Weil_Conjectures_For_Curves.pdf#page=1). Omit the points at infinity and those with $X=0$, at most three each. Any point of nonzero value has some nonzero derivative by Euler's identity.

For $2\mid D$ use $X=1$. Equation (4) gives $Z$ even, $Y$ odd. For odd $n$ take $S$ odd and lift with unit derivative. For even $n$ put $S=2j$. Then $Z\equiv M-L\bmod4$ as a polynomial in $j$, so $F\equiv n\bmod4$ by our choice. In $(F-n)/4$ the coefficient of $j$ is odd and all higher coefficients are even. Indeed the slope of $Z$ in $j$ is four times a unit, and the slope of $Y$ is divisible by four. This gives a simple lift.

For $3\mid D,\ 9\mid n$, use $X=1,S=3j$. In (4), $Y\equiv-1\bmod3$ and $Z\equiv6j\bmod9$. Hence $F/9$ has integral coefficients and reduces to $2j$. If $3\mid D,\ 9\nmid n$, instead use $S,Z$ as the free parameters since $L-M$ is a unit. The choice $(L,M)\equiv(1,-1)\bmod27$ agrees modulo 27 with the [one-parameter form](Dec27IDTotalSwitch.md) $F_D(S,t)$ at $Z=-2t$, with $X\equiv S+t\bmod3$. The unit and valuation-one cases there give the required residues and a unit $X$. Simultaneous unit scaling gives exact equality because every 3-adic unit congruent to one modulo nine is a cube.

**At small primes outside $D$.** When $d,e$ are units and $d\ne e$ use
\[
 A=\frac{2d(e-1)S+d(1-de^2)C}{e-d},\qquad
 B=\frac{2e(1-d)S+e(d^2e-1)C}{e-d}.                               \tag{5}
\]
At two the denominator has valuation one, the numerators have even coefficients, and these coefficients after division agree modulo 16 with the reference choice. For $(1,-1)$ the level is $S^3+6SC^2$, giving all odd values by $C=0$ and all multiples of four by $C=1,S=2j$ after dividing by four and lifting with odd derivative. At $(3,-3)$ the value at $(S,C)=(0,1)$ is $546$, of valuation one, so scaling by a unit cube suffices for the remaining class. At three the coefficients after division agree modulo 27 with the reference. For $(1,-1)$ use $C=1,S=3j$ and divide by nine to obtain $2j\bmod3$. For $(1,4)$ the level is $S^3-24SC^2+60C^3$. At $(1,0),(1,-1)$ we get $1,7\bmod9$, with their negatives by negation. At $(3j,\pm1)$ the values are $9j\pm6\bmod27$. Choose the matching residue and scale by a unit cube.

At seven (5) reduces to the one-parameter form at $d=3$ under $C=-2t$. The [seven-table](Dec27IDTotalSmall.lean) supplies all seven classes with nonzero derivative. When $d=e=-1$ modulo $p\ge5$, (2) reduces to $A+B=0,\ C=2S$, with level $S^3+6SA^2$. This gives the same simple zero used in (4) for $p\mid n$ and every unit at $5,11$ by taking $A=0$. The linear equation is primitive modulo $p$, so the chart lifts.

**Primes of $L,M$ and an extra prime.** At each prime $\ell$ of $L$ use (4). The reduction of $F$ is $S^3$ and $n$ has a unit cube root by $\ell\equiv2\bmod3$. The reduced $Y=2DS-X$ and $Z=2(1-DM)S+M X$ are affine in $X$ with unit slopes. Choose $X$ to keep all three $X,Y,Z$ units. Lift using the $S$ derivative. At primes of $M$ interchange $L,X$ with $M,Y$. For the independence proof select an additional large prime $h\equiv2\bmod3$ prime to $nDLM(d-1)(e-1)(de-1)(de^2-1)$. At this prime use (4) with $X=h$. The reduction of $F$ is again $S^3$ and, for a unit $S$,
\[
        Z=\frac{2(1-e)S}{1-de^2},\qquad
        Y=\frac{2D(1-de)S}{1-de^2}\pmod h
\]
are units. This time $v_h(X)=1$.

**Prescribed primes of $E$.** For each chosen $q\ge37$ prime to $nD$ with desired exponent $j\ge1$, start with a solution $y^3+z^3=n\bmod q$ with $yz(y-z)\ne0$. Such a solution exists by the same Hasse–Weil bound, omitting at most three points each on the lines at infinity, $y=0,z=0,y=z$. The triple $(0,y,z)$ has $A=y+z,\ B=z,\ C=y$ all nonzero. Prescribe $d\equiv 1+q^j\bmod q^{j+1}$ and $e\equiv z/y\bmod q$. The triple satisfies (2) modulo $q$, and the coefficients in (5) lift integrally. By homogeneity at a nonzero value the level equation has a simple lift. In (3), $v_q(a)=j$, while $b,c,L,M,X,Y,Z$ are units. Thus the last two complements have valuation $-j$, giving exactly the prescribed denominator exponent.

**Other primes.** We have $p\ge13,\ p\nmid nDLM$ and the linear equation for the plane is primitive. Its binary cubic has no triple root by construction. If it has a double root the double and simple factors are both rational and independent, giving all units. In the separable case Hasse–Weil again gives an affine point. Lift by Euler's identity. At the real place the odd homogeneous form takes every value.

## Distinct prime cofactors and fixed denominators

Integral solutions of (1) form a saturated rank-two lattice. Choose an integral basis. It remains a basis of the solution module over each $\mathbb Z_p$, for example by Smith normal form. Let $G$ be $F$ on that lattice and $c_0>0$ its coefficient content. The local solutions show $c_0\mid n$. The primitive form $G/c_0$ is irreducible by the rational boundary exclusion.

Choose a translation pair and a common step $H$ divisible by $|n|^2M_0$, also divisible to sufficiently high powers by all fixed primes used in the construction. This includes the primes of $abc$ in (3), the prime $h$, and those of $DLM$. Choose the translation pair by CRT from the local solutions. Require $H/|n|$ divisible by every prime of $H$, which is ensured by the above choice. On the translated lattice the polynomial $G/n$ has integral coefficients, takes values $1\bmod M_0$, and takes unit values at every prime dividing $H$. At every other prime, $p\nmid nH$, the step is invertible and the local solution supplies a unit value. Thus $G/n$ is primitive after translation and has no fixed prime divisor. All marked valuation conditions persist on the entire lattice. In particular (3) has one fixed denominator $E$ on it.

The [Heath-Brown–Moroz translated binary cubic theorem](https://doi.org/10.1112/S0024611503014497) now applies with primitive binary form $\operatorname{sgn}(n)G/c_0$ and normalizing divisor $|n|/c_0$. Negate both search variables if necessary to orient the leading diagonal positively. This value is nonzero by the rational boundary exclusion. The shrinking-square estimate in Theorem 2 gives the asserted count up to $X$ as in [the one-parameter argument](Dec27IDTotalSwitch.md). The prime-values estimate is an external mathematical result. See also [the partial formalization](hbm_translated_formal_progress.md).

## Independence on the common sum plane

Put $K=ABC=LMXYZ$. At a prime $\ell$ of $L$ we have $v_\ell(K)=1$ and $S$ is a unit. Thus $K(8S^3-27K)\ne0$, so the curve is smooth. In the [total-plane model](total_sum_torsion_integrality.md)
\[
       x=-BC,\qquad y=Bx,\qquad y^2-2Sxy-Ky=x^3
\]
the rational boundary is $O,T=(0,0),T'=(0,K)$. The cubic character to $\mathbb Q^\times/\mathbb Q^{\times3}$ is the class of $y=-B^2 C$, extended by $1$ at $O$ and $1/K$ at $T$. Indeed on a nonvertical line $y=l x+m$ the product of the three ordinates is $m^3$ when $m\ne0$. If $m=0,l\ne0$, the product of the other two ordinates is $Kl^3$. A vertical line at $x\ne0$ gives product $-x^3$, and the boundary cases follow directly. The product on any line, including tangents, is therefore a cube, proving the character is a homomorphism. The coordinates come from a projective linear change since $x=-K/A$ and $y=-KB/A$, so collinear marks sum to the identity.

The valuation vectors modulo three on a prime of $L$, a prime of $M$ and the extra prime $h$, in that order, are
\[
             \chi(P)=(1,1,0),\qquad
             \chi(Q)=(0,2,0),\qquad
             \chi(T')=(1,1,1).
\]
These are independent. [Lean calculations](Dec27IDTotalCharacter.lean)

The rational three-torsion is generated by $T'$ since full rational three-torsion would make a primitive cube root of unity rational by the [Weil pairing](https://math.mit.edu/classes/18.783/2015/LectureNotes24.pdf#page=13). There is no rational nine-torsion because $T'$ has nonzero character. Every torsion character thus belongs to the span of $\chi(T')$. If $aP+bQ$ were torsion for some nontrivial relation, we could divide both coefficients by their gcd and still have a torsion linear combination. The three independent rows force both coefficients divisible by three, a contradiction. Thus $P,Q$ are independent, as are $P,R$ with $P+R=-Q$.

For each pole prime of either summand, no nonzero multiple of that summand can become integral on this sum plane, by the [formal-subgroup argument](Dec26GCTotal.md). This last observation concerns multiples of an individual point. The sum of the two marked points is already integral.
