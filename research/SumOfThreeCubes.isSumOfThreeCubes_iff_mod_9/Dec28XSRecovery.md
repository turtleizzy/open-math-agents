# Exact recovery from coherent dyadic congruences

For $T=(x,y,z)$ write $F(T)=x^3+y^3+z^3$. Fix **any** signed integer $n$. The following equivalence is checked in Lean as [exact_iff_short](Dec28XSShort.lean), in namespace ThreeCubesResearch.XS.

* $n$ is a sum of three integer cubes.
* There are integer triples $T_j$, one at each depth $j\ge 0$, with $\|T_j\|_\infty<2^j$, $T_{j+1}\equiv T_j \pmod{2^j}$, such that
  $$
     \forall r\in\mathbb N\ \exists M\in\mathbb N\ \forall j\ge M,\qquad
             2^{j+r}\mid F(T_j)-n.                                      \tag{1}
  $$

The right side only needs an arbitrary surplus of digits tending to infinity. It requires the **same** sequence for all $r$. For example, a guarantee of just $j+\lfloor\log\log j\rfloor$ digits at every sufficiently large depth would suffice. The absolute error is allowed to grow on the scale $2^{3j}$.

More generally [recover](Dec28XSRecovery.lean) drops the size bound, retaining just $T_{j+1}-T_j=2^j v_j$ with $\|v_j\|_\infty\le2$. The short signed bounds imply that condition by the triangle inequality and integrality. The reverse implication in the equivalence follows by taking the ordinary residue at small depths and the exact triple as soon as its entries fit.

## Proof of the sufficient direction

Write $P=(X,Y,Z)\in\mathbb Z_2^3$ for the limit. We have $F(P)=n$. For $j\ge r$, at two consecutive good depths, Taylor expansion and division by $2^j$ give
$$
            3v_j\cdot (X^2,Y^2,Z^2)\equiv 0\pmod{2^r}.
$$
The digits belong to a fixed finite set. For each digit violating the equation in $\mathbb Z_2$ some fixed precision detects that failure. Thus there is $J$ such that every digit from $J$ on is exactly orthogonal to $D=(X^2,Y^2,Z^2)$. Every linear relation on these increments persists at the limit. In particular the **integral** triple $U=T_J$ satisfies $D\cdot U=D\cdot P=n$. See [value, tangent and affine](Dec28XSLimit.lean).

We may assume $n\ne0$. If every late digit is zero, $P=U$ solves the problem. Otherwise choose a nonzero digit $v$ from this tail.

### All late changes on one line

Then $P=U+t v$ with $t\in\mathbb Q_2$ and the integral cubic $g(t)=F(U+t v)-n$ has a multiple root. If $f=F(v)=0$ the small entries give $v=(0,b,-b)$ up to permutation. The first coordinate of $P$ is integral, $Y+Z$ is integral and $Y^2=Z^2$. Either the pair cancels or both entries are ordinary integers, since $2Y=Y+Z$ and $Y\in\mathbb Z_2$.

For $f\ne0$, the multiple root is rational. Writing $g(t)=ft^3+3Bt^2+3Ct+E$, eliminate the cubic term and then the quadratic term. If $fC=B^2$ then $(ft+B)^2=0$ already. For $t=p/d$ in lowest terms, $d^2\mid f$. Indeed $Bt^2+2Ct+E=0$ gives $d\mid B$, then $ft^2+2Bt+C=0$ gives the result. Since $|f|\le24$, either $d\mid4$ or $d=3$. In the first case each entry of $P$ is a dyadic integer with rational denominator dividing four and hence an ordinary integer. In the second, $9\mid f$ forces all nonzero entries of $v$ to have the same sign by the short digit table. Then $D\cdot v=0$ over the rationals forces $P_i=0$ whenever $v_i\ne0$, and otherwise $P_i=U_i$. This is [line](Dec28XSLine.lean).

### Two independent late changes

Let $m=v\times w$ for two independent digits. Each $|m_i|\le8$. Since $D$ is parallel to $m$ and $D\cdot U=n$, we have
$$
            S D=n m,\qquad S=m\cdot U\in\mathbb Z\setminus\{0\}.
$$
Thus $X^2,Y^2,Z^2$ are rational. If a pair of cubes cancels, the remaining coordinate has rational square and nonzero rational cube, hence is rational and integral.

Otherwise $X^3,Y^3,Z^3$ are rational as well. For $x=X^3,y=Y^3,z=Z^3$ set $A=x^2,B=y^2,C=z^2$. Then $R=n^2+A-B-C=2(x+y)(x+z)$ is a nonzero rational and
$$
                   4R n x=R^2+4n^2 A-4BC.
$$
Apply this to every ordering and divide a nonzero cube by its square to see that all three original coordinates are rational.

Reorder so $m_1$ is of least nonzero absolute value. Then $Y/X$ is zero or a rational number of absolute value at least one whose squared numerator divides $m_2$. The numerator has absolute value at most two, forcing the denominator to be one. Likewise $Z/X$ is an integer of absolute value at most two. Hence $n=fX^3$ with $f\in\mathbb Z$, $0<|f|\le24$. The cube of the reduced denominator of $X$ divides $f$, so this denominator is at most two. Membership in $\mathbb Z_2$ makes it one. This is [plane](Dec28XSPlane.lean) with the common [denominator lemmas](Dec28XSArithmetic.lean).

## The quantifier obstruction

For every integer $n$, even $4$ and $5$, and every $r\ge1$, [fixed](Dec28XSFixed.lean) gives a coherent short sequence with
$$
              2^{j+2r}\mid F(T_j)-n \quad(j\ge 3r+1).                  \tag{2}
$$
For odd $n$, the theorem fixed_odd in the same module achieves
$$
              2^{j+10r}\mid F(T_j)-n \quad(j\ge 9r+1).                \tag{3}
$$
In both statements only one coordinate must vary after the starting depth. For (2) choose $B=0$ or $1$ to leave $n-B^3$ odd. Use the [unit lift](Dec27CRGreedyLift.lean) at exponent $3r$ to obtain $n=A^3+B^3+2^{3r}v$ with $v$ odd and $|A|\le2^{3r}$. Choose $u^3=v$ in $\mathbb Z_2$ by [Hensel lifting](PairSumFibers.lean). The short ordinary residues of $2^r u$ at depth $j\ge r$ have cubes correct to $j+2r$ digits by taking a difference of cubes. For (3) do two successive unit lifts at exponents $9r,6r$ to get $n=A^3+(2^{3r}b)^3+2^{15r}v$ and use residues of $2^{5r}u$.

The proof of (1) and both fixed-surplus theorems compiled with the pinned toolchain. Their printed axiom lists contain only propext, Classical.choice and Quot.sound. The general conjecture still requires a construction satisfying (1) on a single sequence whenever $n\not\equiv\pm4\bmod9$. The sequences in (2) and (3) may vary with $r$.
