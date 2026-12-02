# A two-square test for cancellation of 27

Write $D=d(u^2-3du+9d^2)$ and $n=w^3+D$. Then $27n=(u+3d)^3+(6d-u)^3+(3w)^3$. The following test takes a specified triple of integers $(u,d,w)$ and can recover an integral representation of $n$. For the residue $n\equiv3\pmod9$ the implemented branch uses $d\equiv1$, $w\equiv2$, and $u\not\equiv0\pmod3$. Negating the target and all coordinates transfers it to the opposite residue.

1. Recover each signed integer $J$ satisfying $24J^2=(2u-3d)^2+47d^2$. On the branch in the program $3\mid J$. This first equation is equivalent to $u^2-3du+9d^2=6J^2-5d^2$.
2. For each recovered root try $(a,h)=(J+2d,J+d)$ and $(J-d,J-2d)$. For $a\ne0$, test whether the following quotient is an integer square $v^2$ with $v\equiv a\pmod2$.

   $$
   \frac{4D-a^3+h^3+3h(2w-h)^2}{3a}.
   $$

3. A successful test gives $n=((a+v)/2)^3+((a-v)/2)^3+(w-h)^3$. When $a=0$, the pair cancels, which would require $n$ to be a cube. Cubes cannot have the two target residues considered here. Failure leaves open other integral representations.

The quotient comes from $4(X^3+Y^3)=(X+Y)^3+3(X+Y)(X-Y)^2$. The first square gives a four-cube seed $D=d^3+(J+d)^3+(-2d)^3+(d-J)^3$. Mordell used indefinite quadratic forms to generate four-cube representations with fixed pair sums. Here the pair sums come from the old numerator coordinates and the congruence restrictions preserve the division by 27. [Mordell, ICM 1936, vol. II, pp. 12–13](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM1936.2/ICM1936.2.ocr.pdf#page=28)

## Size of the proved family

For $d>0$, $d\equiv1\pmod3$, $J\ge3d$, $3\mid J$, and any first-square solution, the first pairing succeeds for unbounded positive $w\equiv2\pmod3$ at that fixed $(u,d,J)$. Write $r=2w-h$. Start at $(v,r)=(J,J-3d)$. A Pell unit $p+q\sqrt{ah}$ of norm 1, with $p\equiv1,q\equiv0\pmod6$, preserves the second-square equation under $(v,r)\mapsto(pv+hqr,aqv+pr)$. Such units exist since $ah\equiv2\pmod3$ is positive and nonsquare. Multiplication by $5+\sqrt{24}$ on $(2u-3d)+J\sqrt{24}$ also gives unbounded first-square inputs $u$ at each suitable fixed $d$. Taking every third iterate preserves the required residues and coprimality.

The initial conic has the polynomial parametrization $d=m^2-6k^2$, $u=-5m^2+36mk-48k^2$, $J=3m^2-13mk+18k^2$. If $m,k$ are coprime and $282\mid k$, then $u,d$ are coprime. The choices $m=1+719\cdot282 b$, $k=282^2 b$, $b\ge1$, give unbounded positive $d$ in the required cone. In quantifier order, above every $d$-bound there is a fixed $d$ allowing arbitrarily large $u$, each with arbitrarily large $w$ on this same branch. The old numerator pair $u+3d,6d-u$ is globally coprime. Consequently any rational polynomial in $(d,u,w)$ vanishing at every successful primitive input vanishes identically. The quantifiers allow $n$ to vary. They give neither a success proportion nor an integral representation for a prescribed target. [Primitive inputs and density](RamifiedMixedPrimitive.lean)

## The two pairings at seven

The first pairing excludes all targets $n\equiv2,5\pmod7$. For the second pairing and $n\equiv2\pmod7$, one must have $7\mid w$, $d^3\equiv-1$, $u\equiv5d\pmod7$, and $49\mid J-2d$. The factor 49 follows from $(2u-3d)^2-(7d)^2=24(J-2d)(J+2d)$. Negation gives the conditions for residue 5. Each target in either residue has a 7-adic solution of the alternate equations. Scale $d=1,u=5,J=2,w=0,X=3,Y=-2,n=19$ by the 7-adic cube root of $n/19$, obtained by Hensel lifting at $1$ or $-1$. This scaling makes a local statement at seven. [Kernel-checked exclusions and lifting](RamifiedMixedSeven.lean)

| Old parameters $(u,d,w)$ | $n$ | Integral output |
| --- | --- | --- |
| $8,1,17$ | 4962 | $16,-11,13$ |
| $1675,97,630135887$ | 250208835552782284707388560 | $592312192,-592311359,630135151$ |
| $386,-53,1399718411$ | 2742344589685604810441771028 | $1127626375,-1127626526,1399718509$ |

The last row has residue 3 modulo 9 and residue 2 modulo 7. Its old numerator pair is $227,-704$, and the alternate root is $J=-204$. Running `python3 ramified_mixed_selector.py` checks these identities by integer arithmetic. The basic criterion, Pell orbits, numerical examples, density and the seven-adic result are Lean theorems. [Implementation](ramified_mixed_selector.py) · [Basic criterion and explicit orbits](RamifiedMixedSelector.lean)

## A family in the combined target class of 114

Set $d=-1$. Start with $(U,J)=(13433,2742)$, where $U=2u+3$ and $U^2+47=24J^2$. Multiplication by $(5+\sqrt{24})^{24}$ preserves $U=35\bmod42$ and $J=12\bmod21$, providing unbounded primitive inputs $u$. For each $J$ use the alternate pairing $a=J+1,h=J+2$. Put $P=2J+3$, so $P^2-4ah=1$. Initialize $(v,r)=(J-3,J)$ and iterate $(v,r)\mapsto(Pv+2hr,2av+Pr)$. At every index $4+7k$, $7\mid r$. Indeed modulo 7 the seventh power of the matrix is $-I$ and the fourth iterate has second coordinate zero. The parity and 3-adic residues give $w=(r+h)/2\equiv7\pmod{21}$. Consequently $n=w^3-6J^2+5\equiv114\pmod{63}$. The output is $((a+v)/2,(a-v)/2,w-h)$, with arbitrarily large $w$ for each such $u$. This family contains targets with the same residues as 114 while $n$ varies. [Two independently unbounded inputs](RamifiedMixedTargetClass.lean)

The first fourth iterate gives $w=19871015785967378851$. The target $7846215012908017816791404028791121801406158471774768117672$ has output $(19874637587835780341,-19874637587835777598,19871015785967376107)$. The script checks the old and new triples directly.

Along each of these fixed $(u,d)$ fibers the cube-free parts of the positive targets are unbounded. Otherwise some fixed positive cube-free $A$ would occur infinitely often, giving $w^3-At^3=-D$ at infinitely many $w$. Here $D\ne0$. For $A>1$ this is an irreducible cubic Thue equation and has finitely many solutions. For $A=1$ the same finiteness follows from factoring the difference of cubes. This consequence uses Thue's theorem outside Lean. [Thue, *Über Annäherungswerte algebraischer Zahlen*](https://geodesic.mathdoc.fr/item/JRAM_1909__135_149305/)
