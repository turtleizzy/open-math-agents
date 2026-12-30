# Changing the level by arbitrary even products of fresh primes

Take any finite list of mixed primitive [toric rows](Dec30NXToric.md)
at possibly different nonzero levels,
\[
             a+b+c=n,\qquad abc=d^3,\qquad cd<0.
\]
Fix any nonzero integer \(M\).

**Theorem.** There is one infinite set of primes \(T\), all
congruent to \(-1\bmod 72M\), with the following simultaneous
property. Let \(R\) be the product of any even number of distinct
members of \(T\). For each starting row we obtain another mixed
primitive row \((A,B,C,D)\) at level \(nR\) with
\[
       cD=dC,\qquad (A,B,C,D)\equiv(a,b,c,d)\pmod M,
       \qquad \gcd(ABC,R)=1 .
\]
If \(a,b,c\) were individually cubes modulo all powers of \(3n\)
then \(A,B,C\) are individually cubes modulo all powers of \(3nR\).
The same implication holds with any common multiplier \(s\) on
the two triples provided \((s,R)=1\). These local cube properties
give [dense grids](Dec30NXLocal.md) at the new levels, even after
any finite exclusion of rational cube classes of \(A/C\).

The Lean proof is [Block.extend](Dec30CBBlockExtend.lean) together
with [Seed.Fits.full](Dec30CBBlockMove.lean) in namespace
`ThreeCubesResearch.Bridge`. The printed dependencies are propext,
Classical.choice and Quot.sound. The result concerns integral rows
on the toric surface. Recovering an unrestricted integral solution
of the three-cubes equation still requires a global cube class.

## A squarefree family in the classes of twelve

There is an infinite set \(T\) as above such that **all** levels
\[
                 n=17859\prod_{p\in S}p,\qquad
         S\subset T\text{ finite},\quad |S|\text{ even}
\]
are squarefree, \(12\bmod27\), and \(3\bmod8\). They satisfy
\(3\mid\varphi(n/3)\) since \(17859=3\cdot5953\) and
\(5953\) is prime and one modulo three. They therefore fall outside
both totient tests at [six](Dec30NXSix.md) and
[465](Dec30NXBinary.md). Each level admits the individual local
grid, with an initial row on \(2D+C=0\). **No primitive row on that
conic has a global lift** at any of these levels, by the
[modulo eight obstruction](Dec30CBNextLift.md).
Each positive level also has a negative counterpart by negating the row.

For the proof use \(M=17859\) and
\[
             (38809,-1250,-19700,9850)
\]
as the initial row. These first three entries are one modulo nine
and the cubes of \(578,2678,714\) modulo \(5953\).
See [squarefree_levels](Dec30CBBlockExtend.lean).

## Simultaneous represented multipliers

We give the key [norm argument](Dec30CBBlockFamily.lean).
Given finitely many positive nonsquare discriminants \(\Delta\)
and a nonzero modulus \(K\), we obtain an infinite set of primes
\(p\equiv-1\bmod K\) such that for any even product \(R\) and any
of the discriminants there are integers \(x,y\) with
\[
      x^2-\Delta y^2=R,\qquad (x,y)\equiv(1,0)\bmod K .            \tag{1}
\]

Start with primes congruent to minus one modulo
\(8K\prod\Delta\), using Dirichlet's theorem. Each \(\Delta\)
has a square root \(r\) modulo every such prime \(p\).
Indeed two is a square since \(p\equiv7\bmod8\).
For the odd part \(a\) of \(\Delta\), quadratic reciprocity gives
\((a/p)=(-1)^{(a-1)/2}(p/a)=1\), using \(p\equiv-1\bmod a\).

For one \(\Delta\), compare \(u-rv\bmod p\) on the square
\(0\le u,v\le\lfloor\sqrt p\rfloor\). Subtraction of two points
gives a nonzero pair \(s_p,t_p\) with
\[
         s_p^2-\Delta t_p^2=k_p p,\qquad 0<|k_p|\le\Delta.
\]
Thin to an infinite subset with constant \(k_p=k\), then again
to one with constant residues of \(s_p,t_p\) modulo \(kK\).
For any pair of primes in this subset take
\[
     x+y\sqrt\Delta
          =-\frac{(s_p+t_p\sqrt\Delta)(s_q-t_q\sqrt\Delta)}k .
\]
The numerator before negation is \(kq\) modulo \(kK\).
Thus both coefficients are integral and the result equals one
modulo \(K\). Its norm is \(pq\). Repeat the thinning for the
other discriminants and multiply such pairs to obtain (1).

## The update on each conic

For each seed take \(\Delta=c^2-4ab\). This is positive since
\(ab<0\), and a rational square root would make \(1-4(d/c)^3\)
a rational square, excluded by Fermat's theorem in exponent three.
Choose \(K\) divisible by \(72M\) and by \(36nabc\) for every seed.
With \(x,y\) from (1) set
\[
 \begin{aligned}
        F&=x-(c+2b)y,&G&=x+(c+2a)y,\\
        (A,B,C,D)&=(aF^2,bG^2,cFG,dFG).
 \end{aligned}
\]
The [level identity](Dec30CBBlockMove.lean) is
\[
             aF^2+bG^2+cFG=(a+b+c)(x^2-\Delta y^2).
\]
Here \(F,G\equiv1\bmod K\). They are units at the new primes.
Indeed if \(p\mid R,F\), then
\[
        x^2-\Delta y^2=F^2+2(c+2b)Fy+4bny^2
\]
forces \(p\mid y,x\), contrary to squarefreeness. The argument
for \(G\) uses \(4an\). The seed entries are also units at these
primes, and the old congruences preserve primitivity at the primes
of \(n\).

At the old modulus, the two factors are one modulo \(9n\) and
are cubes at all powers of \(3n\). At the new primes cubing permutes
units since \(p\equiv2\bmod3\). Lift and combine by CRT to finish.
