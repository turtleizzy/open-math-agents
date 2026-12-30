# A complete local test on the slope −1/2 and a correction at one split prime

Let \(w\equiv4\bmod9\). A seed here means a primitive integral row
\[
 a+b+c=3w,\quad abc=d^3,\quad 2d+c=0,\quad d\ne0
\]
with \(a,b,c\) each cubes modulo \((3w)^k\) for **all** \(k\ge1\).
This definition places no restriction on which Pell orbit is used.

**Bounded criterion.** A seed exists if and only if \(w\) is odd
and there are nonnegative integers \(x,y\) satisfying
\[
 \begin{gathered}
    x^2-6y^2=3w,\qquad \gcd(x,y)=1,\qquad
    x^2\le12|w|,\quad 2y^2\le3|w|,\\
    x+2y,\quad 4y\qquad\text{both cubes modulo } w.
 \end{gathered}
\]
The Lean result is [iff_box](Dec30CBTuneExact.lean) in namespace
`ThreeCubesResearch.Bridge.Tune`.

**Prime support theorem.** Take a prime \(p=3k+1\) and \(r\in\mathbf F_p\)
satisfying
\[
 \begin{aligned}
  r^2&=6,& 2(r+2)&\ \text{is a cube},\\
  (1+2r)^k&\ne(1-2r)^k,&(5+3r)^k&\ne(5-3r)^k .
 \end{aligned}                                                       \tag{1}
\]
The four bases in the second line are required to be nonzero.
For example \(p=211,\ r=46\) works, with \(2(r+2)=9^3\)
in the residue field.

Let \(m\equiv4\bmod9\) be any signed integer divisible by \(p\),
coprime to \(667\), with **every other prime divisor** congruent
to five or twenty-three modulo twenty-four.
Then \(w=667m\) admits a seed. Arbitrary positive exponents of \(p\)
are allowed. The levels \(n=\pm2001m\) have a dense grid of
primitive toric rows with all three individual cube conditions
modulo every power of \(3n\), even with any finite set of global
cube classes of the ratio \(a/c\) excluded.
The [earlier totient condition](Dec30NXSix.md) always fails here
because \(p\mid w\) and \(3\mid p-1\).

The Lean results [Chosen.seed and Chosen.grid](Dec30CBTuneGrid.lean)
are specializations of the two-factor theorem `switched`.
The printed axiom lists contain only propext, Classical.choice
and Quot.sound. The global lift to three integer cubes remains open
in general.

## Obtaining the bounded test

The conic equation gives \(c^2=-8ab\). Primitivity forces \(a,b\)
coprime and exactly one of them odd, say \(a\). As \(a,-8b\) are
coprime with product a square, we have
\[
           (a,b,c)=\epsilon(f^2,-2y^2,-4fy),\qquad \epsilon=\pm1.
\]
Indeed \(a=\epsilon f^2\) implies \(f\mid c\), and
\(8\mid(c/f)^2\) forces \(4\mid c/f\).
Thus \((f-2y)^2-6y^2=\epsilon\cdot3w\). The negative sign
would give six modulo nine, impossible for this norm.

Write \(x=f-2y\). Then \(w\) is odd and \((x,y)=1\).
Conversely a primitive representation \(N(x,y)=x^2-6y^2=3w\)
for odd \(w\) gives \(f,4y\) units modulo \(w\).
The conditions on \(a,b\) force \(f,4y\) to be cubes there,
by \(a=f^2,\ -8b=(4y)^2\). Conversely these two unit cubes lift
at every power of \(w\) and give the desired conditions on all
three entries away from three.

The congruences persist under changing either sign of \(x,y\)
and under the Pell move
\[
      (x',y')=(5x+12y,2x+5y).
\]
For the sign of \(x\) use
\((x+2y)(-x+2y)\equiv-2y^2\bmod w\).
For the Pell move use
\[
      (4y)^2(x'+2y')\equiv(2f)^3,\qquad
      (4y)(4y')\equiv8 f^2\bmod w .
\]
The [residue table](Dec30NXSixTable.lean) makes all three entries
one modulo nine after at most two moves. This gives primitivity
and the local conditions at three, hence the seed.
[Two further conics](Dec30NXToric.md) give the grid.

For the bound take a pair with \(|y|\) minimal and make both
coordinates nonnegative. If \(2y^2>3|w|\) then the norm equation
gives \(2y<x<3y\). Apply the Pell move to \((-x,y)\) to obtain
\(|5y-2x|<y\), a contradiction. This also bounds \(x^2\).

## Choosing the signs of two norm factors

Start with a primitive representation of \(3m\) by the norm.
This exists by the [quadratic lattice argument](Dec30NXSix.md)
since six is a square at every prime of \(m\), hence at all powers
by lifting. Orient \(x\) so \(x\equiv ry\bmod p\).
Multiply \(x+y\sqrt6\) by the two factors
\[
                1\pm2\sqrt6,\qquad 5\pm3\sqrt6.
\]
Their norms are \(-23,-29\), so the new norm is \(3w\).
Primitivity persists because the three norms are pairwise
coprime. Modulo \(p\), multiplying by \(u+v\sqrt6\) preserves
\(x=ry\) and multiplies \(y\) by \(u+vr\).

Each sign choice in (1) gives two distinct values of the
\(k\)-th power among the three cube roots of unity.
The first pair must intersect the second pair inverted and
multiplied by \((4y)^{-k}\). Thus the new \(4y\) has \(k\)-th
power one, so is a cube. For the final implication,
\(X^3-a\) divides \(X^p-X\) whenever \(a^k=1\).
Also \(8(x+2y)=2(r+2)(4y)\) modulo \(p\).
This [corrects both residues](Dec30CBTunePatch.lean).
At all other prime divisors of \(w\), cubing permutes the units.
Lift and combine by CRT, and apply the criterion.
