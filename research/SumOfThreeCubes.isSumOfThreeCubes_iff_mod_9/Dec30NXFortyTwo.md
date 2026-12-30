# Local cube classes when three divides the level exactly once

Consider primitive integral points of the [toric cubic](Dec30NXToric.md)
\[
                  A+B+C=n,\qquad ABC=D^3,\qquad D\ne0.
\]
Take any signed integer \(n\) with \(3\mid n,\ 9\nmid n\).

**Theorem.** There is a single integer \(s\) coprime to \(n\) and
a Zariski dense family of such points for which each of
\(sA,sB,sC\) is a cube modulo \(n^k\) for every \(k\ge1\).
If \(n\equiv\pm3\bmod27\), we can use \(s=1\).

Density means that infinitely many negative ratios \(D/C\) each
admit infinitely many negative ratios \(D/A\). We can also remove
any finite set of rational cube classes of \(A/C\) and retain this
density. The [Lean 4.33.1 theorems](Dec30NXFGrid.lean) are
`Toric.once_grid` and `Toric.signed_three_grid` in
`ThreeCubesResearch.NX` with only the standard axioms.

In particular \(A/C\) is a cube in every \(\mathbb Q_p\) with
\(p\mid n\), by compactness. This interpretation is on paper.
Whether one such ratio must be a rational cube remains open.
The theorem adds further levels to the [multiples of nine](Dec30NXFull.md).

## The degree forty-two identity

Choose a sign so the level is \(3w\) with \(w\equiv1\bmod3\),
and set \(V=w^2-w+1\). There are two fixed polynomials over the
rationals, \(f,g\), of degrees 17 and 21, satisfying
\[
                 g^2-V^2fg+w^3Vf^2=3w .
\]
The [checked coefficients](Dec30NXFortyTwo.lean) are given as
\(F=9f,\ G=9g\). The construction from a polynomial Pell equation
is explained below. Neither polynomial has integral coefficients.
Substitution of \(w=1+3t\) gives [integral polynomials](Dec30NXFData.lean)
in \(t\), with
\[
             f\equiv1,\qquad g\equiv w-2\pmod9 .
\]
For the primitive point take
\[
       A=w^3V f^2,\qquad B=g^2,\qquad C=-V^2 f g,\qquad D=-wV f g.
\]
The product identity is immediate. As \(V\equiv w\) and
\(w^3\equiv1\bmod9\), all three entries are congruent to \(w\)
modulo nine. Also \(F(0)=G(0)=-243\), so that
\[
             V f^2\equiv B\equiv -C\equiv 9^3\pmod w.
\]
See [residues](Dec30NXFResidue.lean). In particular \(B\) is
coprime to \(3w\), which gives primitivity.

Take \(s=w^2+(w-1)^2\), or \(s=1\) if \(w\equiv1\bmod9\).
Then \(s\equiv1\bmod w,\ s\equiv w^2\bmod9\) so \(sA,sB,sC\)
are all one modulo nine. They are cubes at all powers of three.
As \(3\nmid w\), a number congruent to a cubed unit modulo \(w\)
is a cube at all powers of \(w\). This applies to
\(sVf^2,sB,-sC\), and multiplying the first by \(w^3\)
does not change the conclusion. Now use the Chinese remainder
theorem. [Lifting](Dec30NXFCRT.lean) and [local conditions](Dec30NXFMatch.lean).

For \(w<0\), \(D/C=w/V<0\). For \(w>1\), we have \(w\ge4\),
\(A>3w\) and \(B>0\), so \(C<0,\ D<0\) and we use \(D/B<0\).
For \(w=1\) use \(4^3+4^3+(-5)^3=3\) instead.
See the [sign check](Dec30NXFSign.lean). Restore the sign of the
level by simultaneous negation. All the local conditions persist
in a [fixed congruence class](Dec30NXFStable.lean). Apply the
[two conics](Dec30NXToric.md) and the
[finite exclusion theorem](Dec30NXTGap.md).

## How to find the identity

This derivation is on paper. The final polynomials and the properties
used above are checked directly in Lean.

Write \(L=V^3-4w^3,\ \Delta=VL\). The continued fraction at infinity
of the square root of \(\Delta\) with positive leading term has a
convergent \(U/W\) satisfying \(U^2-\Delta W^2=1\).
One can reproduce it from the following partial quotients in order.
\[
\begin{aligned}
 a_0&=w^4-2w^3+3w^2-4w-1,\\
 a_1&=-(w^3-2w^2+3w-4)/6,&a_2&=6w,\\
 a_3&=-(w^2-2w+3)/18,&a_4&=18(w-1),\\
 a_5&=(w+1)/18,&a_6&=6(w-2),\\
 a_7&=-V/6.
\end{aligned}
\]
Follow these by \(a_6,a_5,\ldots,a_1\). Use \(U,W\) from the first
column of the ordered product of the matrices with rows
\((a_i,1),(1,0)\).

Start from the [degree five point](Dec30NXDuo.md), ordered as
\[
        a=Vw^3,\qquad b=(w+1)^2,\qquad c=-V^2(w+1).
\]
Here \(d/c=w/V\). In the conic variables \(X=Lc-V^3(3w)\),
\(Y=V(a-b)\), multiply \(X+Y\sqrt\Delta\) by
\((U+W\sqrt\Delta)^2\). Write \(X',Y'\) for the new coefficients.
Reversing the linear transformation gives
\[
            C=\frac{X'+3wV^3}{L},\qquad
            A+B=3w-C,\qquad A-B=Y'/V.
\]
Factoring \(A/(w^3V)\) and \(B\) gives the squares of \(f,g\)
with leading coefficients \(1/9\) for both roots.
