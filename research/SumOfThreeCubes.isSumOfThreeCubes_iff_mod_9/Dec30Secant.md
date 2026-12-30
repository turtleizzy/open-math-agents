# Inverting the rotated secant

The [rotated quintics](Dec30QCSix.md) permit every rational parameter
\(y\) and rational rescaling \(t=n\alpha^3\). At an integer triple one
can test the whole family by a finite calculation. The image in every
order misses a residue class of triples over **each** level modulo 17.
This gives a limitation on prescribing a triple. It leaves open whether
the family produces at least one integral triple for a given level.

## Input recovery

Write the ordered output as \(X,Y,U\), set \(s=X+Y,\ l=X-Y\), and
let \(n=X^3+Y^3+U^3\). For the [earlier secant](Dec26GURotateSecant.md)
denote the input pair sum by \(g\), the pair product by \(b\), and
the input third coordinate by \(z\). The variables are rational.
In [the quintic](Dec30SecQuintic.lean) the unscaled inputs are \(g=y\),
\(z=-1\), \(b=(y^3-1-t)/(3y)\). At scale \(\alpha\), the input
third coordinate is \(-1/\alpha\).

Assume \(s\ne0\), put \(m=z^3\), and set \(b=(n-Uz^2)/s\).
Every incidence forces the following [degree-nine equation](Dec30SecFiber.lean).
\[
\begin{aligned}
 0={}&2(n-Uz^2)^2\big((5n+4m)Uz^2+n(4n+5m)\big)\\
    &+s^3(m-n)(n+2m)(2n+m)+9ls^2nm(n+m).                  \tag{1}
\end{aligned}
\]
For integer outputs and \(z=a/d\) in lowest terms, the missing first
and eighth powers give the [stronger endpoint conditions](Dec30SecDivisors.lean)
\[
                 a^2\mid 2n^3(4n-s^3),\qquad
                 d^2\mid 2(s^3+4U^3).
\]
[The second endpoint](Dec30SecEndpoints.lean) cannot vanish, by
descent at two. If the first vanishes then \(n\) is zero or \(s\) is
even and \(n=2(s/2)^3\), so the two-cube problem at this level is already
settled.

Here is the check at each possible \(z\). We can assume \(n\ne0\)
and \(m+n\ne0\). The second condition holds for every rational \(z\)
if \(n\) is a noncube. Write
\[
 C=b^2s^2-2bs(m+2n)+3n(m+n),\qquad
 A=s\big(-3blm+b(m+2n)s-2(m^2+mn+n^2)\big).
\]
* If \(C\ne0\), the only possible \(g\) is \(A/(2C)\).
  If \(b\ne0\), (1) already suffices here. When \(b=0\), check
  this \(g\) directly in the equations below.
* If \(C=0\), one has \(b\ne0\). Require \(A=0\) and
  \[
        (m+2n-bs)^2-2b\big((m+2n)s-6b^2-3ml\big)=q^2,\qquad q\in\mathbb Q.
  \]
  Take \(2bg=q-(m+2n-bs)\), allowing either sign of the square root.

To verify, the [three residuals](Dec30SecElim.lean) for the secant are
\[
\begin{aligned}
 G &=g^3-3bg+m-n,\\
 S &=(3b^3-b^2g^2+bg(m+2n)-m^2-mn-n^2)s-3gn(n+m),\\
 L &=(2n+m-2bg)s+2bg^2+2(2n+m)g-6b^2-3ml .
\end{aligned}
\]
Then \(A-2Cg=2S+bsL\). The right side of (1) equals
\(s^2(-3n(n+m)L-2(bg+m+2n)S-2b^3sG)\).
On the output surface, substitution gives \(2C^2 L=0\) at a root
of (1) satisfying \(A=2Cg\). This proves the
[ordinary inversion](Dec30SecInverse.lean), and completing the square
in \(L=0\) gives [the exceptional test](Dec30SecBranch.lean).
For the rational quintic itself retain only nonzero \(z\), use
\(\alpha=-1/z,\ y=\alpha g\), and verify the defining fractions
including nonvanishing denominators.

## A missing residue at each level

Let \(n\ne0\), and set \(w=z^3/n\). Dividing the right side of (1) by
\(n^3\) gives [a second equation](Dec30SecLift.lean)
\[
\begin{aligned}
 0={}&2(4n-s^3)-6Uz^2\\
    &+(9ls^2+10n-3s^3-12U^2z-12Uz^2)w\\
    &+(10U^3+9ls^2+3s^3-6U^2z)w^2+2(s^3+4U^3)w^3.
\end{aligned}
\]
At any prime not dividing \(2(s^3+4U^3)\), both \(z,w\) are integral
locally. For \(z\) this follows from the endpoint calculation. For \(w\),
clear denominators and use the unit leading coefficient.
[Reduction](Dec30SecReduce.lean) therefore gives both this equation
and \(z^3=nw\) in the residue field, even when the level reduces to zero.

Over \(\mathbb F_{17}\) take \((1,3,5)\) at level zero and
\((1,2,11)\) at level 14. [Finite checks](Dec30SecClasses.lean)
exclude the two equations simultaneously in **all six orders**, with
both \(s\) and the leading coefficient nonzero in each order.
Every other nonzero level follows by scaling the second triple
because cubing permutes this field.

For every signed \(n\) outside \(4,5\bmod9\) we can fix the excluded
residue class corresponding to \(n\bmod17\). It still admits solutions
at level \(n\) modulo every positive integer. [Lift](Dec30SecHensel.lean)
the first coordinate, which is a unit at 17, and [combine](Dec30SecAvoid.lean)
with the congruences at other primes. Increasing that coordinate
by multiples of \(17M\) gives [arbitrarily large levels](Dec30SecLarge.lean)
equal to \(n\bmod M\) and triples outside the secant in all orders.
[The final statement](Dec30SecGaps.lean) covers the two rational
parameters of the rotated quintics. It makes no assertion about other
triples of the same level.
