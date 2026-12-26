# Effective lifting for the two quadrics

Use the Eisenstein ring \(E=\mathbb Z[\omega]\), with \(\omega^2+\omega+1=0\), and the free cubic algebra \(K=\mathbb Z[T]/(T^3-n)\). Write \(\theta\) for the class of \(T\). Write \(Q\) for the norm on \(E\), \(\langle a,b\rangle=Q(a+b)-Q(a)-Q(b)\) for its polarization, and \(a\wedge b\) for the determinant of the coefficient columns in the basis \(1,\omega\). In \(K\otimes E\) put
\[
 B=u+b\theta+c\theta^2,\qquad
 N B=u^3+nb^3+n^2c^3-3nubc .
\]
A bar fixes \(\theta\). Thus \(N\) is the cubic norm to \(E\), and
\[
 B\bar B=Q(u)+n\langle b,c\rangle+
   (\langle u,b\rangle+n Q(c))\theta+
   (\langle u,c\rangle+Q(b))\theta^2 .
\]

**[Theorem in Lean](Dec26LiftStrong.lean), ThreeCubesResearch.NormLift.lift.**
Suppose \(n,m\) are nonzero integers. Any solution of
\[
 \langle u,b\rangle+n Q(c)=1,\qquad
 \langle u,c\rangle+Q(b)=0                                      \tag{1}
\]
modulo \((24nm)^2\) lifts to an integral solution with all six coefficients preserved modulo \(m\) and \(b\wedge c\ne0\).

In particular there is no smoothness assumption on the supplied class at primes dividing \(6nm\). This gives a finite test for the existence of any integral solution of (1) in a given class modulo \(m\).

## Proof

Write \(T_0=6nm,\ L=(4T_0)^2,\ \Delta=b\wedge c\). A first step controls exactly how much of the determinant comes from primes of \(T_0\).

1. [Move the determinant](Dec26LiftPerturb.lean). Multiply \(B\) by
   \[
     1+4T_0 h(1+2\omega)(r\theta+s\theta^2),\qquad
     r=-3n\langle b,c\rangle,\quad s=4-6nQ(c).
   \]
   The perturbation has zero relative trace, so (1) still holds modulo \(L\). For the determinant the coefficient of \(4T_0h\) is
   \[
    r(2Q(b)-\langle u,c\rangle)+s(\langle u,b\rangle-2nQ(c))
      \equiv 4-27n(u\wedge c)\Delta\bmod L
   \]
   by (1). Write \(\Delta=ka,\ 16T_0=kd,\ \gcd(a,d)=1\). [Choose \(h\)](Dec26LiftPivot.lean) with \(\gcd(a+dh,T_0)=1\) by CRT. The new determinant is \(kj\), where \(j\equiv a+dh\bmod T_0\). Indeed \(L/k=dT_0\), so the second-order term disappears after division by \(k\) and reduction modulo \(T_0\). Thus \(j\ne0\) and \(\gcd(j,3mk)=\gcd(j,6n)=1\). The perturbation preserves the original coefficients modulo \(m\).

2. [Patch new primes](Dec26LiftGlobal.lean). Preserve the perturbed solution modulo \(3mk\), which divides \(L\). Modulo \(j\) take \(u=b=0\) and \(nQ(c)=1\), giving the correct determinant zero there. The latter [norm equation](Dec26LiftNorm.lean) is soluble at each prime \(p\mid j\) by intersecting two translates or scalings of the set of squares in \(\mathbb F_p\), using \(Q(x+y\omega)=(x-y/2)^2+3(y/2)^2\). To double the precision replace \(c\) by \(c(3-nQ(c))/2\), interpreting division modulo the new odd prime power. CRT gives a solution of (1) modulo \(D=3mkj\) with determinant \(kj\bmod D\).

3. [Lift the two columns](Dec26LiftColumn.lean). For each prime of \(D\), at least one of \(b,c\) is nonzero modulo that prime by (1). Choose \(v\) by CRT so \(b+vc\) is nonzero at every such prime. Lift that column to a primitive integral vector. For this, take any nonzero lift of its first coordinate, then lift the second coordinate avoiding divisibility by any prime of the first coordinate outside \(D\). With this primitive column fixed, change a lift of \(c\) by \(D\) times an integral column to get determinant exactly \(kj\), using Bézout. Undo the column addition.

4. [Solve for \(u\)](Dec26LiftRow.lean). The determinant of the two linear equations is \(3kj\). Both residuals on an arbitrary lift of \(u\) are multiples of \(D=3mkj\), hence Cramer's rule gives a correction divisible by \(m\).

## What this gives for three cubes

Let \(r,t\in E\setminus\{0\}\), \(Q(t)=P Q(r)\), and let \(C\in E\). Test (1) at precision \((24nmQ(t))^2\), together with
\[
                 rN B\equiv t C\bmod tm E .
\]
Lift \(B\) preserving coefficients modulo \(m Q(t)\). Then \(A=rN B/t=X+\omega Y\) for the lifted \(B\) is integral and congruent to \(C\) modulo \(m\). Put \(z=-Q(u)-n\langle b,c\rangle\). Since \(B\bar B=\theta-z\), taking norms gives the exact equation
\[
                 z^3+P(X^2-XY+Y^2)=n.
\]
If the two coordinates of \(C\) sum to \(P\bmod m\), we get \(X+Y\equiv P\bmod m\). In particular \(X^3+Y^3+z^3\equiv n\bmod m\). See [the norm lift](Dec26LiftProject.lean) and [the prescribed class theorem](Dec26LiftTrace.lean).

The missing condition for an exact triple from this construction is
\[
          (X+Y-P)(X^2-XY+Y^2)=0.
\]
[Applications at all admissible levels](Dec26LiftApplications.md) supply inputs to this test and an estimate on the linear factor. They use further arguments on paper.
