# Reduced denominators for 114

For every positive integer \(M\), every integer \(r\) coprime to \(M\), and every bound \(L\), there are integers \(D,x,y,z\) such that

\[
D>L,\qquad D\equiv r\pmod M,\qquad
x^3+y^3+z^3=114D^3,\qquad
\gcd(D,x)=\gcd(D,y)=\gcd(D,z)=1.
\]

Thus each of the three fractions \(x/D,y/D,z/D\) has positive denominator exactly \(D\) in lowest terms. Lean proves this with no analytic hypothesis. It leaves open whether one can take \(D=1\). [Formal statement](DenominatorClasses114.lean)

The proof uses nine explicit tangent pencils on the cubic surface. Their denominator forms are homogeneous binary cubics. For a specified unit residue, one pencil simultaneously attains that residue at 7 and at 9 whenever those primes are relevant. At every other prime the chosen pencil represents every unit. At a prime of good reduction at least 11, the finite-field argument handles both binary cubics with a linear factor and irreducible cubics. In the irreducible case the form is a finite-field norm restricted to a plane. For the remaining primes dividing the discriminant, explicit witnesses cover the unit cube classes. A scalar lift extends the representations to prime powers, and the Chinese remainder theorem combines both input coordinates. [Nine pencils](PrimeFamilies114.lean) · [Finite field argument](BinaryCubicSurjectivity.lean) · [Discriminant certificates](SplitBadPrime114.lean) · [Combined theorem](AllPrimeClasses114.lean)

Within each pencil, the two endpoint values show that each numerator varies relative to the denominator. Irreducibility then makes their polynomials coprime over the rationals. An integer resultant bounds all of their common factors at primitive input pairs. Enlarge the prescribed modulus by the product of these bounds, lift the target to a unit for that new modulus, and choose a primitive input pair. Holding one parameter fixed and moving the other through an arithmetic progression gives arbitrarily large positive denominator values and preserves the three coprimalities. [Resultant bound](CubicCancellation.lean) · [Primitive parameter lifts](PrimitiveCubicValues.lean)

A second Lean theorem gives the same conclusion with \(D\) prime under the explicitly stated translated-lattice prime-values theorem for irreducible binary cubics. For a general admissible integer \(n\), there is also a finite exceptional set depending only on \(n\). Every unit progression of modulus coprime to that set admits arbitrarily large prime twists \(np^3\) under the same hypothesis. [Prime denominators for 114](PrimeCoordinates114.lean) · [General targets](GoodPrimeProgressions.lean)
