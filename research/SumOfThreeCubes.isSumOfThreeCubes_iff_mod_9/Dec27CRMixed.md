# Primitive congruences on a single irreducible monic plane

For each admissible nonzero integer \(n\), there is an arithmetic progression
of odd \(b>1\) with the following property. Fix **any** \(b\) in that
progression. For every positive modulus \(M\) there are arbitrarily large
positive coprime integers \(m,s\) with
\[
 f_b(m,s)=m^3+6b^4ms^2+B s^3\equiv n\pmod M,\qquad B=(1-b^6)/4.
\]
The polynomial \(f_b(T,1)\) is irreducible over \(\mathbb Q\). All these
values are sums of three cubes of primitive integer triples. Conversely,
the congruences for all \(M\) imply admissibility. For \(n=0\) the same
coverage holds on the reducible plane \(b=1\).

[Lean theorem](Dec27CRMixed.lean), namespace
`ThreeCubesResearch.CRMixed`, theorems `irreducible_progression` and `all`.

## The plane

Interchange the last coordinates of the second direction in the
[first diagonal pair](Dec27CRHesse.md), choosing the first parameter
equal to one. With \(C=(1+b^3)/2\) the resulting plane is
\[
 (X,Y,Z)=(m-b^2s,\ bm+Cs,\ s-bm-Cs),\qquad
 2bX+(3b^3-1)Y+(3b^3+1)Z=0.
\]
It satisfies \(X^3+Y^3+Z^3=f_b(m,s)\). Recovery by \(s=Y+Z,\ m=X+b^2s\)
gives primitivity and saturation. A rational zero with \(s=1\) would
have one coordinate zero by Fermat's theorem for exponent three, so the
other coordinates would be opposites. This contradicts the distinct
coefficients of the plane when \(b>1\). Thus the cubic has no rational
root and is irreducible.
[Identity and primitivity](Dec27CRMixedBase.lean) ·
[Irreducibility](Dec27CRMixedIrred.lean)

## Choosing b

For \(n\ne0\) the following finite CRT conditions suffice.

* At two take odd \(b\). For even \(n\), take \(b=1,3,7,5\bmod32\)
  respectively for \(n=0,2,4,6\bmod8\), so \(B\equiv n\bmod8\).
* At three take \(3\mid b\) if \(9\nmid n\), and \(b\equiv1\bmod9\)
  if \(9\mid n\).
* Take \(7\mid b\) if \(7\nmid n\).
* Take \(b\equiv1\bmod p\) for all \(p\ge5\) dividing \(n\).

[Progression](Dec27CRMixedPlan.lean)

## Lifting and combining

At two, odd \(n\) is a cube modulo every power of two. For even \(n\)
use \(f_b(4t,1)=B+8(8t^3+3b^4t)\). At three when \(9\mid n\) use
\(f_b(3t,1)=B+9(3t^3+2b^4t)\). In each case the polynomial inside the
parentheses has invertible linear coefficient and reduces to a linear
map over the prime field. Otherwise \(f_b(m,s)\equiv m^3-2s^3\bmod9\).
All six admissible nonzero residues occur with \(3\nmid s\). From
such a starting point
\[
 \frac{f_b(m,s+3t)-f_b(m,s)}9 =
 3Bt^3+(6b^4m+3Bs)t^2+(4b^4ms+Bs^2)t
\]
again reduces to an invertible linear map modulo three.
[Small primes](Dec27CRMixedSmall.lean) · [Lifting lemma](Dec27CRMixedLift.lean)

At \(p\ge5\) dividing \(n\) the pair \((0,1)\) is a simple root in
the first variable. For other \(p\ge5\), any pair giving the nonzero
residue can be rescaled by a common unit to arbitrary precision. Cubing
is bijective at five. At seven the form becomes \(m^3+2s^3\), and all
residues occur. For \(p\ge11\) use the finite-field
[binary cubic theorem](BinaryCubicSurjectivity.lean). A pure cube of a
linear form with leading coefficient one and zero quadratic term must
have the remaining two coefficients zero. But \(6b^4=0\) would imply
\(B=1/4\ne0\).
[Ordinary primes](Dec27CRMixedField.lean)

Finally combine the pairs modulo the prime powers of \(M\), retaining
the absence of common primes at \(M\). Take a sufficiently large
positive first coordinate, then avoid all its prime factors outside
\(M\) in choosing the second. The [CRT lemma](Dec27CRMixedCRT.lean)
works for any congruence-preserving function of two integers.

This removes all extra local conditions in the
[diagonal construction](Dec28Six.md). Existence of an **exact**
value at each admissible target remains open. In particular the
quantifiers give no bound on the input sizes in terms of \(M\).
