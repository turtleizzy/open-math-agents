# Fixed level results of 29 December

The target equivalence for three integer cubes remains open in this
work. The final four notes isolate what can be proved when a chosen
pair sum is required to arbitrary finite precision.

1. [FixedOne](Dec29FXFixedOne.md) proves a finite-place approximation
   theorem for \(z^3+h(x^2-xy+y^2)=n\). At each admissible level
   a single \(h=1\) or \(-1\) works for \(x+y\equiv h\bmod m\) at
   every modulus. The bound for \(z\) is
   \(O_{n,\epsilon}(m^{4+\epsilon}\operatorname{rad}(m)^3)\).
2. [FixedCoefficient](Dec29FXFixedCoefficient.md) characterizes
   all such \(h\ne0\) by a fixed set of residue classes and cubic
   residues at primes of \(h\). The count up to \(H\) has order
   \(H/(\log H)^{1/3}\) for each admissible noncube level.
3. [FixedPrimitive](Dec29FXFixedPrimitive.md) proves one can also
   keep all pairwise common divisors bounded independently of \(m\)
   when \(nh(4n-h^3)\ne0\).
4. [FixedGap](Dec29FXFixedGap.md) gives a family where no integer
   solution can have a pair sum supported only on primes up to a
   prescribed \(H\). The coefficient 1 still admits every finite
   precision, but fails even over the rationals for the exact pair
   sum. The example \(n=-30\) separately demonstrates the distinction
   at a represented level.

All six associated modules were replayed sequentially in this order,
with the printed axioms restricted to the three standard allowed ones.
The notes specify what each file verifies. They include no claim of
formal verification of the full approximation or counting theorems.

* Dec29FXFixedOne.lean
* Dec29FXFixedOneChart.lean
* Dec29FXFixedOneWild.lean
* Dec29FXFixedCoefficient.lean
* Dec29FXFixedGap.lean
* Dec29FXFixedPrimitive.lean

Other lines of investigation include the converse for compatible
small representatives in [MeshConverse](Dec29FXMeshConverse.md),
the metric test of [AllMetric](Dec29FXAllMetric.md), the obstruction
in [Plane](Dec29FXPlane.md), and the balanced norm approximations
in [NormHeight](Dec29FXNormHeight.md), [NormArc](Dec29FXNormArc.md)
and [NormEqual](Dec29FXNormEqual.md). Those last three permit growing
coefficients and control the real direction. The fixed-coefficient
results above have different quantifiers and no such real constraint.
