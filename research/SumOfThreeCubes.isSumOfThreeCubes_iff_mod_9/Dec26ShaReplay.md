# Independent replay of the finiteness theorem

Several [slice arguments](Dec26IntegerCoordinateBSD.md) use finiteness of the Tate–Shafarevich group to pass from Selmer information to rational points. The following check concerns this particular input. All the deductions applying it to sums of cubes still have their own verification status.

## Versions and scope

* [OpenAI mathematics repository at 25d68c0](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean) and its [comparison theorem](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaFiniteness/Comparator.lean).
* Lean 4.34.1 with [Mathlib at d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). The local project uses Lean 4.33.1. No compiled object crossed this version boundary.
* On 26 December 2026 a separate object directory received a source rebuild of the 4,946 OAI modules in the comparison theorem's import closure. Those sources contain 632,242 newline characters. They directly name 484 distinct Mathlib modules and 11 Lean modules outside the OAI closure. The dependencies of Lean and Mathlib were taken from their matching toolchain and build environment.

For each OAI module the check invoked the pinned Lean executable with one worker and auto-implicit variables disabled, providing the fresh object directory followed by the dependency search path. Each completed source was matched against its Git blob at the stated revision. The sorted source manifest had SHA-256
`d29488f847a6fcfddabe6beadd726d59464d67c8fb4d170bdf6c6cb36142711a`. To reproduce the manifest, for each source use the lowercase SHA-256 of the file bytes, two spaces, its repository-relative path beginning with `lean/OAI/`, then a line feed. Sort the rows by the path and hash their concatenation.

The replay completed all modules with exit status zero. A separate source scan of this closure found no placeholder proofs, explicit axioms or native decision proofs. The raw challenge statements outside the closure were excluded. The decisive axiom check was on the rebuilt comparison theorem at the end of the chain.

## End check

In that separate environment the following file compiled.

```lean
import OAI.NumberTheory.ShaFiniteness.Comparator
/-! Independent end type and axiom audit. -/
open WeierstrassCurve
theorem auditedSha (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    Finite E.tateShafarevich :=
  WeierstrassCurve.Affine.Rat.finite_tateShafarevich E
#check WeierstrassCurve.Affine.Rat.finite_tateShafarevich
#print axioms WeierstrassCurve.Affine.Rat.finite_tateShafarevich
#print axioms auditedSha
```

Lean reported the fully quantified type and the dependencies below.

```text
WeierstrassCurve.Affine.Rat.finite_tateShafarevich (E : Affine ℚ) [WeierstrassCurve.IsElliptic E] :
  Finite ↥E.tateShafarevich
'WeierstrassCurve.Affine.Rat.finite_tateShafarevich' depends on axioms: [propext, Classical.choice, Quot.sound]
'auditedSha' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The comparison theorem uses the continuous-cohomology definition of the group in the project at the pinned revision. This check does not verify any asserted rank formula, a two-descent calculation for a particular curve, or the general integer three-cubes claim. Those are distinct mathematical statements.
