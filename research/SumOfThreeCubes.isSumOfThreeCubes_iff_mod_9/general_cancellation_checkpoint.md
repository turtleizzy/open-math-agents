# Sum of three cubes, 2 December 2026

The general conjecture remains open. The project checker accepted a Lean proof that reduces the original declaration to two assertions about integer representations. One removes $p^3$ from $p^3(27m)$ for a prime $p\equiv1\pmod3$. The other removes 27 from $27n$ when $n\not\equiv4,5\pmod9$. The locally checked file matches Git blob `7851dd4abd1c1ce99abd98a63136162472731816` in the public submission. [Lean reduction](https://github.com/turtleizzy/open-math-agents/blob/34906aa82daff833e5b0069f9d8d12b6d6fa3bdb/reductions/SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9.R2.lean) · [Reduction PR](https://github.com/lefttosolve2/open-math-agents/pull/166299)

| Modulus and target | Coordinates required | Guaranteed fraction of all congruence solutions | Equality cases |
|---|---|---:|---|
| $3^h,\ h\ge5$, target $27n$, admissible $n$ | All divisible by 3 | $1/7$ | Every $n\equiv3,6\pmod9$ |
| $p^h,\ h\ge4$, target $p^3n$, prime $p\equiv1\pmod3$ | All divisible by $p$ | $1/3$ | $p=7,\ n\equiv2,3,4,5\pmod7$ |

Both bounds include every depth indicated. For cancellation of an entire $p^e$ from the coordinates, the lower bounds are $1/(6e+1)$ at three and $1/(2e+1)$ at the split primes, at depths at least $3e+2$ and $3e+1$ respectively. [Proof at three](SharpThreeCancellation.lean) · [Proof at split primes](SharpSplitPrimeCancellation.lean) · [Equality at seven](SmoothPrimeCancellationSeven.lean) · [Prime powers](GeneralCancellationPowers.lean)

An explicit two-parameter family also admits genuine integral cancellation. For integers $r,s$ prime to three, set $u=3r+s$ and $v=3r-s$. The target $n=3(rs)^3u(u^2+72v^2)$ has the integral triple $rs(u-6v,u,u+6v)$. The construction provides another triple with cube sum $27n$ and a coordinate prime to three, and verifies the elliptic tripling relation. [Family and both cube identities](RamifiedTripling.lean) · [Fixed-target division tests](ramified_fiber_saturation.md)

For arbitrary $n$ the open step is to reach a divisible triple over the integers. An integer triple in that subset divides coordinatewise to give exactly the representation sought. Even imposing the full Brauer–Manin condition leaves an adelic point in the required subset for every admissible nonzero $n$. [Counting argument at three](cancellation_local_mass.md) · [Counting argument at split primes](split_prime_cancellation_mass.md) · [Adelic calculation and literature](adelic_cancellation_mass.md)

A further constraint applies to attempts to construct integer points with polynomial families. For $n\equiv 3,4\pmod7$, a nonconstant rational polynomial triple with constant cube sum $n$ and an integral specialization at a rational parameter must have a coordinate of degree at least 12. This argument uses a separate exhaustive finite-field computation in C++. [Argument and verifier](fixed_target_polynomials/degree_nine_mod_seven.md)

## Reproduce the verification

The new modules compiled individually in Lean 4.33.1. The aggregate audit checked 1,057 named declarations across the 360-module research build. Every printed dependency was among `propext`, `Classical.choice`, and `Quot.sound`. The reproduction script builds the modules from source and checks the dependencies against this list. [Reproduction script](check.sh) · [Lean axiom reports](lean-axioms.txt) · [Project checker verdict](reduction-verdict.json)

With the project’s pinned Formal Conjectures checkout available, run the following commands from the repository root. Set `OMA_FC` if that checkout is outside the project’s default `.oma/formal-conjectures` directory.

```sh
bash research/SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9/check.sh
bash tools/check.sh reductions/SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9.R2.lean /tmp/three-cubes-r2-verdict.json
```
