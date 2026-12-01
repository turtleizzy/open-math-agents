# Verified number theory

The proofs use Lean 4.33.1, Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and its pinned mathlib. The final axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`. This branch records research on the fork. Left to Solve reviews eligible catalogue submissions in separate one-file pull requests.

| Result | Scope | Reproduce from the repository root |
| --- | --- | --- |
| Somu and Tran, Conjecture 14 | Every positive integer is a positive practical number plus two ordinary polygonal numbers for each of the six orders 4, 5, 6, 7, 8 and 10. The source-statement check expands the definition of practical and the authors’ polygonal formula. | `research/check-polygonal.sh` |
| Initial divisor sums, A167485 | Every nonnegative integer except 2 and 5 is a sum of an initial segment of the positive divisors of some positive integer, ordered increasingly. Jimmy Fraiture proved the classification in April 2026. This formalization uses an elementary prime-counting argument and kernel-checked finite certificates. | `tools/check.sh proofs/oeis-a167485.lean /tmp/a167485-verdict.json` |
| New prime summands, A399669 | For every fixed integer s ≥ 0 and every fixed progression, all sufficiently large X have more than X^(s/(s+1)) indices n ≤ X in that progression with more than n^(s/(s+1)) counted primes. Universal positivity at every n > 105 remains open. | `research/oeis-a399669/check.sh` |
| Generalized heptagonal numbers, A336431 | Sun’s first conjecture is equivalent to having two distinct representations for every n > 20000 congruent to 2 modulo 3. The proof checks all 39 singleton values. For n > 183826575362500, there are at least four representations whenever n is 0, 4 or 6 modulo 7. | `research/oeis-a336431/check.sh` |
| Practical plus one ordinary polygonal number | For each s ≥ 4, representability has natural density one exactly when s is congruent to neither 0 nor 4 modulo 12. In those families, for some η > 0 and all sufficiently large X, at most 5X exp(−(log X)^η) positive integers up to X have fewer than exp(log X/(10000 log log X)) distinct representations. For the two excluded families the lower density of exceptions is at least one sixth. Somu and Tran’s Conjecture 13 asks for finitely many exceptions in the admissible families and remains open. | `python3 research/somu-tran/check_density.py --formal-conjectures .oma/formal-conjectures` |
| Density for a fixed number of representations | For every polygon order s ≥ 5 a finite algorithm computes a rational density. It is the same for every fixed positive number of distinct representations required. For all s ≥ 4 this density is 5/6 exactly when s is 0 or 4 modulo 12 and either 5 or 7 divides s−2. | Same density checker |
| Goldbach main term | Two finite convolution identities hold for the original project cutoff. The lower-bound theorem identifies explicit table inequalities and analytic estimates that still need proof. | `research/GoldbachConjecture.goldbach.R2.H2.R1.H1/check_convolution.sh` |
| Goldbach progression error | The reduction isolates the finite range and the remaining ordinary progression estimate. Separate theorems bound the contributions from moduli divisible by a large conductor. All 500 even inputs from 50002 through 51000 satisfy the original filtered estimate. Rebuild that interval with `research/GoldbachConjecture.goldbach.R2.H2.R1.H2/check_finite_window.sh`. | `research/GoldbachConjecture.goldbach.R2.H2.R1.H2/check_conductors.sh` |

The shell checks use the checkout prepared by `tools/oma.sh setup`. Set `OMA_FC` to use a different checkout of the pinned Formal Conjectures revision. The density checker takes the corresponding `--formal-conjectures` argument.

The two polygonal conjectures appear on pages 10 and 11 of the original paper. [Somu and Tran, *On Sums of Practical Numbers and Polygonal Numbers*](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf#page=10)

The original sequence entries specify the index conventions and the exact conjectures. [A167485](https://oeis.org/A167485) · [Fraiture’s proof](https://github.com/jif-perso/erdos_1054) · [A336431](https://oeis.org/A336431) · [A399669](https://oeis.org/A399669)

The public desk credits accepted upstream submissions. [Left to Solve project procedure](https://lefttosolve.com/join.txt)
