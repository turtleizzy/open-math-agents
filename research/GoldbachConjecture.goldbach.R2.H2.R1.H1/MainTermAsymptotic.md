# The signed Goldbach main term at large even inputs

The catalogue asks whether the signed main term exceeds one for every even integer above 50,000. The asymptotic theorem proves this inequality for every sufficiently large even integer, with a single threshold valid for all such inputs. The threshold is existential. A separate verified computation covers every even input through 100,000,000. To deduce the complete catalogue inequality from these results, one still needs a proof that the finite and asymptotic ranges meet.

Write \(D=\lfloor\sqrt{n/\lfloor n^{1/4}\rfloor}\rfloor\), where the division inside the square root uses the natural-number quotient. The signed main term is

\[
-\sum_{\substack{1\le d\le D\\(d,n)=1}}
  \frac{\mu(d)\log d}{\varphi(d)}.
\]

The proof first treats the fixed coprimality parameter 2. Partial summation of the quantitative prime number theorem gives a summable error for the harmonically weighted von Mangoldt function. Möbius inversion and summation over dyadic intervals yield the two limiting Möbius sums. Absolute convergence of the convolution with the fixed kernel then gives a limiting mass of at least \(9/8\) and a coefficient error tending to zero after multiplication by \(\log D\). A uniform bound on the extra prime factors of an arbitrary even input transfers the strict margin above one to the catalogue expression.

The combined theorem uses the same even input in the main-term and progression estimates. For all sufficiently large even \(n\), the signed short-divisor sum is strictly greater than \(4n/5\). Its inner sum runs over primes \(x\le n-2\) coprime to \(n\) with \(d\mid n-x\), weighting each prime by \(\log x\). The proof uses the pinned Bombieri–Vinogradov theorem for the progression error. This statement leaves the other divisors in the full Goldbach reduction to be controlled.

## Reproduce the kernel check

The checker requires the project's pinned Formal Conjectures checkout with its built Mathlib and a local Bombieri–Vinogradov checkout at commit `7a1748306e026825ed6a5555516cc2f28989b2ac` with its Lake dependencies installed. The latter supplies `PrimeNumberTheoremAnd.MediumPNT` and `PrimeNumberTheoremAnd.Consequences` at commit `0f15a38c619298b5cd786d39a84dd4bb8997324c`. Both environments use Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

From the research repository root, set `BV_PROJECT` to the Bombieri–Vinogradov checkout and run

```sh
python3 research/GoldbachConjecture.goldbach.R2.H2.R1.H1/check_main_term_asymptotic.py \
  --root MainTermAsymptotic --build /tmp/goldbach-asymptotic --json /tmp/goldbach-asymptotic.json
```

The checker copies the research sources and the two original catalogue reductions into the build directory, compiles them in import order, and checks every printed axiom list. A fresh directory gives a clean local rebuild. A later invocation can select another root in that same directory. Reuse requires matching hashes for the local source, its imported local compiled modules and its own compiled output, under the recorded external dependency revision and binary hashes. The verdict JSON records the exact source closure, hashes, timings, and declarations for the selected roots. Supported intermediate roots include `MoebiusBaseLimits`, `BaseMoment`, `FixedMainLimit`, `FixedCoefficientLimit`, and `UniformTransfer`. Repeat `--root` to check several at once. The environment variables `OMA_REPO`, `OMA_FC`, and `ELAN_HOME` can identify checkouts and toolchains outside the workspace.

To check both the main term and the short-divisor conclusion, add the second root in the same directory.

```sh
python3 research/GoldbachConjecture.goldbach.R2.H2.R1.H1/check_main_term_asymptotic.py \
  --root MainTermAsymptotic --root ShortDivisorsAsymptotic \
  --build /tmp/goldbach-asymptotic --json /tmp/goldbach-short-divisors.json
```

For this second command, the checker also builds the weighted Bombieri–Vinogradov assembly and the imported reciprocal-totient, prime-power, and monotonicity lemmas from the pinned dependency. The local correction excludes primes dividing the input before the signed lower bound is assembled.

## Exact lower limit on the even inputs

Let

\[
G=2\prod_{p>2}\left(1-\frac{1}{(p-1)^2}\right),
\]

where the product runs over the odd primes. The lower limit of the signed main term along the even integers is exactly \(G\). The signed main term tends to \(G\) along the subsequence \(n=2^{k+1}\). The independently proved bound \(G\ge9/8\) gives a rational lower estimate.

For every fixed \(c<G\), the signed short-divisor sum exceeds \(cn\) for all sufficiently large even \(n\). In particular this holds for every \(c<9/8\). The threshold may depend on \(c\).

```sh
python3 research/GoldbachConjecture.goldbach.R2.H2.R1.H1/check_main_term_asymptotic.py \
  --root UniformMargin --root ShortDivisorMargin \
  --build /tmp/goldbach-asymptotic --json /tmp/goldbach-margin.json
```

The normalized signed short-divisor sum has the same exact lower limit,

\[
\liminf_{k\to\infty}\frac{\operatorname{shortSum}(2k)}{2k}=G.
\]

The pointwise absolute difference between the signed sum and \(n\) times its main term is bounded by the catalogue progression error. This error is \(o(n)\) on the even inputs. Applying both bounds along powers of two gives the matching upper bound for the lower limit. To check the pointwise error estimate and exact lower limit, run

```sh
python3 research/GoldbachConjecture.goldbach.R2.H2.R1.H1/check_main_term_asymptotic.py \
  --root ShortDivisorLiminf --build /tmp/goldbach-asymptotic \
  --json /tmp/goldbach-short-divisor-liminf.json
```

## Remaining finite intervals

Lean checks that there is a single finite upper endpoint M ≥ 100,000,000 for the three exact catalogue propositions. The main-term inequality remains to be checked for even n strictly between 100,000,000 and M. The progression-error and short-divisor inequalities have the corresponding interval strictly between 1,000,000 and M. The analytic arguments establish existence of M without specifying its value. After the separate finite and analytic builds, the standalone checker links the resulting libraries and verifies both equivalences. [Lean source](GoldbachFiniteExceptions.lean) · [Checker and invocation](check_finite_exceptions.sh) · [Axiom report](finite-windows-verdict.json)
