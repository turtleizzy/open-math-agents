# The signed Goldbach main term at large even inputs

The catalogue asks whether the signed main term exceeds one for every even integer above 50,000. The asymptotic theorem proves this inequality for every sufficiently large even integer, with a single threshold valid for all such inputs. The threshold is existential. A separate verified computation covers every even input through 100,000,000. To deduce the complete catalogue inequality from these results, one still needs a proof that the finite and asymptotic ranges meet.

Write \(D=\lfloor\sqrt{n/\lfloor n^{1/4}\rfloor}\rfloor\), where the division inside the square root uses the natural-number quotient. The signed main term is

\[
-\sum_{\substack{1\le d\le D\\(d,n)=1}}
  \frac{\mu(d)\log d}{\varphi(d)}.
\]

The proof first treats the fixed coprimality parameter 2. Partial summation of the quantitative prime number theorem gives a summable error for the harmonically weighted von Mangoldt function. Möbius inversion and summation over dyadic intervals yield the two limiting Möbius sums. Absolute convergence of the convolution with the fixed kernel then gives a limiting mass of at least \(9/8\) and a coefficient error tending to zero after multiplication by \(\log D\). A uniform bound on the extra prime factors of an arbitrary even input transfers the strict margin above one to the catalogue expression.

## Reproduce the kernel check

The checker requires the project's pinned Formal Conjectures checkout with its built Mathlib and a local Bombieri–Vinogradov checkout at commit `7a1748306e026825ed6a5555516cc2f28989b2ac` with its Lake dependencies installed. The latter supplies `PrimeNumberTheoremAnd.MediumPNT` and `PrimeNumberTheoremAnd.Consequences` at commit `0f15a38c619298b5cd786d39a84dd4bb8997324c`. Both environments use Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

From the research repository root, set `BV_PROJECT` to the Bombieri–Vinogradov checkout and run

```sh
python3 research/GoldbachConjecture.goldbach.R2.H2.R1.H1/check_main_term_asymptotic.py \
  --root MainTermAsymptotic --build /tmp/goldbach-asymptotic --json /tmp/goldbach-asymptotic.json
```

The checker copies the research sources and the two original catalogue reductions into the build directory, compiles them in import order, and checks every printed axiom list. A fresh directory gives a clean local rebuild. A later invocation can select another root in that same directory. Reuse requires matching hashes for the local source, its imported local compiled modules and its own compiled output, under the recorded external dependency revision and binary hashes. The verdict JSON records the exact source closure, hashes, timings, and declarations for the selected roots. Supported intermediate roots include `MoebiusBaseLimits`, `BaseMoment`, `FixedMainLimit`, `FixedCoefficientLimit`, and `UniformTransfer`. Repeat `--root` to check several at once. The environment variables `OMA_REPO`, `OMA_FC`, and `ELAN_HOME` can identify checkouts and toolchains outside the workspace.
