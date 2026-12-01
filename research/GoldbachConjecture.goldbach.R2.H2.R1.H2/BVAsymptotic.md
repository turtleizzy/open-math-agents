# The asymptotic tail of the weighted Goldbach progression estimate

For every fixed natural number $k$, some $C_k>0$ bounds the catalogue's error by $C_k n/(\log n)^k$ for every sufficiently large even $n$. In particular, the exact proposed inequality with constant $1/5$ holds on an infinite tail. The proof gives an existential threshold. Establishing the catalogue statement for every even $n>50000$ also requires control of the finite interval before that threshold. [Catalogue reduction](https://github.com/lefttosolve2/open-math-agents/blob/fa8dd2e94d8ffad3d9167d7123d8c46a0325382b/reductions/GoldbachConjecture.goldbach.R2.H2.R1.lean)

## Checked statements

The three public statements are in the namespace `OMA.GoldbachProgression.BV`.

| Declaration | Statement |
| --- | --- |
| `weighted_error_log_saving` | For every natural $k$ there is $C>0$ with $E(n)(\log n)^k\le Cn$ for all sufficiently large even $n$. |
| `eventual_catalogue_H2` | The literal catalogue expression, including the coprimality of the prime, the $n-2$ endpoint, the nested integer square roots and the Möbius weight, is at most $n/5$ for all sufficiently large even $n$. |
| `finite_remaining_interval` | Some $N\ge10^6$ has the property that checking all even $50000<n\le N$ is equivalent to the full catalogue bound. |

The proof uses the stock Lean 4.33.1 kernel. The three declarations depend on `propext`, `Classical.choice`, and `Quot.sound`. [Lean declarations](BVProjectConclusion.lean)

## Contributions and derivation

Jonas Whidden's formalization supplies Bombieri–Vinogradov with an inclusive modulus cutoff, maximal endpoint and reduced residue classes. It centers the Mangoldt progression at the global sum $\psi(n)/\varphi(d)$. The PNT+ project supplies the quantitative estimate $\psi(x)-x=O(x\exp[-c(\log x)^{1/10}])$, which controls the cost of changing this center to $n/\varphi(d)$. The analytic inputs and Whidden's prime-power and reciprocal-totient lemmas are imported from the indicated sources. [Weighted Bombieri–Vinogradov theorem](https://github.com/kimihiro64/bombieri-vinogradov/blob/7a1748306e026825ed6a5555516cc2f28989b2ac/BombieriVinogradov/Assembly/WeightedBombieriVinogradov/Main.lean) · [PNT+ MediumPNT](https://github.com/kimihiro64/PrimeNumberTheoremAnd/blob/0f15a38c619298b5cd786d39a84dd4bb8997324c/PrimeNumberTheoremAnd/MediumPNT.lean#L3714) · [Prime-power error](https://github.com/kimihiro64/bombieri-vinogradov/blob/7a1748306e026825ed6a5555516cc2f28989b2ac/BombieriVinogradov/Proof/PrimeCountingConversion/PrimePowerError.lean) · [Totient reciprocal sum](https://github.com/kimihiro64/bombieri-vinogradov/blob/7a1748306e026825ed6a5555516cc2f28989b2ac/BombieriVinogradov/Helpers/Nat/ReciprocalTotientSum.lean)

Write $D=\lfloor\sqrt{n/\lfloor\sqrt{\lfloor\sqrt n\rfloor}\rfloor}\rfloor$, $L=\log n$, and let $B(n,D)$ denote the globally centered BV discrepancy. The new finite comparison gives
$$
 E(n)\le L\left[B(n,D)+D(2\sqrt n\, L+L)+|\psi(n)-n|(1+L)^2\right].
$$
For $d\ge2$ the unrestricted prime progression through $n$ equals the project's sum through $n-2$ before imposing the prime coprimality filter. The prime $n$ is excluded by evenness, and $n-1\equiv n\pmod d$ would force $d=1$. The term at $d=1$ has weight zero. The removed primes divide $n$, so their logarithms sum to at most $L$ for each modulus. [Finite comparison](BVProjectFinite.lean) · [Prime-divisor correction](PrimeDivisorCorrection.lean)

For $n\ge256$ the actual integer cutoff satisfies $D\le n^{7/16}$. The prime-power error therefore contributes at most a constant times $n^{15/16} L^2$, which saves every fixed logarithmic power. The BV estimate at $7/16<1/2$ controls the reduced residue $n\bmod d$, and the global re-centering sum uses $\sum_{d\le D}1/\varphi(d)\le(1+\log D)^2$. [Cutoff and growth estimates](BVProjectScale.lean) · [Logarithmic saving](BVProjectTail.lean) · [Analytic input adapters](BVVerifiedInputs.lean)


## Rebuild

Use the stock `lean` and `lake` selected by `leanprover/lean4:v4.33.1`. Set `BV_PROJECT` to a local checkout of Whidden's release `v0.1.4` at commit `7a1748306e026825ed6a5555516cc2f28989b2ac`. Its manifest pins mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`, `PrimeNumberTheoremAnd` at `0f15a38c619298b5cd786d39a84dd4bb8997324c` and `Robin1984` at `bfa72aec0c25c8ee29cefe4449d778ff30412bee`. The checker verifies the full dependency manifest. [Release](https://github.com/kimihiro64/bombieri-vinogradov/releases/tag/v0.1.4) · [Upstream manifest](https://github.com/kimihiro64/bombieri-vinogradov/blob/7a1748306e026825ed6a5555516cc2f28989b2ac/lake-manifest.json)

To build the upstream theorem modules from their sources and recompile the six local modules in a fresh directory, run the following from this directory. Lake can use its standard mathlib and dependency caches.

```sh
BV_PROJECT=/path/to/bombieri-vinogradov ./check_bv_tail.sh
```

The official Linux release also distributes the BV project's compiled modules. To reuse them, extract `bombieri-vinogradov-linux-lean-v0.1.4.tar.zst` (SHA-256 `b56f9d8744b067555d858fe7cee813bb297354369f8cb5a7de1f9553d0e5d234`) and pass the extracted `lib/lean` directory. This mode builds the external dependencies from their pinned checkouts and compiles the same six local modules. The checker prints and checks all three public axiom reports. [Release archive](https://github.com/kimihiro64/bombieri-vinogradov/releases/download/v0.1.4/bombieri-vinogradov-linux-lean-v0.1.4.tar.zst) · [Checker](check_bv_tail.sh)

```sh
BV_PROJECT=/path/to/bombieri-vinogradov \
BV_RELEASE_LIB=/path/to/extracted/lib/lean \
./check_bv_tail.sh
```

The combined theorem also imports the 321-module finite certificate. Lean checks by definitional equality that the project's H2 is the same weighted expression. It proves that every counterexample lies strictly between 1,000,000 and one finite, unspecified upper endpoint. After running the finite checker, set `FINITE_LIB` to its output `lib` directory and `OMA_FC` to the pinned Formal Conjectures checkout when invoking `check_bv_tail.sh`. [Combined theorem](BVFiniteExceptions.lean) · [Finite certificate instructions](FullCertificate.md)
