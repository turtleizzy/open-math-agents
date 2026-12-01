# Finite short-divisor main term

For an even integer $50002\le n\le 10^6$, put $D=\lfloor\sqrt{\lfloor n/\lfloor n^{1/4}\rfloor\rfloor}\rfloor$. The upper endpoint in the sum is $D$, and divisors must be coprime to $n$. The finite target is

$$
  1 < -\sum_{d\le D,\ (d,n)=1}\frac{\mu(d)\log d}{\varphi(d)}.
$$

The integer proof uses scale $160000$. For a negative Möbius value, the contribution is positive and its lower endpoint is rounded down. For a positive Möbius value at $d>1$, the negative contribution uses an upper logarithm endpoint divided by $\varphi(d)$, rounded up conservatively by taking the integer quotient plus one. The term at $d=1$ is exactly zero. Each logarithm is bounded using the bit length of $d^{16}$ and proved rational bounds for $\log 2$.

Write $n=2j$. At fixed $d$, coprimality of $2j$ and $d$ repeats with period $d$. The generator groups consecutive $j$ by the two integer square-root cutoffs and splits long groups into blocks of at most 2048 inputs. The resulting 319 blocks cover all 475000 even inputs. Within one block, the bits of each modulus's coprimality mask are repeated by a finite geometric sum. Base $2^{23}$ leaves space for the signed lower bound after translating it to a nonnegative score. The proof bounds each score below $2^{22}$, adds a common bias to all digits, and checks the guard bit in every lane at once. All numerical identities pass through Lean's kernel.

The Lean proof certifies a strict lower bound of one. The independent fixed-point scan reports a minimum of $169838/160000$ at $n=185074$. This latter value is the minimum of the conservative integer lower bounds computed by the generator.

Run `python3 check_main_finite.py` in this directory, optionally passing `--formal-conjectures`, `--repository` and `--lean`. The checker regenerates the finite tables, compiles the pinned upstream reductions, and reports the axioms of `OMA.GoldbachMainTerm.main_term_through_million`. Use `--json audit.json` for hashes and reports, or `--include-short` to rebuild the companion finite progression estimate and verify the parent short-divisor lower bound $4n/5$ on the same inputs. The resulting implication `OMA.GoldbachMainTerm.project_short_divisors_of_remaining` has conclusion `OMA.R_GoldbachConjecture_goldbach_R2.H2`. For the main term alone, `OMA.GoldbachMainTerm.project_main_term_of_remaining` has conclusion `OMA.R_GoldbachConjecture_goldbach_R2_H2_R1.H1`. These are public catalogue propositions. Each remaining hypothesis starts above one million.

The main-term proof uses only the two public reductions at catalogue revision `fa8dd2e94d8ffad3d9167d7123d8c46a0325382b`. The combined short-divisor result also imports the separately verified finite weighted estimate from turtleizzy’s proposed fork reduction. Both source origins are documented in the companion weighted manifest. The generator `prepare_main_submission.py OUTPUT --revision NUMBER` can produce a one-file range split and a separate finite-child proof for that proposed split. The choice of an available reduction number is a separate publication decision.
