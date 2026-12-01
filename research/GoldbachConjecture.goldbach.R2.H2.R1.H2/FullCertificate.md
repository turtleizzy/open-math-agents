# Weighted Goldbach progression error through one million

The Lean kernel checks the finite branch of turtleizzy’s proposed reduction of the public Goldbach progression-error problem for all 475000 even integers $50002\le n\le1000000$. For the public parent problem's exact integer cutoff and coprimality filters, the weighted sum of absolute progression errors is at most $n/5$.

## Exact statements

The module `FullFinite.lean` exports

```lean
GoldbachFinite.all_finite_inputs :
  OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1.H1

GoldbachFinite.original_step_of_ordinary_H2 :
  OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1.H2 →
  OMA.R_GoldbachConjecture_goldbach_R2_H2_R1.H2
```

The first declaration has no mathematical hypotheses. The two propositions with suffix `R2_H2_R1_H2_R1` come from the proposed reduction on turtleizzy’s fork. The held parent with suffix `R2_H2_R1.H2` is a public catalogue problem. The second declaration applies the fork's reduction to the first. Its remaining hypothesis asks for the ordinary progression bound $24n/125$ above one million. Both final declarations report only `propext`, `Classical.choice`, and `Quot.sound`.

The package also contains supplementary results about primitive characters and exceptional conductors. In particular, `GoldbachConductor.effective_large_conductor_budget` gives an $n/500$ bound on the specified large-conductor contribution under an explicit raw mean-value inequality. Its inputs include $\log n\ge10^6$ and $(\log n)^8\le R\le D$. The analytic comparison and its hypotheses are stated in `ConductorBounds.md`. Goldbach's conjecture and the infinite ordinary progression estimate remain open in this work.

## Source verification and rebuilding

Use a checkout of the fork at the signed certificate revision. Verify the commit using the public signing key identified by its author, for example with `git verify-commit HEAD` when HEAD is that revision. The signed tree covers the source manifest as well as the verification scripts. From the directory containing this file run

```bash
python3 verify_h2_sources.py --repository /path/to/open-math-agents --regenerate
python3 check_full_finite.py --repository /path/to/open-math-agents \
  --formal-conjectures /path/to/formal-conjectures --jobs 4 --memory-mib 2400 \
  --json /tmp/goldbach-weighted-finite-audit.json
OMA_REPO=/path/to/open-math-agents OMA_FC=/path/to/formal-conjectures ./check_conductors.sh
```

Use the pinned Lean toolchain and prebuilt mathlib from Formal Conjectures. The source verifier compares the complete handwritten input set, the two public catalogue reduction sources and the proposed fork reduction source, and every generated Lean module in the finite theorem's dependency graph against `full-source-manifest.json`. The compilation command regenerates within a fresh directory, checks the actual imported theorem types, audits the axiom reports, and records the SHA-256 of each compiled source. Its private-memory control uses Linux `/proc`. The conductor script separately checks the supplementary analytic implications. The two public sources are pinned to catalogue commit `fa8dd2e94d8ffad3d9167d7123d8c46a0325382b`. The proposed source is pinned to turtleizzy’s commit `4ac919ed33bcfd1a148ecd889c84ad1455473d17` and is included byte-for-byte in `proposed/`. The manifest records separate repository, revision, Git blob and SHA-256 fields for each reduction. To verify the Git objects as well, add `--require-git-objects` in a checkout containing both histories.

The public certificate sources consist of the files enumerated in the manifest, together with the manifest itself. The generated Lean tables can be recreated from these inputs. The multi-module certificate is intended for local verification in the fork.

## Finite calculation

The proof partitions the range into 602 intervals across 76 shards. A proved bit sieve identifies all primes through one million. A logarithm interval for each prime uses the bit length of its sixteenth power. Inclusive endpoint prime sums are computed on each relevant residue class. Encoding those sums in base $2^{52}$ allows a single checked word to combine the corresponding prime tags without a carry between residue classes. The verification reduces modulo $2^{52d}-1$ to sum digits with the same index modulo $d$. For long runs it reduces after each short prime block to keep intermediate memory bounded.

Within each interval the absolute-value estimate is checked at both possible signs using the endpoint bounds. Most intervals can use one worst-case residue estimate. Others split by a small divisor or verify the remaining individual even inputs. Python supplies the candidate tables and intervals, and ordinary Lean kernel reductions verify their numerical identities.
