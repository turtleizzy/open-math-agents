# The truncated main term through 100,000,000

For every even integer \(50000 < n \le 100000000\), put \(q=\lfloor n^{1/4}\rfloor\) and \(D=\lfloor\sqrt{\lfloor n/q\rfloor}\rfloor\). The finite theorem proves

\[
1 < -\sum_{1\le d\le D,\ (d,n)=1}
       \frac{\mu(d)\log d}{\varphi(d)}.
\]

The interval contains 49,975,000 even integers. Its smallest and largest attained cutoff values are 58 and 1005. The Lean certificate allows the extra value 1006 in its upper bound.

## The finite certificate

Set \(b=\gcd(n,30030)\). Since \(30030=2\cdot3\cdot5\cdot7\cdot11\cdot13\) and \(n\) is even, there are 32 possible values of \(b\). The remaining distinct prime factors form a set \(Q\). They are at least 17 and at most one of them equals 17. If \(Q\) has at least \(K+1\) elements, their product is at least \(17\cdot19^K\). It follows that \(b\cdot17\cdot19^K\le n\). The known bound on \(n\) and the elementary cutoff inequality \(n^3<(D+1)^8\) yield an upper bound \(K\) for each interval and mask.

Multiply the sum by 160000. Integer coefficients enclose the contribution at each index from below. The proof encloses the logarithm using the binary length of \(d^{16}\) and rational bounds on \(\log 2\). It verifies the Möbius value, totient and computed coefficient at each index through 1006. A packed table stores this coefficient, a chosen divisor, and a primality flag.

For one cutoff band \([L,U]\), first keep only indices coprime to \(b\). Up to \(L\) use the lower coefficient. Between \(L+1\) and \(U\) keep only its nonpositive part. Write \(S\) for their sum. A positive coefficient deleted by \(Q\) is charged to every prime in \(Q\) dividing its index. A negative coefficient is charged only to its chosen divisor when that divisor belongs to \(Q\). This gives an upper bound on total loss from the deleted terms. If every prime's loss is at most \(M\), the surviving lower bound is \(S-KM\).

The 23 bands and 32 masks give 736 inequalities \(S-KM>160000\). The independent integer audit finds its least scaled lower bound, \(160043/160000\), on the band \(731\le D\le814\) with \(b=2\), \(S=176238\), \(K=5\) and \(M=3239\). This is a lower bound across the band. Each numerical comparison takes place inside Lean's kernel. An independent Python check recomputes the data using a Möbius and totient sieve.

## Sources and reproduction

The public parent at catalogue revision `fa8dd2e94d8ffad3d9167d7123d8c46a0325382b` is `OMA.R_GoldbachConjecture_goldbach_R2_H2_R1.H1`. The proposition still needed for its proof covers inputs strictly above 100,000,000. The verifier elaborates this implication with the literal public result type. [Public source](https://github.com/lefttosolve2/open-math-agents/blob/fa8dd2e94d8ffad3d9167d7123d8c46a0325382b/reductions/GoldbachConjecture.goldbach.R2.H2.R1.lean)

AB6162's proposed R1 at commit `a412c8894f281bafe7bba2f54cf3bfe0c5e3bbaf` names the finite statement H3. Its H2 bounds \(10/\sqrt D\) by 0.32 in the tail. When \(n>10^8\), \(q\ge100\) and \(D\ge1000\), proving H2. The two complementary proofs are credited to turtleizzy. The proposal's remaining H1 is an analytic estimate above \(10^8\). The dependency is a pending reduction at that exact revision. [AB6162's reduction](https://github.com/lefttosolve2/open-math-agents/pull/140557)

Run `python3 check_main_patterns.py --jobs 2 --json hundred-million-verdict.json` from this directory. The checker accepts `--repository`, `--formal-conjectures`, `--lean`, and an unused directory passed with `--build-dir`. It rebuilds all local proof dependencies, guards the hashes of the public parents and audits both resulting theorems. For the independent integer calculation, run `python3 generate_main_patterns.py --directory generated` and `python3 audit_main_patterns.py generated`.

To regenerate the one-file H3 proof, run `python3 prepare_pattern_submission.py OUTPUT`. The separate arithmetic child is `AB6162Arithmetic.lean`. The project checker requires the supplied AB6162 reduction at its recorded revision to test either child. Verify the package checksums with `python3 verify_main_pattern_sources.py --regenerate`.
