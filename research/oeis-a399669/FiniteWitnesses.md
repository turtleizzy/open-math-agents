# Finite verification of new Goldbach summands

For every index from 106 through 100,000,105 `n`, Lean proves the existence of a prime `p < 2*n` such that `2*n-p` is composite or one and `2*n+2-p` is prime. Thus `p` is a summand for `2*n+2` which was absent from every prime partition of `2*n`.

A block contains 200,000 indices, starting with 106. In each block the bit at position `j` represents the odd integer `2*(base+j)+1`. The sieve marks proper multiples of each odd prime up to the square root bound and clears the bit for 1. The resulting mask is exact for every integer in the interval. An AND with the shifted complement retains odd primes whose predecessor two units earlier is composite or one. For each prime summand `2*r+1 ≤ 1489`, shifting this last mask by `r` marks the indices it covers. The kernel checks that the union contains every bit of the block.

The single-file checker builds the entire proof against Mathlib. The following command generates the standalone statement for all 100,000,000 indices. For another cutoff of the form `105 + 200000*k`, replace 500 with `k`, with `1 ≤ k ≤ 500`.

```sh
python3 research/oeis-a399669/finite_prefix.py 500 /tmp/WitnessPrefix.lean --check
```

The sharded checker additionally generates literal prime masks with a conventional Eratosthenes sieve starting at prime squares. Lean certifies those bits against the formal sieve and independently verifies every coverage equality. To build all 500 blocks, run from the repository root with a new or previously verified build directory.

```sh
python3 research/oeis-a399669/check_witness_blocks.py /tmp/witness-blocks --jobs 6 --memory-mib 4900
```

Once this command has begun producing `verified.json`, a second terminal can assemble intermediate prefixes without waiting for all 500 blocks.

```sh
python3 research/oeis-a399669/check_witness_prefix.py /tmp/witness-blocks 25 100 500
```

The checkers use the pinned Formal Conjectures checkout and its built Mathlib. Set `OMA_FC` to that checkout if it is outside the workspace and set `ELAN_HOME` if the pinned Lean executable is outside its default location. The shared bit-progression specification is in the sibling Goldbach progression project’s `PrimeBitmap.lean`. The standalone file imports only Mathlib after generation. Every reported numerical certificate uses `decide +kernel`.

For a faster full independent rebuild, generate the sources, compile the shared table using the pilot, and then pack 25 original literal-mask certificates into each compilation unit. The final aggregate states the same bound. This route typically reduces repeated Mathlib startup time.

```sh
python3 research/oeis-a399669/check_witness_blocks.py /tmp/witness-batches --generate-only
python3 research/oeis-a399669/check_witness_blocks.py /tmp/witness-batches --pilot
python3 research/oeis-a399669/check_witness_batches.py /tmp/witness-batches --jobs 6
```

The catalogue’s one-file checker independently accepted the full 500-block proof against the exact reduction child on Lean 4.33.1. Its compact calculation regenerates the masks in Lean. The only axioms it reports are `propext`, `Classical.choice` and `Quot.sound`. [Official checker verdict](finite-prefix-official-verdict.json)
