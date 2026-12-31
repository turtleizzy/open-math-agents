# Four rounds and a bounded number of moduli

This paper reduction concerns **one hit per modulus** with the
[fixed gain](Dec31FRFinite.md), without a second affine relation.
It uses [Window](Dec31FRWindow.md), including the dynamical input
there. It is separate from the elementary
[Lean reduction with three hits](Dec31FRStar.md).

Fix \(0<\sigma<1/3\). At a cutoff \(X\), a reader asks in batches
for moduli \(X^\sigma\le q\le X\). The reader can use all earlier
answers when choosing the next batch. An answer gives integer
triples \(Z_q\) satisfying the following rules across **all**
queries to date, with repeated queries receiving the same answer.
Write \(F(Z)=\sum_i Z_i^3,\ J(Z)=(Z_i^2)_i\) and
\[
   H_q(Z)=\min\{\|v\|_\infty:0\ne v\in\mathbb Z^3,\
          v\equiv cJ(Z)\bmod q\text{ for some integer }c\}.
\]
The rules are
\[
 \begin{gathered}
       q^2\mid F(Z_q)-n,\qquad
       r\mid q\ \Longrightarrow\ Z_q\equiv Z_r\bmod r,\\
       H_q(Z_q)\le\eta q^{2/3}\ \Longrightarrow\
       H_q(Z_q)\|Z_q\|_\infty\le\epsilon_n q^2,\qquad
              \epsilon_n=(10^9\max(1,|n|))^{-1}.
 \end{gathered}                                                     \tag{1}
\]
Both moduli in the divisibility condition must have been queried.

**Theorem.** For any integer \(n\) the following are equivalent.

1. There is an integral triple of level \(n\).
2. For some \(\eta>0\) and every fixed positive integer \(k\),
   at arbitrarily large cutoffs the answers can be given by a
   winning strategy for **four batches with at most \(k\) moduli
   in total**.
3. The same as 2 with the implication replaced by
   \(\|Z_q\|_\infty\le C q^{4/3}\) for one fixed \(C\).

In fact one sufficiently large \(k=k(n,\sigma)\) works.
One may use the explicit four batches below, which impose only
a restricted form of adaptive questioning. All games are finite
after reducing the triples to least absolute residues modulo \(q^2\),
which preserves coherence and cannot worsen (1). No compatibility
is required between different plays except that a strategy must
give the same answers on the same history.

For comparison, the construction in [Sparse, item 3](Dec31FRSparse.md)
with \(\alpha=0\) answers any single batch with
\(\le X^{2\sigma/9-\delta}\) moduli on every admissible level
for any fixed \(\delta>0\) and all large \(X\). The present proof
does not show that such answers can be made consistent across the
four batches. That consistency remains a sufficient open problem.

## The four batches

Constant representatives give the two strategies at a represented
level. A height bound as in 3 implies the gain rule by decreasing
\(\eta\). For the other direction assume nonrepresentation, hence
\(n\ne0\). Choose fixed constants
\[
       \sigma<\rho<\beta'<\beta<1/3,\qquad \beta/2<\theta<1/3
\]
and use all the notation and choices of
[Window](Dec31FRWindow.md). The cutoffs tend to infinity.

**First batch.** Group the prime powers \(M_\ell,\ \ell\le Y\)
in blocks with product at most \(X^\rho\). There are a bounded
number of blocks since \(\log L=O_A(T)\) and
\(\log M_\ell=O(\log Y)=o(T)\), so greedy packing suffices.
For each block ask for a modulus \(R_j\in[X^\sigma,X^\rho]\)
divisible by its product. If the product is too small, multiply
by powers of two until reaching the required interval. Record the
residue modulo \(M_\ell\) of its own block for each \(\ell\).

**Second batch.** Select any prime \(p\le X^\theta\).
Ask for \(Q_p\) and the least common multiples of \(Q_p\) with
all \(R_j\). Indeed
\[
          Q_p>X^{1-\beta'-\theta}>X^\sigma,\quad
          Q_p R_j\le X^{1-\beta'+\rho}<X .
\]
If \(p\le Y\) then \(M_p\mid Q_p\) for all large \(X\),
and the new residue at \(p\) extends the first one.

**Third batch.** Select any auxiliary prime \(h\ne p\) in
Window. Ask for one modulus \(R_h\in[X^\sigma,X^\rho]\)
divisible by \(h\), padding by powers of two as above.
Record its residue modulo \(h\).

**Fourth batch.** Ask for any single \(q\) of
[Window, (1)](Dec31FRWindow.md) with this \(p\) and with
last factor either \(1\) or the chosen \(h\).
Also include the following bridge moduli for each reference
\(R\) among \(R_j,Q_p,R_h\).

* Put \(g=\gcd(R,q)\). If \(g\ge X^\sigma\), query \(g\).
* If \(g<X^\sigma\), choose \(v\mid q\) with
  \(g\mid v,\ X^\sigma\le v\le X^\rho\) and query \(v\)
  and \(\operatorname{lcm}(v,R)\). To find \(v\), start
  at \(g\) and append remaining prime factors of \(G\)
  in the expression for \(q\), stopping upon reaching
  \(X^\sigma\). This is possible since \(G>X^\beta\) and
  each step costs at most \(Y\). The least common multiple
  is at most \(X^{1-\beta'+\rho}<X\) for \(Q_p\), and at
  most \(X^{2\rho}<X\) for the other references.

The bridges force the answer at \(q\) to have each of the previously
recorded residues through the exact prime powers used in \(q\).
For \(p\) use the second batch, for \(h\) the third, and for every
other prime its first-batch block. The total number of queries is
bounded independently of \(X\). If the first batch has \(b\) blocks,
\(4b+7\) queries suffice before removing repetitions.

## From a strategy to simultaneous data

Fix the first answers. For each \(p\) use the strategy's second
answers, and with that history fixed use the third answers for
each possible \(h\). Thus the \(p\)-data do not depend on the
auxiliary prime. With all these answers fixed, the strategy
handles every possible fourth query individually. We may have
different triples on different plays, but the residues forced
by the bridges are the same at each reference.

Extend the recorded data to local systems \(U^{(p)}\) as in
Window. At a recorded prime with precision \(\ell^e\), an actual
hit modulo \(\ell^{2e}\) has been obtained since a multiple
was queried. For \(\ell\nmid3n\) some derivative is a unit.
For the fixed primes of \(3n\), the precision tends to infinity
and some derivative has valuation
\(\le\nu_\ell(3)+2\lfloor\nu_\ell(n)/3\rfloor<e\) eventually.
Thus one-variable Hensel lifting gives a local point preserving
the recorded residue. At unrecorded primes use any local points,
available from later successful cutoffs since \(Y\to\infty\).
These choices satisfy precisely the common-data requirement of
Window. The fourth answers give its test at every required modulus.
Window contradicts nonrepresentation, proving the theorem.

## A bounded number of omissions

Here is a variant for a fixed integer \(a\ge0\). Allow omission of
at most \(a\) distinct moduli in a play, consistently on repetitions.
Use five batches and the same quantifier on \(k\), with the height
rule of 3, or with the gain rule at constant
\[
                  \epsilon_n/(a+1)^2
\]
instead of \(\epsilon_n\). The equivalence still holds.

Indeed take any fixed \(\sigma_0\) with \(\sigma<\sigma_0<1/3\).
Simulate a virtual four-batch game in the range
\([V^{\sigma_0},V]\) with \(V=\lfloor X/(a+1)^3\rfloor\).
For each virtual query \(q\) ask all \(jq,\ 1\le j\le a+1\)
in its corresponding batch. Retain one present triple for \(q\)
and keep that choice on repetitions. This is a hit at \(q\).
It satisfies the virtual height rule with the constant multiplied
by \((a+1)^{4/3}\). For the gain variant use
\[
                H_q(Z)\le H_{jq}(Z)\le j H_q(Z).
\]
The virtual threshold \(\eta/(a+1)^{1/3}\) suffices, using the
smaller actual gain constant above.

Finally for every virtual pair \(r\mid q\) use the fifth batch to
ask the first \(a+1\) positive multiples of the least common
multiple of their two retained actual moduli. These fit below
\((a+1)^3V\), and at least one is present. It forces the virtual
residues to agree modulo \(r\). Thus the four-batch strategies
required above are obtained with a bounded number of actual
queries for each fixed number of virtual queries. The converse
again follows by constant representatives.
