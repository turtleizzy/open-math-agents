# Exceptional exponents approaching one third

This strengthens [the finite-list criterion](Dec30HABand.md).
All the theorems below are in the Lean namespace
`ThreeCubesResearch.HA.Band`. They use integer powers throughout.

## The exact lower bound

A row \(T\) consists of integer triples \(T(q)\), compatible under
reduction to divisors and satisfying \(F(T(q))\equiv n\bmod q^2\),
where \(F(X)=\sum_iX_i^3\). A hit of this row at \(q>0\) is any
integer triple \(X\equiv T(q)\bmod q\) with
\(F(X)\equiv n\bmod q^2\). Use maximum norm.

Fix a noncube integer \(n\), a prime \(p\), \(M>0\) and a list of
\(m>0\) rows. [Band.dense](Dec30HABandDensity.lean) requires both
of the following assumptions.

* For each row there are \(D\ne0\), a triple \(A\) and a coordinate
  \(l\) with \(F(A)=nD^3,\ p\mid D,\ p\nmid A_l\), and
  \(DT(g)\equiv A\bmod g\) for every \(g>0\) coprime to \(M\).
  The rows may have different centers \(A/D\). They share \(M,p\).
* For each row, each \(B=p^j\), \(j\ge0\), and each positive integer
  \(C\), there is a \(g>0\) coprime to \(M\) and a hit \(X\) at
  \(gB\) satisfying \(C(1+\|X\|)<g^2\). This is
  [Gentle](Dec30HABandTangent.lean).

For any nonnegative integers \(a,b\) with \(3a<b\), set
\[
 S_m=24\cdot200^m(m+1)!,\qquad
 k=a(9S_m+8)+1,\qquad R=3S_m+k+2 .
\]
For every fixed integer \(A_0\ge0\) and every sufficiently large
integer \(H\), there is a finite set \(E\) with
\[
 |E|^b>A_0H^a,\qquad
 \max(\sqrt H,A_0)\le q\le H\quad(q\in E).
\]
Every hit \(X\) of every row at each \(q\in E\) satisfies
\[
                   \|X\|^{9R}>q^{12R+1}.
\]
Thus the number of simultaneous failures exceeds any fixed multiple
of \(H^{a/b}\) for a height exponent \(4/3+1/(9R)\). The positive
increment depends on \(m,a\).

## Signed theorem and remaining task

For the [signed criterion](Dec30HABandRelaxed.lean) use a single
rational center for all rows. Take an integer \(D\ne0\), an integer
triple \(A\) and \(M>0\). Require \(DT_i(1+Mt)\equiv A\bmod 1+Mt\)
for every row and all \(t\ge0\). The center equation follows
automatically.

* [Allowance](Dec30HABandAllowance.lean) asks for one positive
  integer \(C\) such that for every \(H\), except on a set of at
  most \((CH^a)^{1/b}\) moduli, every \(0<q\le H\) has a hit in
  some row satisfying \(\|X\|^{18R}\le C q^{24R+1}\).
* [Mild](Dec30HABandExclusion.lean) asks, for a given row and every
  choice of positive integers \(B,M',C'\), for some \(t\ge0\) and
  some hit at \(q=B(1+M't)\) with \(C'(1+\|X\|)<q^2\).
  This implies Gentle for every \(p,M\) by taking \(M'=M\) and
  replacing the constant by \(C' B^2\).

At any admissible \(n\), meaning \(n\not\equiv4,5\bmod9\), and any
fixed \(3a<b\), [Band.known](Dec30HABandRelaxed.lean) gives two
rows sharing a center, with Allowance and with Mild for the first
row. It takes only those two hypotheses on \(n,a,b\). The
[original partial result](Dec30HABandPair.lean) uses a different
exceptional count and also only requires admissibility of \(n\).

[Band.signed_relaxed](Dec30HABandRelaxed.lean) proves that the
original signed theorem is equivalent to the same two-row existence
statement with Mild for the second row as well. Both rows may be
chosen afresh. [Band.signed_variable](Dec30HABandRelaxed.lean)
allows \(m,a,b\) to depend on \(n\), with all \(m\) rows Mild.
Indeed, if \(n\) has no representation, [Band.common](Dec30HABandAllowance.lean)
produces a common pole after reducing the center. The lower bound
with \(A_0=C\) contradicts Allowance since \(C\le q\) throughout
the exceptional set furnished by the lower bound. Constant rows
give the converse for a represented \(n\).

These equivalences leave the second-row condition open. In
particular, for a noncube the lower bound precludes repairing both
rows while retaining a common center with a genuine pole.

## How the count is amplified

Let \(N\) be a sufficiently large power of \(p\), \(R_0=3S_m\),
and \(R=R_0+k+2\). The [earlier construction](Dec30HABand.md)
uses simultaneous approximation of integer marks \(z_i\) at
denominator \(N^{2R}\), followed by one base modulus \(q=hN^{2R}\).
The new argument [forces a chosen divisor](Dec30HABandForced.lean)
\(d\mid h\) for each
\[
                 (d,M)=1,\qquad 2N^{k+1}\le d\le N^{k+2}.
\]

Put \(L=N^{2(k+2)}\). First approximate the smaller marks
\(z'_i=\lfloor dz_i/L\rfloor\) at denominator \(N^{2R_0}\)
with starting precision \(s=3\). This gives \(u\ge3\),
\(24u\le R_0\) and integers \(h',w\) with
\[
 N^{R_0-24u}\le h'\le N^{R_0-24u+1},\quad
 (M,h')=1,\quad 0<|w|\le N^{2u-3}.
\]
There are representatives \(t'_i\equiv wh'z'_i\bmod N^{2R_0}\)
of size at most \(N^{2R_0-20u-3}\). If \(dh'\ge N^{R-24u}\)
take \(c=1\). Otherwise take \(N/2\le c\le N\) coprime to \(M\)
using the last integer congruent to \(1\bmod M\) up to \(N\).
The [factor adjustment](Dec30HABandPad.lean) keeps \(h=cdh'\)
in the required interval \([N^{R-24u},N^{R-24u+1}]\).
For \(e_i=dz_i-Lz'_i\), the [rounded lift](Dec30HABandRound.lean)
\[
 t_i=c(Lt'_i+wh'e_i)\equiv whz_i\bmod N^{2R}
\]
has size at most \(N^{2R-20u-1}\) by \(0\le e_i<L\).

Consequently the obstruction from the previous argument works for
this \(h\). A single positive integer \(Z\le N^{6Rm+M}\) is
divisible by every \(b'\le N\), \(b'>0\), admitting a sufficiently
small hit in any row at \(qb'\). By the divisor bound there is a
\(b'\le N\) missing from this set. Thus each prescribed \(d\)
divides a failed modulus in \([N^{2R},N^{3R+1}]\).

Take \(d=1+M(2N^{k+1}+j)\) for \(0\le j<N^{k+1}\).
These divisors are distinct, and every failed modulus in the range
has at most \(N\) divisors for sufficiently large \(N\) with \(R\)
fixed. [Band.gaps](Dec30HABandGaps.lean) gives at least \(N^k\)
distinct failed moduli. For each large \(H\), choose the largest
\(p\)-power \(N\) with \(N^{3R+1}\le H\). Eventually
\(H\le N^{3R+2}\). Now \(bk>a(3R+2)\), proving the count, and
\(N^{4R}\ge H\) gives the lower endpoint \(\sqrt H\).

## Verification

The separate Lean 4.33.1 checks and an import of the final module
reported only `propext`, `Classical.choice`, and `Quot.sound` for
the dense count, both partial-pair theorems, the signed equivalences,
and the recovery theorem. No proof of the original conjecture is
claimed.
