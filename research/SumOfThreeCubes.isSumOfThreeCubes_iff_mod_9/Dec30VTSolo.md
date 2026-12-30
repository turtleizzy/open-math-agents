# Individual cube tests on toric rows

Use the single [universal sequence](Dec30VTStream.md) \(f\) with
the power saving on every interval. For a primitive row
\[
       A+B+C=n,\qquad ABC=D^3,\qquad D\ne0
\]
ask that **each entry** \(A,B,C\) be a nonzero cube at all of
\(f(k+1),\ldots,f(k+t)\). [Solo.progress](Dec30VTBuy.lean) supplies
an arithmetic progression of passing points on each Pell walk for
every \(k\) meeting the starting bound and every \(t\).

If a passing row fails to consist of three integer cubes, then its
fourth coordinate satisfies
\[
 \begin{aligned}
  3^t &\ll_{n,\epsilon} (k+1)^{4+\epsilon}|D|^{1/2+\epsilon}
                                      &&\text{on every row},\\
  3^t &\ll_{n,\epsilon} (k+1)^{4+\epsilon}|D|^{4/9+\epsilon}
                                      &&\text{if no entry is a cube},\\
  3^t &\ll_{n,u,v,\epsilon} (k+1)^{4+\epsilon}|D|^{1/3+\epsilon}
                                      &&\text{on a fixed mixed slope }D/C=u/v .
 \end{aligned}
\]
[The three theorems](Dec30VTFull.lean) give precise integer versions.
Write \(E(i)\) for [Log.overhead](Dec30VTFare.lean). For each
\(i\ge1\) the bounds are
\[
 (3^t)^{3ij}\le
   (3^{E(i)}(k+1)^{12i+4})^j H^{2i+1}
\]
with the following \(j,H\).

| Case | \(j\) | \(H\) |
|---|---|---|
| Every row | \(4\) | \((1+\lvert n\rvert)\lvert D\rvert^3\) |
| Three noncubes | \(3\) | \(\lvert D\rvert^2\) |
| Fixed mixed slope | \(2\) | \(\lvert uv\rvert(\lvert n\rvert+\lvert u\rvert+\lvert v\rvert)\lvert D\rvert\) |

[The signed criterion](Dec30VTAll.lean) uses the first inequality.
For every nonzero admissible signed \(n\), one must find either
a sum of two signed cubes or a decomposition \(n=g^3m\), \(g>0\),
with a passing primitive row at \(m\) violating that inequality for
some \(i,k,t\). This is equivalent to the full conjecture.
**Finding such a passing row remains open.** In particular the
progressions on a fixed mixed slope give no small upper bound on
\(\lvert D\rvert\).

## Proof

Use \(R(a)=\prod_{3\nmid v_p(a)}p\).
If two entries are cubes, [recovery](Dec30VTTwo.lean) gives all three.
It therefore suffices, on each unsuccessful row, to find a noncube
entry \(a\) with \(R(a)^j\le H\) and apply
[Log.bound](Dec30VTFare.lean) to this entry.

For three noncubes each \(R(a)\) divides both \(a\) and \(D\).
Primitivity gives \(R(A)R(B)R(C)\mid D^2\), by multiplying a
Bézout identity by \(D^2\). Thus the least of the three has cube
at most \(\lvert D\rvert^2\). See [Solo.min_total](Dec30VTOne.lean).

For exactly two noncubes, permute the entries so that \(A\)
is a cube. At every prime contributing to \(R(B)\), the
valuations of \(B,C\) sum to a positive multiple of three, and
neither valuation is zero. Therefore
\[
       R(B)\mid n-A,\qquad R(B)^3\mid BC .
\]
The case \(n=A\) would give equal valuations in \(B,C\), a
contradiction. Thus
\[
 R(B)^4 \le (\lvert n\rvert+\lvert A\rvert)\lvert BC\rvert
          \le (1+\lvert n\rvert)\lvert D\rvert^3 .
\]
The same bound follows in the three-noncube case by raising the
minimum to the fourth power. See [Solo.fourth](Dec30VTTwo.lean).

Finally \(v^3 AB=u^3 C^2\). At a prime outside \(uv\) dividing \(A\),
this identity forces it to divide \(C\) and therefore to be absent
from \(B\). Its valuation in \(A\) is even. This yields
\(R(A)^2\mid uv A\) and similarly \(R(B)^2\mid uv B\), as in
[Slope.square](Dec30VTSlope.lean). At least one of \(A,B\) is a
noncube. The relations \(vAB=uD^2\) and \(vD=uC\) give
\(\min(\lvert A\rvert,\lvert B\rvert)\le\lvert uD\rvert\)
and \(\lvert C\rvert\le\lvert vD\rvert\).
The level equation bounds the larger of the first two entries by
\((\lvert n\rvert+\lvert u\rvert+\lvert v\rvert)\lvert D\rvert\).
See [Solo.linear](Dec30VTScale.lean).

[The Lean 4.33.1 audit](Dec30VTAll.lean) reports only `propext`,
`Classical.choice` and `Quot.sound` for the statements in
`ThreeCubesResearch.VT.Solo`.
