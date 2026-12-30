# A fixed irreducible binary cubic for all local places

Let \(n\) be any signed integer with \(n\not\equiv4,5\bmod 9\).
For arbitrarily large \(|K|\), a **single** monic irreducible binary
cubic
\[
 \begin{aligned}
 G_K(t,s)&=(t-s)^3+3Kts((K-2)t+3s)\\
         &=(t-2s)^3+((K-1)t+2s)^3+((1-K)t-s)^3
 \end{aligned}
\]
represents \(n\) over \(\mathbb Z_p\) for **every** prime \(p\), as
well as modulo every positive integer. Irreducibility refers to
\(G_K(T,1)\) over \(\mathbb Q\).

The corresponding triples have a companion on the nodal branch of
[the deformation](Dec30QCPiv.md). At every finite modulus \(M\) and
for the same fixed \(K\), there are arbitrarily large noncube levels
\(m\equiv n\bmod M\) with both integral representations and a shared
real norm factor. This includes all admissible even progressions,
where [the unchanged first coordinate](Dec30QCFrm.md) gave an
obstruction.

These conclusions are equivalent to the congruence condition. An
integer representation of \(n\) by this binary cubic would solve the
target at \(n\). Local representability alone gives no such conclusion.

## Moving the first coordinate

Use \(F_j(x,y,z)=x^3+y^3+z^3-3j(y+z)(x^2-xz+z^2)\).
Put \(s=y+z\). Direct expansion gives
\[
 F_0(x,y,z)-F_1(x+3s,u,s-u)
   =3s\big((x+2s)(u-x-s)-(x+y)(x+z)\big).
\]
Suppose \(F_0(x,y,z)=n\) is a noncube. Then \(s\ne0\), and an integer
companion of this form exists exactly when
\[
                      x+2s\mid (x+y)(x+z).
\]
This is also the [exact converse for real factors](Dec30QCSftShift.lean)
when \(x,x+3s\ne0\). In the notation of the
[frame](Dec30QCFrm.md), take any short factor \(A\) with \(NA=cs\)
and \(AB=c(\theta-x)\). Along \(x\mapsto x+hs\), replace \(B\) by
\(B-hA^\#\). This keeps the norm and evaluation conditions for \(A\)
and gives the required product. Every such short factor at a solution
admits a frame with a bounded twist, so the displayed divisibility is
sufficient and necessary for a new passing frame with \(h=3\).

The restriction \(x+y=K(x+2s)\) gives precisely the three linear forms
displayed above with \(t=x+2s\). In particular the exact identity is
\[
 F_1(t+s,u,s-u)=G_K(t,s),\qquad
 u=(1+2K-K^2)t-(3K+1)s.
\]
See [the shared factor criterion and companion](Dec30QCSftShare.lean).

## Choice of slope

For \(n\ne0\), choose \(N\in\{n,-n\}\) with
\[
 N\equiv1,2,3\bmod9\quad\text{or}\quad N\equiv18,0\bmod27.
\]
Reversing signs of \(t,s\) restores the desired target if necessary.
Choose \(b\equiv2\bmod3\), set
\[
               3K=N(1+N^2b^3),\qquad K\not\equiv1\bmod7.
\]
The right side is divisible by three. At least one of \(b=2+21j\)
and \(b=5+21j\) works for every \(j\ge0\), by
[checking seven residues](Dec30QCSftConfig.lean).
This gives unbounded \(|K|\). For \(n=0\), any \(K\) represents zero.
The polynomial
\[
 G_K(T,1)=T^3+3AT^2+3BT-1,\qquad A=K^2-2K-1,\quad B=3K+1
\]
has no rational root for \(|K|>1\). The only candidates are
\(1,-1\), giving \(3K(K+1)\) and \(3(K^2-5K)-8\). See
[irreducibility](Dec30QCSftBase.lean).

## All primes other than three

At \(p\mid N,\ p\ne3\), the value
\[
           G_K(1,1)=N(1+N^2b^3)(K+1)
\]
has cofactor \(1\bmod p\), so multiplying both coordinates by a
common scalar lifts through every power of \(p\), regardless of
\(v_p(N)\). At \(p\mid K,\ p\nmid N\), the slope prescription gives
\((-Nb)^3\equiv N\bmod p\). Thus \((-Nb,0)\) works.

For \(p\nmid KN,\ p\ge11\), use [binary cubic surjectivity](BinaryCubicSurjectivity.lean).
The Hessian has a nonzero coefficient since
\[
       -50(AB+1)+(15K-31)(B^2+A)=126K .
\]
At two and five, take \(s=0\). At seven, for \(K\not\equiv0,1\)
every residue occurs by [finite enumeration](Dec30QCSftHessian.lean).
Each [unit value](Dec30QCSftUnits.lean) lifts by the same scalar
method. See [all prime powers away from three](Dec30QCSftAway.lean).

## At three

For \(N=3^h m\) with \(3\nmid m\), it suffices to obtain
\(G_K(t,s)\equiv N\bmod 3^{h+2}\). After division by \(3^h\)
the ratio of the two units is \(1\bmod9\), allowing scalar lifts.
Use the following witnesses.

| Condition on \(N\) | \(t\) | \(s\) |
| --- | --- | --- |
| \(N\equiv1\bmod9\) | \(1\) | \(0\) |
| \(N\equiv2\bmod9\) | \(1\) | \(-1\) |
| \(N=9w+3\) | \(3w+2\) | \(-1\) |
| \(N=27w+18\) | \(4\) | \(1\) |
| \(27\mid N\) | \(1\) | \(1\) |

In the second row \(K\equiv1\bmod3\). In the third and fourth,
\(K\equiv N/3\) modulo 9 and 27 respectively. In the last row
the diagonal cofactor is \(1\bmod9\). The
[unit](Dec30QCSftThree.lean) and [nonunit](Dec30QCSftNine.lean)
calculations prove these assertions. Combine the two coordinates
by CRT for [arbitrary moduli](Dec30QCSftLocal.lean).
[Compactness](Dec30QCSftPadic.lean) gives a single pair in
\(\mathbb Z_p^2\) at each prime.

## Noncube levels with both representations

Take \(|K|\ge8\), fix \(M>0\), and choose \(t,s\bmod M\) as above.
Increase \(s\) within its class to any sufficiently large positive
value and fix it. With \(V=t+As\),
\[
       G_K(t,s)=V^3-3(A^2-B)s^2t-(A^3+1)s^3.
\]
Both subtracted coefficients are positive. For all sufficiently
large \(t\) in its class, this lies
[strictly between consecutive cubes](Dec30QCSftLarge.lean)
\((V-1)^3,V^3\). Now \(x=t-2s\) and \(x+3s=t+s\) are positive.
Both \(s,x\) and the common level can exceed any prescribed bound.
See [progressions](Dec30QCSftProgress.lean).

## Verification

Lean 4.33.1 checks all fourteen modules under Dec30QCSftFinal.
Direct imports outside this family are CubicValueCRT,
BinaryCubicSurjectivity, Dec30QCFrmFinal and
Mathlib.NumberTheory.Padics.ProperSpace.
In ThreeCubesResearch.QC.Sft,
[shifted_local_iff](Dec30QCSftFinal.lean) includes both directions
and the stated quantifier order. Its axiom check and those for
transfer, share_iff and companion report only propext,
Classical.choice and Quot.sound or a subset.
