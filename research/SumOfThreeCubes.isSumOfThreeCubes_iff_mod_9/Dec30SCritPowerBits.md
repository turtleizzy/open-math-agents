# Power-sized multipliers and a fixed number of row eliminations

This paper argument uses [WeakTail](Dec30SCritWeakTail.md)
and [Joint](Dec30SCritJoint.md).
It applies to a fixed nonempty finite list of rows of level \(n\).
The rows need have **no common local choices**.

Use the notation of [Cross](Dec30SCritCross.md) for each row,
with row index \(i\). Thus \(Z_i(q)\) are minimizing
representatives, \(M_i(q)=\|Z_i(q)\|_\infty\), and \(\lambda_i(q)\)
is the normalized Euclidean minimum on the primitive gradient line.
Suppose throughout that \(n\) has no integral representation,
and write \(D_n=3|n|\).

## A power-sized observation

Fix \(C>0\), \(0<\tau\le1/10\), and put \(\gamma=\tau/10^6\).
For all sufficiently large \(T\), if
\[
      e^{T/2}\le B\le e^{2T},\qquad
      \min_i M_i(Bm)\le C(Bm)^{4/3}
                                      \quad(1\le m\le e^{\tau T}),
                                                                    \tag{1}
\]
there is \(q=Bm\) in this range and some \(i\) with
\[
                            \lambda_i(q)\le e^{-\gamma T}.        \tag{2}
\]
All constants and cutoffs are independent of the local choices
in the rows. Condition (1) uses only the minimum, with no
individual height bound.

Suppose instead that all these minima exceed \(e^{-\gamma T}\).
Write \(K=100\gamma T\), \(K_0=\sqrt T\), \(s=2\log T\).
The homogeneous gaps \(G_i\) of [Tail](Dec30SCritTail.md)
satisfy
\[
                              G_i(q)\le K/10                       \tag{3}
\]
throughout (1) for large \(T\). Indeed the dual minimum is
\(\gg\lambda_i(q)^2\) by the elementary successive-minima
bounds there, so the two first gaps are at most
\(5\gamma T+O(1)\).

Append the following independent multipliers to \(B\).

1. Use the small multiplicatively asymptotically invariant
   multiplier \(u\) from
   [Digits](Dec30SCritDigits.md#recovering-an-observation-on-a-common-squarefree-modulus),
   including its fixed factor at \(3n\).
2. Use fair bits on all primes away from \(3n\) up to
   \(2K_0^{1+1/10}\).
3. Among the \(d\asymp T^2/\log T\) primes in \([T^2,2T^2]\),
   take a uniform subset of exactly
   \(D=\lfloor100K/s\rfloor\) primes and include their product.
4. Append one uniformly chosen prime in
   \([e^{K/4},2e^{K/4}]\).

All prime counts use [the elementary dyadic bound](Dec30BAInert.md#dyadic-intervals).
In the third choice we allow intermediate layers with the subset
size \(D'\) anywhere from \(D/3\) to \(3D\). Even then the log
cost of the four multipliers is at most \(400K+o(T)<\tau T\).
The same holds before step 4. The law of step 3 is the uniform
law on its indicated layer throughout. There is no conditioning
on a low-probability binomial event in the estimates below.

## Starting the homogeneous estimate on a sparse layer

Fix a row. For \(D/2\le D'\le 2D\), we claim
\[
           \Pr_{D'}(G\ge h)\le e^{-h/3}
                           \qquad(K_0/4\le h\le K_0).             \tag{4}
\]
We can freeze all choices outside step 3.
For either the primal or dual gap at least \(h\), take its
unique shortest line. As in
[Tail](Dec30SCritTail.md#motion-of-the-two-gaps), matching of
any bit prime by this line depends just on the fixed base
and the line. On activation of a match its length decreases by
a factor at least \(p^{1/3}\), in either lattice.
On deletion of a nonmatch the same holds.

Put \(t=\lceil4K/s\rceil\).
There are fewer than \(t\) inactive matches and fewer than
\(t\) active nonmatches. Otherwise add or delete that many,
respectively. The new normalized shortest length is
\(O(e^{-4K/3})\), contradicting (3) by (1) of Tail.
The destination layer is within \([D/3,3D]\).

Now delete \(k=\lfloor(h-1)/(s+1)\rfloor\) active **matches**.
Their product has logarithm \(<h\), so the line remains the
unique shortest in the chosen lattice. Indeed each normalized
length changes by a factor in an interval whose endpoint ratio
is the deleted product, by the elementary lattice inclusions in
Tail. This argument for deleting matches applies also to the
dual lattice, even though the shortening in the opposite
direction there can be weaker.

Each source has at least \(\binom{D'-t}k\) destinations.
Each destination in layer \(D'-k\) has at most
\(\binom{t+k}k\) sources in this case since it determines
the line, with at most \(t+k\) inactive matches if any such
source exists. For the two gaps together the source fraction
is at most
\[
  2\frac{\binom d{D'-k}}{\binom d{D'}}
             \frac{\binom{t+k}k}{\binom{D'-t}k}
       \le 2\left(\frac{C_0 D}{d}\right)^k
       \le e^{-h/3}
\]
for large \(T\). The first inequality uses \(k=o(D)\),
\(t\le D/10\), and the last uses
\(\log(d/D)=s/2+O_\tau(1)\). This proves (4).

## Starting the affine estimate

Put \(H(q)=\log(q^{4/3}/M(q))\) for this row.
At every layer needed below,
\[
                     \Pr_{D'}(H\ge K)\le e^{-K/8}                 \tag{5}
\]
for large \(T\) by the one-prime starting argument of
[WeakTail](Dec30SCritWeakTail.md#large-initial-thresholds-at-sublinear-cost).
Its assumptions are (3) before adding the final prime,
logarithmic size \(O(T)\), and absence of an integral solution.
All three hold here.

We claim \(\Pr_D(H\ge K_0)\le e^{-K_0/1000}\).
Freeze the choices apart from step 3, and label each source
with \(H\ge K_0\) by one minimizing representative.
Use matching of labels as in WeakTail.
Let \(a=1/100\) and \(R=\lfloor d e^{-as}\rfloor\).
Then \(R/D\to\infty\).

* If at least \(R\) inactive primes match the label, add
  \(t=\lceil K/s\rceil\) of them. The label remains available,
  so the destination has \(H\ge K\). Averaging also over all
  frozen choices, the source fraction is at most
  \[
       \frac{\binom d{D+t}}{\binom dD}
           \frac{\binom{D+t}t}{\binom Rt}\, e^{-K/8}
          =\frac{\binom{d-D}t}{\binom Rt}\,e^{-K/8}
          \le e^{-K/12}
  \]
  by (5) at layer \(D+t\).
* Otherwise remove \(k=\lfloor3K_0/(8(s+1))\rfloor\) active
  primes. Every source has \(\binom Dk\) destinations. At each
  destination \(q'\), the label has size at most
  \(e^{-K_0/2}(q')^{4/3}\). When \(G(q')\le K_0/4\) there is
  at most one possible label by the difference-lattice bound
  in WeakTail. If it has a source at all, at most \(R+k\)
  inactive bits match it. The fraction of sources accounted
  for by these destinations, counting incidences and dividing
  by the full outgoing degree, is bounded by
  \[
       \frac{\binom d{D-k}}{\binom dD}
           \frac{\binom{R+k}k}{\binom Dk}
       =\frac{\binom{R+k}k}{\binom{d-D+k}k}
       \le\exp(-3a K_0/8+o(K_0)).
  \]
  At destinations with \(G>K_0/4\), use the full reverse degree
  \(\binom{d-D+k}k\). After averaging this costs only
  \(e^{-K_0/12}\) by (4) at layer \(D-k\).

This proves the claim. The counts use all bit choices at the
specified layer, so averaging over the frozen choices before
using (5) or (4) is valid.

## The limit

Apply the fair-bit iteration of
[WeakTail](Dec30SCritWeakTail.md#large-initial-thresholds-at-sublinear-cost)
from \(K_0\) downwards, with \(\eta=1/10\).
The starting homogeneous rate in (4) exceeds \(\eta/10\),
and the affine rate \(1/1000\) exceeds the required
\((\eta/20)(\eta/8)/100\).
The deterministic bound there at its top scale served only
to supply the top tail inequality. Thus in the present law
each row has tight linear lattices and negligible probability
of an arbitrarily small normalized affine minimum.

As in [Digits](Dec30SCritDigits.md#the-product-limit), failure
of (2) along a sequence would give a simultaneous all-prime
invariant probability on the product, off every affine zero
section, with the minimum of the affine observables bounded
by \(C(3|n|)^{1/3}\). Here step 1 supplies asymptotic invariance,
and the bounds are uniform even for changing local systems.
This contradicts [Joint](Dec30SCritJoint.md), proving (2).

## Eliminating a row by a single multiplier

Now fix \(k\ge1\) rows and use (1) at \(e^{T/2}\le B\le e^T\).
There is a constant
\[
                           c=\tau\,10^{-8k}                       \tag{6}
\]
such that some index \(i\), \(q=Bm\) with \(m\le e^{\tau T}\),
and \(0\ne v\in L_i(q)\), \(a\in\mathbb Z\), satisfy
\[
 \begin{split}
       \|v\|&\le e^{-cT}q^{2/3},\qquad |a|\le q^2,\\
       a&\equiv D_n v\cdot Z_i(h)\bmod h
                                      \qquad(1\le h\le e^{cT}).
 \end{split}                                                       \tag{7}
\]
The row in this conclusion may depend on \(B,T\).
It need not have the height bound at \(q\).

For the proof start with all rows available.
At stage \(j=1,\ldots,k\) use (2) for the remaining rows with
\(\tau_j=(\tau/2)10^{-8(j-1)}\) and the current base \(B_j\),
starting at \(B_1=B\). Write \(\gamma_j=\tau_j/10^6\).
We have a shortest vector \(v\) in a row \(i\) at a modulus
\(q_j=B_j m_j\), with \(\log m_j\le\tau_jT\) and
\(\|v\|\le e^{-\gamma_jT}q_j^{2/3}\).
Take \(a\) the centered representative of
\(D_n v\cdot Z_i(q_j)\bmod q_j^2\).
If this row has \(M_i(q_j u)\le C(q_j u)^{4/3}\) with
\(u\le\exp(\gamma_j T/4)\), then exactly
\[
                         a=D_n v\cdot Z_i(q_j u).                 \tag{8}
\]
Indeed (3) of Cross gives the congruence and the size bound
is \(O_{n,C}(e^{-2\gamma_jT/3}q_j^2)=o(q_j^2)\).

If the last congruences of (7) all hold, we are done, since
\(\gamma_j\ge50c\). Otherwise choose a violating \(h\le e^{cT}\)
and put \(B_{j+1}=q_j h\). The current row is impossible as
a short row at every further tested multiple of \(B_{j+1}\),
by (8) and compatibility. In detail
\[
          c+\sum_{s>j}(\tau_s+c)<\gamma_j/4 ,
       \qquad \sum_{s=1}^k(\tau_s+c)<\tau .
\]
Thus all later multipliers are within the indicated budget
of every excluded row, every base has log size at most \(2T\),
and the remaining rows retain (1) on the ranges for (2).
Removing the last row would contradict (1) at the final
multiple \(B_{k+1}\). This proves (7).
