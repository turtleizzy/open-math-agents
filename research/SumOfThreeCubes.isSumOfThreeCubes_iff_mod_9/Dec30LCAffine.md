# A lower tail for the distance to a cubic residue class

This is a paper argument. Its main inputs are the
[one-prime window with extra factors](Dec30SCritSingle.md)
and the [sharp homogeneous estimate](Dec30SCritTail.md), also on
paper. The final implication uses the separate
[affine density argument](Dec29FXAffineRigid.md). We isolate the
elementary contradiction with that last input.

Let \(n\) be an integer and \(F(X)=\sum_i X_i^3\) for integral triples.
A critical row \(T\) means
\[
 \begin{gathered}
 T(b)\equiv T(q)\pmod b\quad(0<b\mid q),\qquad
 F(T(q))\equiv n\pmod{q^2},\\
 \|T(q)\|_\infty\le C q^{4/3}\quad(q\text{ sufficiently large}).
 \end{gathered}
\]
For each prime \(p\) put \(U_p=\lim_{i\to\infty}T(p^i)\).
For positive integers \(q\), let \(\mathcal C(q)\) consist of all
integral \(Z\) satisfying
\[
       Z\equiv T(q)\pmod q,\qquad F(Z)\equiv n\pmod{q^2}.
\]
Let \(M(q)\) be the least maximum norm occurring in \(\mathcal C(q)\).
We use natural logarithms.

**Claim under the cited inputs.** Existence of a critical row is
equivalent to integral representability of \(n\) by three signed
cubes. The forward implication is the substance here. The constant
row proves the reverse, including at zero. What remains for the
general three-cubes problem is to produce a critical row for each
admissible level, or to find a level where this is impossible.
The [logarithmic row cover](Dec30RN.md) allows the row to vary
with the test moduli and does not suffice.

## Sampling the moduli

Assume a critical row and no representation. In particular \(n\ne0\).
Use primes \(\mathcal P\) outside \(3n\). At these primes
\(P_p=(U_{p,i}^2)_i\) is primitive. Put \(L(q)\) equal to the lattice
of integer vectors along \(P_p\) modulo every prime power exactly
dividing \(q\), and \(\Lambda(q)=q^{-2/3}L(q)\), for moduli supported
on \(\mathcal P\). Taylor expansion at \(T(q)\) gives
\[
 q^{-4/3}\mathcal C(q)
       = q^{-4/3}T(q)+\Lambda(q)^* .                                \tag{1}
\]
Indeed the difference is \(qv\) with \(P_p\cdot v\equiv0\bmod p^e\)
at \(p^e\Vert q\), as 3 is invertible. In particular at a divisor
the congruence class contains that at the larger modulus.
Membership at several moduli is equivalent to membership at
their lcm.

Choose one fixed active prime in \(\mathcal P\), available by
[local rationality](Dec30QCLocal.md). Use the one-prime window result
with this prime. Write \(D=10^7\). For arbitrarily large \(X\),
with \(T_0=\log X\), it gives
\(\lambda_1(\Lambda(q))\gg T_0^{-D/3}\)
throughout the window \([X,X^{1.01}]\) when the part of \(q\)
away from that prime is at most \(q^{1/100}\).
By the product bound for successive minima, and duality, we get
\[
 \lambda_1(\Lambda(q)^*)\gg T_0^{-2D/3},\qquad
 G(q)\le D\log T_0+O(1),
\]
where \(G\) is the larger of the logarithmic first gaps in
\(\Lambda,\Lambda^*\), as in [the homogeneous estimate](Dec30SCritTail.md).

Take \(K=32D\log T_0\). Use the following independent choices in
forming \(q\).

1. Start at a power of the fixed active prime between
   \(X^{1.003}\) and \(X^{1.004}\).
2. Multiply by a random integer \(m\) supported on \(\mathcal P\)
   with log size \(o(T_0)\) uniformly, whose distribution is
   asymptotically invariant in total variation under multiplication
   by every fixed prime of \(\mathcal P\). For instance, take each
   exponent for primes up to \(\log T_0\) independently uniform
   from zero through \(\lfloor\log T_0\rfloor\).
3. Multiply by \(\prod p^{X_p}\), using independent fair bits for
   \(p\in\mathcal P,\ p\le2\exp(\sqrt K)\).
4. Multiply by a prime \(p_0\) uniformly chosen in
   \([T_0^{8D},2T_0^{8D}]\cap\mathcal P\).

The total logarithmic cost of the last three steps is \(o(T_0)\),
so all possible outcomes stay inside the window and its allowance.
This also holds before step 4. In particular \(G\le K\) throughout
the cube of step 3, for each setting of the other choices. Our
distribution is multiplicatively Følner on \(\mathcal P\) by
step 2, since convolution cannot increase total variation.

For any such modulus put
\[
   H(q)=\log(q^{4/3}/M(q)),\qquad f(h)=\Pr\{H(q)\ge h\}.
\]
Zero cannot occur as a representative at these large moduli,
since \(q^2\nmid n\). We will prove for a fixed \(h_0\)
\[
                  f(h)\le e^{-h/16}\qquad(h_0\le h\le K).          \tag{2}
\]

## One extra prime starts the estimate

Condition on the first three steps, with product \(b\). Fix any
minimizer \(Z_b\) at \(b\), independently of the extra prime. If
\(H(bp_0)\ge K\), a minimizer at \(bp_0\) belongs to \(\mathcal C(b)\)
and has maximum norm at most
\[
        e^{-K}(2T_0^{8D})^{4/3} b^{4/3}=o(T_0^{-2D/3} b^{4/3}).
\]
It must be \(Z_b\), since two such points would contradict
the lower bound on the dual minimum at \(b\) in (1).
Consequently \(p_0^2\mid F(Z_b)-n\). The integer on the right
is nonzero by nonrepresentation. Its log absolute value is
\(O(T_0)\), by the row bound at \(b\). It allows only
\(O(T_0/\log T_0)\) distinct extra primes. The prime number
theorem gives
\[
                    f(K)\ll T_0^{1-8D}\le e^{-K/8}                 \tag{3}
\]
for sufficiently large \(T_0\), absorbing the implied constant.

## Counting upward and downward moves

Let \(h\) be large, \(h<K,\ L=\min(h^2,K),\ s=\sqrt h\).
Use only the \(d\asymp e^s/s\) bits whose primes lie in
\([e^s,2e^s]\cap\mathcal P\). Fix all other choices while counting
in this \(d\)-cube. Write \(b\) for its base modulus, allowing it
to contain any of these \(d\) primes. Thus each vertex has the form
\(q=b\prod_{p\in I}p\). For any integral triple \(Z\) say a prime
matches \(Z\) if
\[
                          Z\in\mathcal C(bp).
\]
This test uses the fixed base \(b\), independent of \(I\).
For \(Z\in\mathcal C(q)\), every active bit in \(I\) matches.
Any set of inactive matching bits may be added while keeping \(Z\)
in the resulting class, by the lcm property.

Fix \(a\in[1/32,1/8]\) and put
\[
                   R=\lfloor d e^{-(4/3)a s}\rfloor .
\]
This exceeds any fixed power of \(h\) for sufficiently large \(h\).
At each vertex with \(H(q)\ge h\), choose a single minimizer \(Z\).
Vertices with fewer than \(d/4\) active bits constitute at most
\(e^{-c d}\) of the cube. For the others use two cases.

**Many inactive matches.** If at least \(R\) inactive bits match
\(Z\), add
\[
                  t=\left\lceil\frac{3(L-h)}{4s}\right\rceil
\]
of them. The new vertex satisfies \(H\ge L\), since the norm
allowance grows by at least \(e^{4ts/3}\) while the same \(Z\)
is available. There are at least \(\binom Rt\) images per source
and at most \(\binom dt\) sources per image. Their ratio in the
reverse direction is at most
\[
      \binom dt/\binom Rt
        \le (2d/R)^t
        \le \exp\big(a(L-h)+O(L/\sqrt h)\big).                  \tag{4}
\]
Here \(t=O(1+L/s)\), and the ceiling costs \(O(s)\) in the
exponent, covered by \(O(L/\sqrt h)\).

**Few inactive matches.** Otherwise remove
\[
                   k=\left\lfloor\frac{3h}{4(s+1)}\right\rfloor
\]
active bits. The new modulus \(q'\) is smaller by at most
\(e^{3h/4}\), so \(Z\in\mathcal C(q')\) and \(\|Z\|_\infty\le
(q')^{4/3}\). There are at least \(\binom{\lfloor d/4\rfloor}{k}\)
images per source. At each image \(q'\) the number of incoming
sources is bounded by
\[
           \min\left\{\binom dk,\ N(q')\binom{R+k}k\right\},
 \qquad N(q')=\#\{Z\in\mathcal C(q'):\|Z\|_\infty\le(q')^{4/3}\}.
\]
Indeed for each possible source label \(Z\), fewer than \(R+k\)
inactive bits at the image match \(Z\) if there is a source with
that label at all. Any reverse move uses only such bits.
This counts **all** eligible labels at \(q'\). The label from the
source need not be the chosen minimizer there.

Dividing the incoming bound by the lower bound on outgoing degree
gives at most
\[
                \exp\big(-a h+O(\sqrt h)\big)
                      \min\{N(q'),e^{2h}\}.                     \tag{5}
\]
In fact the ratio with numerator \(\binom{R+k}k\) is at most
\((16R/d)^k\), and with numerator \(\binom dk\) it is at most
\(8^k\). Now average over the whole cube **and all frozen choices**.
The last factor in (5) has expectation at most
\(\exp(O(\sqrt h\log h))\) by
[(4) of the sharp homogeneous estimate](Dec30SCritTail.md)
and (1). This use of a truncated first moment avoids any need
for uniform separation across the smaller moduli.

Combining the counts, for some fixed \(C_1\ge1\),
\[
 f(h)\le
   e^{-ah+C_1\sqrt h\log h}
      + e^{a(L-h)+C_1 L/\sqrt h} f(L).                          \tag{6}
\]
The estimates apply to fractions of vertices, so the independent
choices can indeed be averaged out. The bit sets for different
applications of (6) may overlap.

## Iteration

Start at any \(h_0\le h<K\), repeatedly square the threshold,
and stop at \(K\) by truncating the last step. Work backwards
from (3) with rate \(b_0=1/8\). If the current bound at \(L\)
is \(f(L)\le e^{-b L}\), use \(a=b-2C_1/\sqrt h\) in (6).
The second summand is then at most
\(e^{-a h-C_1 L/\sqrt h}\). It follows for large \(h\) that
\[
                f(h)\le
       \exp\big(-(b-4C_1\log h/\sqrt h)h\big).
\]
All the rates and choices of \(a\) remain in the allowed range because
the total loss is bounded by
\(4C_1\sum_{j\ge0}2^j\log h_0/h_0^{2^j/2}<1/16\) for
\(h_0\) sufficiently large. This proves (2).

## Contradiction and exact scope

For every fixed sufficiently large \(h\), (2) implies that with
probability at least \(1-e^{-h/16}\),
\(M(q)>e^{-h}q^{4/3}\). The first minimum of the normalized
difference lattice \(\Lambda(q)^*\) is tight away from zero by
the homogeneous tail bound. Taking \(h\) large and fixed, the
probability that both normalized minima (the distance to the
coset and the shortest nonzero difference, in maximum norm)
exceed \(e^{-h}\) is bounded away from zero. This contradicts
[(2) of the affine density theorem](Dec29FXAffineRigid.md) for
the multiplicatively Følner distributions just constructed.

Thus a critical row on a nonrepresented level is excluded provided
the cited paper inputs hold. The argument uses the original
unrestricted all-moduli height condition and draws no conclusion
from height control on just a single prime's powers. None of the
asymptotic counting, entropy, or combined implication in this note
is presently certified in Lean.
