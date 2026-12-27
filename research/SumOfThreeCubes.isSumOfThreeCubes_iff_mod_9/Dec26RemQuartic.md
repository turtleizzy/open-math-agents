# A quartic with integer coefficients at every level \(3N\)

This gives a sufficient root condition without any side congruences, and an exact description of the triples it produces. The [interpolation result](Dec26Rem.md) explains the factors of three.

## Forms

Let \(N,a,b,c,e\) be integers. Set \(F=T^3-12N\) and
\[
\begin{aligned}
 P={}&-N(12ac+b^2)-(2Nbc+3a^2)T-(Nc^2+ab)T^2,\\
 Q={}&18N(2Nbc^2+6a^2c+ab^2)\\
    &+(12N^2 c^3+36Nabc+Nb^3+18a^3)T\\
    &+3(6Nac^2+Nb^2c+3a^2b)T^2 .
\end{aligned}
\]
The following division is exact in \(\mathbb Z[T]\). Use the polynomial quotient, including at zeros of \(F\).
\[
 K=\frac{TQ^2+12P^3}{F},\qquad
 R=3+K+2eTQ+e^2TF.
\]
The coefficients of \(K\) and the identity are in [RemForms](Dec26RemForms.lean). In particular
\[
 R(0)=3+N^2(12ac+b^2)^3,\qquad [T^4]R=e^2 .
\]
The degree may drop when \(e=0\).

## Exact range

Every integer root \(s\) of \(R\) supplies
\[
        z=P(s),\quad d=\frac{Q(s)+eF(s)}3,\quad
        x=\frac{s+d}2,\qquad y=\frac{s-d}2,\qquad x^3+y^3+z^3=3N .
\]
For fixed \(N,s\), as \(a,b,c,e\) vary the triples obtained are **exactly** those with
\[
\begin{gathered}
   x+y=s,\quad x^3+y^3+z^3=3N,\quad \gcd(s^3-12N,z)=1,\\
    s\text{ odd}\quad\text{or}\quad x,y,z\text{ all odd}.
\end{gathered}
\]
In the construction one can impose \(3a+sb=1\) without losing a single such ordered triple. If \(3\nmid N\), every root with this normalization has \(e\equiv1\bmod3\).

[Lean proof of both directions and normalization](Dec26RemRange.lean)

| \(3N\) | \((a,b,c,e)\) | \(s\) | \((x,y,z)\) |
|---|---|---|---|
| 3 | \((1,-1,-1,-5)\) | 2 | \((1,1,1)\) |
| 6 | \((-1,4,-2,-5)\) | 1 | \((236,-235,-55)\) |
| 21 | \((7,-4,-1,-11)\) | 5 | \((16,-11,-14)\) |

The general theorem does not require admissibility of \(3N\) as a hypothesis, since all multiples of three are admissible. We have no proof that every \(N\) admits a root. A level might also have triples outside the displayed range.

## From a root to a triple

Write \(J=Q+eF\). By construction
\[
                  3F+TJ^2+12P^3=FR.                           \tag{1}
\]
If \(R(s)=0\) then \(3\mid J(s)\), by reduction at three when \(3\nmid s\), and by the formula for \(Q\) otherwise. Equation (1) gives \(s^3+3sd^2+4z^3=12N\). For odd \(s\) this forces odd \(d\), and for even \(s\) the formula for \(J\) forces even \(d\). [Integrality and transfer](Dec26RemRoot.lean)

To see that \(3\nmid s\), note that at multiples of three we have \(R(s)\equiv R(0)\bmod9\), which cannot vanish. Now suppose a prime \(p\) divides both \(F(s)\) and \(P(s)\). If \(p\mid s\), then \(p\mid N(12ac+b^2)\), forcing \(R(s)\equiv3\bmod p\). Otherwise \(p\mid J(s)\) by (1). Differentiate (1) and evaluate at \(s\). Modulo \(p\) this gives \(9s^2=0\). Both cases force \(p=3\), impossible since \(3\nmid s\) and \(F(s)\equiv s^3\bmod3\). [Derivative identity](Dec26RemDiff.lean) · [Coprimality](Dec26RemCoprime.lean)

Suppose \(s\) is even. Reduction of \(R(0)\) modulo two gives \(N,b\) odd. Then \(z\) is odd and
\[
                 3d\equiv 2a+s\bmod4.
\]
If \(x\) is even, this forces \(a\) even and \(P(s)\equiv-N\bmod8\). The latter follows by expanding \(P\) and using \(b^2\equiv1\bmod8\) and \(2\mid(s/2)c(b+(s/2)c)\). But \(x,y\) even gives \(3N\equiv z^3\equiv z\bmod8\), impossible for odd \(N\). Thus both \(x,y\) are odd. [Parity proof](Dec26RemParity.lean)

## From a triple to a root

For odd \(s\), write \(f=F(s)\). We have \(\gcd(f,2z)=1\). The construction in [the interpolation note](Dec26Rem.md) gives \(6a=2-2sb\) and
\[
               P(s)=z,\qquad Q(s)+ef=3(x-y)
\]
for an integer \(e\). Thus \(R(s)=0\) using (1) and \(f\ne0\). [Odd-sum proof](Dec26RemPrimitive.lean)

For even \(s\) we are given three odd coordinates. Write \(s=2r\), so \(f=4m\) with \(m=2r^3-3N\) odd. Since \((m,2z)=1\), choose \(v\) modulo \(m\) with
\[
  d\equiv-2vz\bmod m,\qquad z\equiv-3s v^2\bmod m .
\]
The second congruence follows from the first and the level equation by cancellation of \((2z)^2\). In particular \((m,6s)=1\). Choose **odd** \(t\) with \(2-st\equiv6v\bmod m\). As before,
\[
               fc=3z-s^2t+3Nt^2+s.
\]
The right side is divisible by \(m\). It is also divisible by four, because \(3N\equiv s+z\bmod4\) and \(t^2\equiv1\bmod4\). Hence \(c\) is integral. Put \(b=t+sc\), which is odd. Reducing the last identity at three gives \(3\mid1-sb\), using \(3\nmid s\) from \(m\) prime to three. Define \(a=(1-sb)/3\), also odd. The computation for odd sums now gives \(P(s)=z\) and \(Q(s)\equiv3d\bmod m\). Finally \(Q(s)\equiv2a+s\equiv3d\bmod4\) since \(x\) and \(a\) are odd. Therefore \(Q(s)+ef=3d\) for some integer \(e\), as required. [Residues modulo \(m\) and four](Dec26RemOdd.lean) · [Even-sum construction](Dec26RemEven.lean)
