# Three quadratic equations, one cubic and a divisibility test

Let \(n\) be a signed noncube and \(d\) a nonzero integer. The desired scale is \(d=1\). Use the notation
\[
 I=\mathbb Z[\omega],\quad \omega^2+\omega+1=0,\qquad
 \theta^3=n,\quad K=I[\theta].
\]
A bar interchanges \(\omega,\omega^2\) and fixes \(\theta\). Let \(\sigma\) take \(\theta\) to \(\omega\theta\) and fix \(I\). Write \(Q(u)=u\bar u\) on \(I\), \([u,v]=u\bar v+\bar u v\), and use the cubic norm and adjugate
\[
 \begin{aligned}
  N(r+s\theta+t\theta^2)&=r^3+ns^3+n^2t^3-3nrst,\\
  (r+s\theta+t\theta^2)^\#&=(r^2-nst)+(nt^2-rs)\theta+(s^2-rt)\theta^2 .
 \end{aligned}
\]

## The integer test

Take a twist \(q\in I\), with \(1\le\delta=Q(q)\le2239488 n^2\). Put \(e=\delta^4\). The variables are \(D=r+s\theta+t\theta^2\) with \(r,s,t\in I\), and \(z,S\in\mathbb Z,\ S\ne0\). Write
\[
                     V_0+\omega V_1=\bar q^2 ND,\qquad k=nd^3-z^3.
\]
The system is
\[
\begin{aligned}
 Q(r)+n[s,t]&=\delta^2 z^2,\\
 [r,s]+n Q(t)&=\delta^2 dz,\\
 [r,t]+Q(s)&=\delta^2 d^2,\\
 2V_1-V_0&=e(S^3-2k).
\end{aligned}                                                       \tag{1}
\]
The first three equations mean \(D\bar D=\delta^2(d\theta-z)^\#\). Add **one** of the following equivalent conditions, where equivalence assumes (1).

1. \(2eS^2\mid eS^3+V_0\).
2. \(S\mid k\).
3. \(S\mid c k\) for some \(c\in\mathbb Z\) with \(3c\) squarefree.

If \(3S\) is squarefree, take \(c=S\), so there is no divisibility test.

At \(d=1\) this is a necessary and sufficient criterion for an integer sum of three cubes, with no assumption of squarefreeness. Each solution gives a row with the same \(z\) and \(S=x+y\), and each row recovers the pair in order by
\[
             x=\frac{eS^3+V_0}{2eS^2},\qquad y=S-x.
\]
[Exact equivalence in Lean, including the original universal proposition](Dec27HermitianCriterion.lean) · [Reconstruction](Dec27HermitianTest.lean) · [Squarefree multiplier](Dec27HermitianFree.lean)

## Why the divisibility conditions agree

Taking cubic norms of the quadratic equations gives \(Q(V)=e^2 k^2\). Therefore
\[
          3 V_0^2=4Q(V)-(2V_1-V_0)^2=e^2 S^3(4k-S^3).                \tag{2}
\]
The first divisibility gives integral \(x,y\) by the displayed formulas, and (2) yields \(x^3+y^3=k\). This gives the second condition since \(k=S(x^2-xy+y^2)\). The third follows by taking \(c=1\).

Conversely assume the third, writing \(c k=S L\). Put \(u=V_0/(eS^2)\). By (2)
\[
                   3c u^2=4L-c S^2.
\]
A rational square has square denominator in lowest terms, so \(u\in\mathbb Z\). Also \(4\mid c(S^2+3u^2)\) and \(4\nmid c\), hence \(S\equiv u\bmod2\). This gives the first condition.

## The construction from a triple

Use the [nine-coefficient norm grid](Dec26Grid.md) with \(C=x+\omega y\), \(S=x+y\). For \(d=1\) every solution lifts with \(q\) in the stated finite range and integral \(A\in\mathbb Z[\theta], B\in K\) such that
\[
       NB=q C,\qquad A B\bar B=\delta(d\theta-z),\qquad NA=\delta^2 S .
\]
Put \(D=\sigma(A) B^\#\). Since \(\sigma(A)\overline{\sigma(A)}=A^\#\), we have
\[
  D\bar D=(A B\bar B)^\#=\delta^2(d\theta-z)^\#,\qquad
  \bar q^2 ND=\bar q^2(NA)(NB)^2=eS C^2 .
\]
This implies the cubic equation and the first divisibility. The sign of \(V_0\) gives the ordered difference \(x-y\). At \(d=1\), \(S=0\) would force \(n=z^3\). [Rotation and adjugate in Lean](Dec27Hermitian.lean)

For arbitrary positive modulus \(M\) and bound \(L\), the [fixed twist theorem](Dec26GridFixed.lean) gives arbitrarily large squarefree \(d>1\) congruent to one modulo \(M\), with all prime factors above \(L\) and coprime to \(n\), if \(n\) is admissible. The lift has \(\gcd(d,z)=1\), so \(S=0\) is again impossible. The same compression works with a single twist outside the modulus and bound quantifiers. This is the theorem `fixed` in [Dec27HermitianCriterion.lean](Dec27HermitianCriterion.lean). It gives exact rows for dilated levels. Existence at \(d=1\) for every admissible noncube remains unproved.
