# A denominator obstruction from a companion point

Let \(M\) be any signed integer. Suppose that integers \(a,v,e\) satisfy
\[
 v^2-a^3=M e^6,\qquad a\equiv2\pmod4,\qquad
 \gcd(v,a)=\gcd(v,6)=1.
\]
**Every rational pair \(x^3+y^3=2M\) has even reduced denominator.** One can exchange \(x\) and \(y\). In fact their reduced denominators are equal. Neither cubefreeness nor any assumption on rank or the Tate–Shafarevich group is needed.

The [Lean theorem forced_even](Dec26NormTriple.lean) uses the companion point \((a/e^2,v/e^3)\) on \(V^2=A^3+M\). The same file proves **no_coordinate** on the original problem. Given \(n,z\), any such mark with \(2(v^2-a^3)=(n-z^3)e^6\) rules out all integer triples with that \(z\). The hypotheses force \(e\) odd. The argument applies equally to \(z^3>n\). It supplies a test for one coordinate, with no assertion that all coordinates at some level fail.

For example \(v=5,a=2,e=1\) gives \(2M=34\). Lean [checks](Dec26NormCompanion.lean) both
\[
              (631/182)^3+(-359/182)^3=34
\]
and the universal even-denominator conclusion. The condition \(3\nmid v\) matters even with the others in place. Taking \(v=3,a=2,e=1\) gives \(2M=2=1^3+1^3\).

## Proof

### Moving the mark away from three

Write \(a=2u\), \(t=u^3\), \(m=M e^6=v^2-8t\). Define
\[
\begin{aligned}
 A&=8t^3-96t^2m+6tm^2+m^3,\\
 B&=v(t-m)(8t^3+228t^2m+6tm^2+m^3),\\
 f&=3u(2t+m).
\end{aligned}
\]
These are the weighted coordinates from tripling on the companion curve. Direct expansion gives \(B^2-A^3=m f^6\). We have \(A\equiv3\bmod4\), \(m f^6\equiv1\bmod4\), and \(A\equiv v^6\bmod3\), so \(3\nmid AB\). Also \(\gcd(A,B)=1\). Indeed \(m\) is prime to \(2u\), \(A\equiv m^3\bmod u\), \(A\equiv8t^3\bmod m\), and
\[
                  A\equiv (6t)^3\bmod (2t+m).
\]
Here \(2t+m\) is odd, prime to \(t\), and congruent to \(v^2\bmod3\). Thus \(A\) is prime to \(m f\). All these checks are in [triple_point](Dec26NormTriple.lean). A putative pair of odd denominator can be multiplied by \((ef)^2\) without losing this property. Its new level is \(2(B^2-A^3)\).

### Reducing the midpoint

Write the scaled pair as \((X/T,Y/T)\) with \(T>0\) odd, \(\gcd(X,T)=1\). The common-denominator assertion follows from \(x^3=D-y^3\) by taking denominators. Parity gives \(X=m_0+\ell,\ Y=m_0-\ell\) with integers \(m_0,\ell\). Put \(m_0=cg,\ T=bg,\ b,g>0,\ \gcd(c,b)=1\). Then
\[
  (B^2-A^3)b^3 g^2=c(c^2g^2+3\ell^2).
\]
In particular \(c\ne0\). Set \(K=3cb,\ R=c+Ab,\ Q=c^2-Abc+A^2b^2=R^2-AK\). Reducing modulo four gives \(K\equiv Q\equiv3\bmod4\). Also \(3\nmid R\). Otherwise \(3\nmid b,c\), since \(3\nmid A\). The equation reduced modulo three forces \(3\mid g\) and then \(3\mid\ell\), contradicting primitivity. The key identity is
\[
                (B b^2g)^2-K\ell^2=Q\,bR\,g^2.
\]
See [midpoint](Dec26NormDenominator.lean), [the residue tests](Dec26NormLink.lean) and [the rational reduction](Dec26NormCompanion.lean).

### Cancelling all common factors

The subtle case is \(d=\gcd(c,A)>1\). Write \(c=dU,\ A=dr\). The integer \(H=(B^2-A^3)b^3\) is prime to \(d\), so \(d\mid g^2\). Now \(d\) is prime to \(E=c^2g^2+3\ell^2\), since it is prime to three and primitivity excludes any common divisor with \(\ell\). From \(Hg^2=dUE\) we obtain
\[
                    d=i^2L,\qquad L\mid U.
\]
Indeed write \(d=ih,\ g=wh\) with coprime \(i,w\). Then \(d\mid g^2\) implies \(i\mid h\). Put \(h=iL\) and cancel \(d\) in the equation to get \(UE=Hw^2 L\). This is the [square extraction lemma](Dec26NormSplit.lean).

Put \(K_0=3Ub,\ R_0=U+rb,\ Q_0=R_0^2-rK_0\). Then \(L\mid K_0\), \(Q_0>0\), \(K_0 L\equiv Q_0\equiv3\bmod4\), and
\[
           (B b^2g)^2-(K_0L)(i\ell)^2=Q_0\,(b L R_0)\,(d i g)^2.
\]
One has \(\gcd(R_0,r K_0)=1\), hence \(\gcd(Q_0,b L R_0)=1\). For the reverse Jacobi symbol, \(Q_0\) is a unit square modulo both \(|K_0|\) and \(L\). The symbol modulo \(|K_0 L|\) is their product even if the two factors overlap. Quadratic reciprocity now gives
\[
                        \left(\frac{K_0L}{Q_0}\right)=-1.
\]
For negative \(K_0\), the sign comes from the symbol of \(-1\), since \(|K_0L|\equiv1\bmod4\). A prime in \(Q_0\) at which \(K_0L\) is a nonsquare must therefore occur to odd order. Its order in the quadratic norm on the left is even, a contradiction. Lean [cancels the factors](Dec26NormCancel.lean) and [proves the signed reciprocity and norm assertion](Dec26NormParity.lean) by descent, using no class field theory.

The [ray calculations](Dec26StrictReview.md) give other tests and the independent class-group computation for 34. They are not used anywhere in this proof.
