# A growth threshold for families with a fixed rational center

Put \(F(X)=\sum_{i=0}^2 X_i^3\), \(J(X)=(X_0^2,X_1^2,X_2^2)\), and
\(\|X\|=\max_i |X_i|\). A row at signed level \(n\) consists of an integer
triple \(T(q)\) for each positive integer \(q\), satisfying
\[
 q\mid r\ \Longrightarrow\ T(r)\equiv T(q)\pmod q,\qquad
 F(T(q))\equiv n\pmod {q^2}.
\]
It has a center \(A/D\), with \(A\in\mathbb Z^3,\ 0\ne D\in\mathbb Z\),
if for some positive integer \(E\),
\[
             DT(1+Er)\equiv A\pmod {1+Er}\qquad(r\ge0).
\]
In particular this includes fixing a single rational point at all primes
outside a finite set. The level identity \(F(A)=nD^3\) follows by
reduction modulo every \(1+Er\).

**Theorem.** For a noncube \(n\), if a row with this center satisfies
\(\|T(q)\|=O(q^{1+\eta})\) for some
\(\eta<(\sqrt3-1)/2=0.3660254\ldots\), then \(D\) divides every entry of
\(A\). In particular the center is an integer solution.

For the proof we may take \(\eta=a/b\) rational, \(a\ge0,\ b>0\), by
increasing the exponent slightly. The Lean theorem
[Fixed.integral](Dec29RootBarrierIntegral.lean) uses the exact inequalities
\(2a(a+b)<b^2\) and \(\|T(q)\|^b\le Cq^{a+b}\) for every \(q>N\).
Thus it covers every such rational exponent without floating-point operations.

[The target file](Dec29RootBarrierTarget.lean) proves two directions for
all signed integers, including cubes and zero. Existence of a centered row
at exponent \(3/2\) is equivalent to passing the mod-nine test, by the
[quadratic lift](Dec29RootBarrierUpper.lean). Existence at any fixed
exponent as above is equivalent to an integer solution. Consequently
the original conjecture is equivalent to the universal improvement from
\(3/2\) to that exponent. The center and the row may both change.
Constructing this improvement remains open. The
[almost-everywhere exponent](Dec29SevenLower.md) concerns a particular
distribution of local points. This lower bound uses no distributional
assumption on the exceptional local points.

## A price for a short vector

Fix a modulus \(q\) and an integer vector \(v\) with
\(v\equiv cJ(T(q))\pmod q\) for some integer \(c\).
Expanding the cubic at \(T(q)\) gives
\[
             q^2\mid 3v\cdot (T(qr)-T(q))
\]
for every positive integer \(r\). Hence the two dot products coincide if
\(18\|v\|\max(\|T(q)\|,\|T(qr)\|)<q^2\).

Suppose \(z=v\cdot(DT(q)-A)\ne0\) and \(|z|<2^j\).
If the preceding strict bound held throughout \(1\le r\le1+3Ej\),
the integers \(1+Ei\) for \(2j\le i\le 3j\) would all divide \(z\), by
compatibility and the center congruences. Their least common multiple is
at least \(2^j\), by the [progression lemma](Dec29SevenProgression.lean).
So the [multiple lemma](Dec29SevenMultiple.lean) gives
\[
      q^2\le 18\|v\|\,\|T(qr)\|\qquad
      \text{for some }1\le r\le 1+3Ej.                     \tag{1}
\]

## A prime dividing the denominator

Suppose \(p\mid D\) and \(p\nmid A_0\), after rotating the coordinates.
We can replace \(E\) by \(Ep\). Write
\[
          C_0=F(A)(F(A)-A_1^3)(F(A)-A_2^3)\ne0 .
\]
Indeed vanishing would make \(n\) an integer cube, since every rational
cube root of an integer is integral. Let \(B\) be a large power of \(p\).
Choose positive integers \(H\le K\) and \(L\) with
\[
 B=HKL,\qquad |C_0|(HK)^2<B,\qquad (2E+1)K |C_0| L<B.      \tag{2}
\]
We will produce \(q=gB\) and \(v\) as in (1), with nonzero \(z\)
and \(S\|v\|\ll B\), in one of the following ranges.
\[
   (g,S)=(1+EB,1),\qquad (g,S)=(1,K),\qquad
   K\le g\le(2E+1)K,\quad S=H.                             \tag{3}
\]
Constants can depend on \(A,D,E\).

Take \(X=T((1+EB)B)\) and \(W=A-DX\). If \(W\cdot J(A)\ne0\), choose
the first range and \(v=BJ(A)\). This is a multiple of the gradient
vector modulo \(1+EB\) and zero modulo \(B\). The two moduli are coprime.

Otherwise \(W\cdot J(A)=0\). By the
[elimination identity](Dec29BlockEliminate.lean), for any integer \(u\),
\[
         B\mid u A_0^2 W\cdot J(X)\quad\Longrightarrow\quad B\mid u C_0 .
                                                               \tag{4}
\]
Here \(F(X)\equiv n\bmod B\), and \(A_0,W_0\) are units modulo \(B\).
The identity before cancellation gives \(B\mid u A_0^2 C_0 W_0^5\).

## Two coordinates and a scalar

Define \(R_i=A_0^2X_i^2-X_0^2A_i^2\), so \(R_0=0\).
Place the first \((HK)^2+1\) multiples of \((R_1,R_2)\) modulo \(B\)
in the \((HK)^2\) boxes of side \(L\). Subtract two points of the
same box to get
\[
 0<|t|\le(HK)^2,\qquad (m,l)\equiv t(R_1,R_2)\pmod B,\qquad
 |m|,|l|\le L .
\]
Both residues cannot vanish, by taking the dot product with \(W\)
and using (4) and (2). Moreover for every \(1\le G\le (2E+1)K\)
we have \(B\nmid Gt A_0^2 W\cdot J(X)\). Otherwise (4) gives
\(B\mid Gt C_0\), forcing \(B\mid G C_0 m,G C_0 l\), impossible by (2).
This is the [nonvanishing step](Dec29RootBarrierSlope.lean).

Put \(Z=tX_0^2\). Choose a reduced fraction \(u/d\) with \(1\le d\le K\)
and \(|dEZ-uB|\le B/K\) by [Dirichlet approximation](Dec29RootBarrierDirichlet.lean).

* If \(d\le H\), take \(g=1,\ S=K,\ G=Ed,\ k=dEZ-uB\).
* If \(d>H\), choose \(K\le r\le 2K\) with
  \(ru\equiv-\lfloor dZ/B\rfloor\bmod d\). Take
  \(g=G=1+Er,\ S=H\). There is \(k\equiv GZ\bmod B\) with
  \(dk=(dZ\bmod B)+r(dEZ-uB)\), whence \(H|k|\le3B\).

In either case [the vector](Dec29RootBarrierOutput.lean)
\[
                      v=kJ(A)+G(0,m,l)
\]
satisfies \(S\|v\|\ll B\), since \(SG\ll HK\).
It reduces to \(kJ(A)\) modulo \(g\) and \(GtA_0^2J(X)\) modulo \(B\).
By compatibility, the center congruences and the Chinese remainder
theorem it is a multiple of \(J(T(gB))\) modulo \(gB\).
The dot product \(z\) is nonzero even modulo \(B\) by the nonvanishing step.
This finishes [all three cases](Dec29RootBarrierThree.lean).

## Optimizing the two sizes

If \(\|T(gB)\|\le(gB)^2\) then \(|z|\ll B^5\). Choose \(j=O(\log B)\)
large enough for (1). If this norm already exceeds \((gB)^2\), take
\(r=1\) directly, since \(S\le B\). Thus [in all cases](Dec29RootBarrierGain.lean)
\[
             (gB)gS\ll\|T(gBr)\|,\qquad 1\le r\ll\log B .
\]
Set \(x=p^t\) with \(t\) growing and let \(M>|C_0|\) be a fixed power of
\(p\). Take \(H=x^h,\ K=x^k,\ L=MHK,\ B=Mx^{2(h+k)}\).
The inequalities (2) hold for large \(t\). Choose \(0<h\le k\) with
\[
      2(h+k)a<kb,\qquad (2(h+k)+k)a<(h+k)b.
\]
Indeed \(k/(h+k)\) must exceed \(2\eta\) and
\((2+k/(h+k))\eta<1\), feasible for \(2\eta(1+\eta)<1\).
[The integral choice](Dec29RootBarrierPowers.lean) works also at \(a=0\).
In the three ranges (3) these inequalities and \(2a<b\) yield
\[
                      x(gB)^a\le M^a(gS)^b .
\]
Combining with the assumed upper bound on \(\|T(gBr)\|\) gives
\(x\ll r^{a+b}\ll (1+t)^{a+b}\), a contradiction for large \(t\).
[Bad.obstruction](Dec29RootBarrierMain.lean) produces a violating
modulus beyond every cutoff and for every proposed constant.

Thus every prime of \(D\) divides all coordinates of \(A\).
[Cancel it](Dec29RootBarrierCommon.lean) and retain the congruences on
the progression of step \(Ep\), whose moduli are coprime to \(p\).
Induction on \(|D|\) proves integrality. The constant row at an integer
solution gives the reverse direction in the existence criterion.
