# Approximating a prescribed ramified witness at every power of three

Fix arbitrary integers \(u,d_0\) prime to three. Write \(d=3d_0\) and \(D=d(u^2-3du+9d^2)\). Given any prescribed \(W_0\in3\mathbf Z\) and \(k\ge1\), there are infinitely many integers \(W\equiv W_0\pmod{3^k}\) with \(W^3+D\) a sum of three integral cubes. The primitive pair \((u+3d,6d-u)\) is identical at every stage of the construction. The remaining old numerator is \(3W\). This proves arbitrary 3-adic precision for the prescribed input. It leaves exact equality with \(W_0\) open.

## A polynomial family through the given denominator-three pair

Let \(e=3d\), \(a=2u-3d\), \(v=a/3\), and \(J=e^2+6v^2=j/3\), where \(j=243d_0^2+2a^2\). Thus \(3\nmid aj\) and \(j\equiv-1\pmod3\). For a rational variable \(L\) put

\[
 M=1+e^2L^6/J,\qquad T=(J-e^2M^5)/(6v),\qquad R=(MT-v)/L.
\]

The last expression is polynomial, since \(M(0)T(0)=v\). The four signed coordinates are

\[
 (eM^2+T)/2,\quad(eM^2-T)/2,\quad(-eL^2+R)/2,\quad(-eL^2-R)/2.
\]

They have fixed cube sum \(D\). In fact four times the sum equals \(e^3(M^6-L^6)+3e((MT)^2-(LR)^2)\). Inserting \(LR=MT-v\), \(6vT=J-e^2M^5\) and \(JM=J+e^2 L^6\) reduces this to \(e^3+3ev^2=4D\). At \(L=0\) the first two coordinates are precisely \((u+3d)/3,(6d-u)/3\), and both remaining coordinates vanish.

Take \(t=1+3b\) with \(b\in\mathbf Z\), and set

\[
 \ell=2aj t,\quad L=\ell/3,\quad G=64a^6d_0^2j^5,\quad m=3M=3+G t^6.
\]

Write \(B(m)=m^4+3m^3+9m^2+27m+81\). Then

\[
 3T=a-32a^5d_0^4j^5t^6 B(m),\qquad
 3R=16a^4d_0^2j^4t^5[2a^2-d_0^2m B(m)].
\]

Both right sides are integers. One has \(m\equiv-1\pmod3\), \(2a(3T)=j-d_0^2m^5\), and \(\ell(3R)=m(3T)-3a\); consequently \(T,R\) are integers. Further \(m\) is odd, \(T\equiv a\equiv d_0\pmod2\), and \(R,\ell\) are even. Thus the four coordinates

\[
 (d_0m^2\pm T)/2,\qquad (-d_0\ell^2\pm R)/2
\]

are integers. They have exactly one multiple of three, since \(D\equiv3d_0\pmod9\). The pair on the right has sum \(-d_0\ell^2\equiv-d_0\pmod3\), so both of its entries have residue \(d_0\) modulo three. Choose \(\sigma\in\{1,-1\}\) so that

\[
  W(b)=-\frac{d_0m^2+\sigma T}{2}
\]

is a multiple of three at \(b=0\). The same sign works at all \(b\).

## Lifting the prescribed coordinate

Set \(m_0=3+G\) and \(E(b)=((1+3b)^6-1)/9=2b+15b^2+60b^3+135b^4+162b^5+81b^6\). Then \(m=m_0+9GE(b)\). Define

\[
 C(m)=16\sigma a^5d_0^4j^5(m^4+m^3m_0+m^2m_0^2+mm_0^3+m_0^4)-96a^6d_0^3j^5(m+m_0).
\]

The difference-of-powers identity gives \(W(b)-W(0)=3E(b)C(m)\). The integer \(C(m_0)\) is a unit at three, since \(m_0,j,a,d_0\) are units and the first term includes \(5m_0^4\). In the ring \(\mathbf F_3[b]\) one has \(m=m_0\), so the integer polynomial \(F(b)=E(b)C(m)\) reduces coefficientwise to \(\lambda b\) for \(\lambda=2C(m_0)\not\equiv0\pmod3\). Therefore \(F\) is bijective modulo every power of three. Explicitly \(F(b)=\lambda b+3P(b)\) with \(P\in\mathbf Z[b]\). For a desired integer \(y\), replace \(b\) by \(b+\lambda(y-F(b))\); divisibility of \(P(b+h)-P(b)\) by \(h\) and \(\lambda^2\equiv1\pmod3\) shows that this update gains at least one correct ternary digit. Set \(y=(W_0-W(0))/3\). The resulting \(b\)-class gives the required congruence. Varying \(b\) within that class gives unbounded \(|W|\), because \(W(b)\) has degree 30.

The same calculation describes the local image exactly. On \(1+3\mathbf Z_3\), the sixth power ranges over \(1+9\mathbf Z_3\). Thus \(m\) covers the full class \(m_0+9\mathbf Z_3\), and \(W\) covers \(3\mathbf Z_3\). At a fixed *integer* \(W_0\), the particular family can be tested without a height cutoff: solve the rational quintic \(d_0^2m^5-6\sigma a d_0m^2-12\sigma aW_0-j=0\), then check whether \((m-3)/G\) is the sixth power of an integer congruent to 1 modulo 3. This exact test concerns membership in this one family.

## Exact membership for arbitrary rational parameters

The curve also admits an exhaustive test outside the displayed integral parameter progression. With \(m=3M\) and \(\ell=3L\) rational, one has \(d_0^2\ell^6=j(m-3)\). If all four coordinates are integral, their pair sums \(d_0m^2,-d_0\ell^2\) are integral at three. Hence \(m,\ell\) are integral there. If \(3\mid \ell\) locally, then \(3\mid m\), contradicting the integrality of \(T=(j-d_0^2m^5)/(6a)\). Thus \(\ell\) is a unit and the right pair again has sum \(-d_0\pmod3\). The fourth coordinate divisible by three must belong to the left pair.

For each sign, factor the displayed quintic over the rationals, retaining the rational roots. Each root determines \(\ell^6=j(m-3)/d_0^2\). Test whether the numerator and denominator in lowest terms are nonnegative sixth powers, and check integrality of the four reconstructed coordinates. Changing the sign of \(\ell\) merely interchanges the two right coordinates. This finite procedure finds every integer triple on the chart for a given input \(W_0\). It also works as a constructive certificate on targets it finds. The script implements `lift U D0 W K`, `exact U D0 W`, and `audit`. [Executable verifier](ramified_vertical_lift.py)

The theorem `prescribed_unbounded` supplies the congruence \(3^k\mid W_0-W\), both integer triples, the exact first two old numerators, and \(|W|>B\) for any requested bound. Its Lean kernel audit has axiom list `[propext, Classical.choice, Quot.sound]`. The factorization-based exact search is independently checked by rational arithmetic in the script. [Lean theorem](RamifiedVerticalLift.lean)
