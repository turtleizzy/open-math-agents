# How the norm fixes the allowed residues

Work over a commutative ring \(R\), with the basis \(1,\theta,\theta^2\) and \(\theta^3=n\) as in the [norm equations](Dec26Grid.md). Write
\[
 B=r+s\theta+t\theta^2,\qquad
 B^\#=U+V\theta+W\theta^2,\qquad C=N B,
\]
so \(U=r^2-nst,\ V=nt^2-rs,\ W=s^2-rt\). To solve the first two coefficient equations it is useful to know exactly when \(B\) divides \(d\theta-z\). The criterion applies in particular to a product of conjugate factors.

**Given a factorization** \(AB=d\theta-z\), put \(E_{d,z}(B)=d^2r+dzs+z^2t\). Then
\[
 E_{d,z}(B)=C(A^\#)_2,\qquad
 E_{d,z}(A^\#)\,W\equiv d^4\bmod C.
\]
Both follow by taking coefficients after multiplication by adjugates. If \(d,z\) are coprime in the Bézout sense, then \(d\) is coprime to \(C\) since \(C\mid nd^3-z^3\), and consequently \(W\) is coprime to \(C\). Exchanging the factors also proves
\[
       (m\mid E_{d,z}(B)\ \text{and}\ m\mid nd^3-z^3)
               \quad\Longleftrightarrow\quad m\mid C .
\]
Indeed the two quantities on the left are respectively \(C(A^\#)_2\) and \(C N A\). [Lean proof with the explicit Bézout relation](Dec26AdjFactor.lean)

**Conversely**, suppose \(R\) is a domain and \(C\ne0\). For coprime \(d,z\), the complete criterion is
\[
  B\mid d\theta-z\quad\Longleftrightarrow\quad
        (W,C)=1\quad\text{and}\quad C\mid dV-zW .
\]
The last condition tests only one coefficient of \((d\theta-z)B^\#\). Multiplying the others by \(W\) shows that the same divisibility holds for all three, since \(UW-V^2=-tC\) and \(nW^2-UV=sC\). Divide them by \(C\) and multiply back by \(B\).

Thus there exists a \(z_0\) with \(B\mid\theta-z_0\) exactly when \(W,C\) are coprime. Given any such \(z_0\), the criterion for **all** \(d,z\) becomes
\[
                B\mid d\theta-z\quad\Longleftrightarrow\quad C\mid dz_0-z .
\]
[Lean proof](Dec26AdjCyclic.lean). The remaining norm equation for three cubes is an additional constraint on these factors.
