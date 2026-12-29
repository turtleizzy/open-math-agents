# Pure cubic coordinates for the determinant pairing

This expands the [integral tensor](Dec29ICNTensor.md) in two number fields.
It gives an integral reciprocal unit action keeping the total sum fixed,
a recurrence for the three coordinates, and a related tensor with an
anisotropic diagonal determinant. No matching theorem at a prescribed
integer level is claimed.

## Multiplication by a cube root of three

Let \(\rho^3=3\), \(\omega^2+\omega+1=0\), \(K=\mathbb Q(\rho)\),
\(E_0=\mathbb Q(\omega)\), \(L=K E_0\), and let \(\sigma\) fix \(\omega\)
and send \(\rho\) to \(\omega\rho\). Let a bar fix \(\rho\) and interchange
\(\omega,\omega^2\). Write \([\rho]\) for extraction of the middle
coefficient in the basis \(1,\rho,\rho^2\) over \(E_0\).

Use
\[
 \alpha(a,b,c)=a-b\rho+c\rho^2,\quad
 \epsilon=\rho^2-2,\qquad \epsilon^{-1}=4+3\rho+2\rho^2.
\]
For \(u=u_0+u_1\rho+u_2\rho^2\) put
\[
 \operatorname{tr}(u)=3u_0,\quad
 N(u)=u_0^3+3u_1^3+9u_2^3-9u_0u_1u_2 .
\]
These are the relative trace and norm from \(L\) to \(E_0\), or from
\(K\) to \(\mathbb Q\) for \(u\in K\). Direct multiplication gives
\(N(\epsilon)=1\) and
\[
 27 f(v)=-\operatorname{tr}(\epsilon\alpha(v)^3)-6N(\alpha(v)),\quad
 f(a,b,c)=a^2b-3b^2c-3ac^2-6abc.                                     \tag{1}
\]
In particular, the matrices
\[
 S=\begin{pmatrix}0&0&3\\-1&0&0\\0&-1&0\end{pmatrix},\qquad
 E=\begin{pmatrix}-2&-3&0\\0&-2&-3\\1&0&-2\end{pmatrix},\qquad
 D=\begin{pmatrix}4&-6&9\\-3&4&-6\\2&-3&4\end{pmatrix}
\]
act on \(\alpha\) by multiplication by \(\rho,\epsilon,\epsilon^{-1}\).
Thus \(S^3=3I,\ f(Sv)=3f(v),\ ED=DE=I\).
The polynomial of \(\epsilon^3\) is \(u^3-3u^2+1947u-1\).
Consequently the sequence \(m_j=f(E^jv)\) has
\[
 m_{j+3}-3m_{j+2}+1947m_{j+1}-m_j=-432N(\alpha(v)).
\]
The recurrence can also be checked directly at \(j=0\), then applied with
\(v\) replaced by \(E^jv\).

## Two legs of the tensor

Let \(h(X)=x+y+z,\ \eta(X)=x+\omega y+\omega^2 z\), and \(R(x,y,z)=(y,z,x)\).
The matrix \(P\) in the tensor pairing obeys
\[
 \begin{split}
 h(P(p)v)&=[\rho]\,(\epsilon\alpha(p)\alpha(v)),\\
 \eta(P(p)v)&=[\rho]\,(\sigma\alpha(p)\,\sigma^2\alpha(v)).
 \end{split}                                                       \tag{2}
\]
For \(p=(a,b,c)\), \(v=(x,y,z)\), the first expression is
\(2ay+3az+2bx+3by+3cx-6cz\), and the second is
\(-\omega^2 ay-\omega bx+3cz\). Both follow by expansion.

Directly \(P(Sp)v=RP(p)Sv\). Thus for
\(H_{p,q}(v)=P(p)v\times P(q)v\), and \(G\) as in the tensor note,
\[
 H_{Sp,Sq}(v)=R H_{p,q}(Sv),\qquad
 G_{Sp,Sq}(v)=3G_{p,q}(Sv)\quad(f(v)\ne0),
\]
the latter by (1) and \(F(H)=-f(v)G\).
The induced transformation on \(p\times q=(x,y,z)\) is
\((z,-3x,-3y)\). Conversely, every nonzero normal \(t=(x,y,z)\)
can be represented by a pair \(u,Su\) up to scaling. Indeed put
\[
 u=(3xy+z^2,-3x^2-yz,-xz+y^2).
\]
One checks
\[
 u\times Su=-N(z-y\rho+x\rho^2)\,t,\qquad
 H_{u,Su}(v)=-N(z-y\rho+x\rho^2)\,H_{p,q}(v)
\]
when \(p\times q=t\). The norm is nonzero for \(t\ne0\), since \(K\)
is a field. In particular \(P(u)^{-1}P(Su)=P(u)^{-1}R P(u) S\)
whenever \(f(u)\ne0\).

## Reciprocal multiplication

For fixed integral \(p,v\) and \(j\ge0\), put
\[
 Y_j=P(E^j p)D^jv.
\]
All these vectors are integral with the same sum \(h(Y_j)=h(P(p)v)\).
They preserve the product \(\alpha(p)\alpha(v)\) and both individual
norms of the inputs. The other coordinate in (2) is
\[
 \eta(Y_j)=[\rho]\,(\kappa^j \sigma\alpha(p)\,\sigma^2\alpha(v)),
 \qquad \kappa=\sigma\epsilon/\sigma^2\epsilon.
\]
The trace of \(\kappa\) is \(-24+27\omega\), and
\(\bar\kappa=\kappa^{-1}\), \(N(\kappa)=1\). Applying the characteristic
polynomial of \(\kappa\) to these coordinates gives the integral recurrence
\[
 Y_{j+3}=(-24I+27R^2)Y_{j+2}+(24I-27R)Y_{j+1}+Y_j.
\]
Here \(\eta(RY)=\omega^2\eta(Y)\), and the right hand side has the
same total as \(Y_j\). This recurrence was also checked directly on the
entries of the integral matrices.

## A cube root up to a root of unity

Define
\[
 d=\omega+\rho-\frac{1+2\omega}{3}\rho^2.
\]
Then
\[
 d\bar d=1,\qquad N(d)=\omega^2,\qquad
 \sigma d=(\sigma^2\epsilon)d,\qquad \kappa=\omega d^3.              \tag{3}
\]
For instance the second and third identities give
\(\omega^2=N(d)=(\sigma^2\epsilon)^2\epsilon d^3\), and
\(N(\epsilon)=1\) gives the last assertion. All four follow by reduction
modulo \(\rho^3=3,\omega^2+\omega+1=0\).

Consider the bilinear map \(B(p,v)\) specified by
\[
 h(B(p,v))=3h(P(p)v),\qquad
 \eta(B(p,v))=[\rho]\,(3d\,\sigma\alpha(p)\,\sigma^2\alpha(v)).
\]
For \(p=(a,b,c)\) it is the product of the following integral matrix with \(v\)
\[
 P_1(p)=\begin{pmatrix}
 2a+3b&3b+3c&6a+3b-9c\\
 -a+3b+6c&3a-6c&3a+3b\\
 -a+3c&3a+6b+3c&-6b-9c
 \end{pmatrix}.
\]
Writing \(P_1(p)v=L_1(v)p\) and
\(P_1(p)^{\mathsf t}X=M_1(X)^{\mathsf t}p\), the other two determinants are
\[
 \det L_1(v)=9(v_1^3-3v_2^3+9v_3^3),\qquad
 \det M_1(X)=-9(2F(X)+3(x^2z+y^2x+z^2y)-6xyz).
\]
Indeed forming the two matrices by coefficient extraction and expanding the
determinants gives these identities. The first cubic has no nontrivial zero
over \(\mathbb Q_3\), as the three finite valuations differ modulo three.
Hence the second has none either. If \(M_1(X)v=0\) with \(v\ne0\),
then \(L_1(v)^{\mathsf t}X=0\), forcing \(X=0\).

## Verification scope

Dec29ICNPure.lean checks the identities with pure cubic coordinate
multiplication, including (1), (2), the paired action on \(h\) and
the covariance of \(P\). Dec29ICNReciprocal.lean checks both integral
recurrences, the covariance of \(H,G\), and the scaled cross product
formulas. Dec29ICNPhase.lean checks (3) after clearing denominators,
both coordinates of \(B\), the contractions and the two determinant
formulas. They use namespace ThreeCubesResearch.ICN.Tensor.Pure.
The number-field and valuation interpretations here are on paper.
