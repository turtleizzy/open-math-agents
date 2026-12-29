# Two lines on the matrix orbit and two cubic root tests

Use \(M\) from [GCMatrix](Dec26GCMatrix.md). Fix two independent rational triples \(v,w\) of cube sum \(n\), a noncube. Put \(V=M(v), W=M(w), C=VW-WV\), and define
\[
\begin{split}
 P&=\operatorname{tr}(V^2 W)-3n,\qquad Q=\operatorname{tr}(V W^2)-3n,\\
 B&=9n+P+Q,\qquad A=54n^2+9n(P+Q)+PQ,\\
 T&=-\operatorname{tr}(V^2 W^2),\qquad L=\det C.
\end{split}
\]
Write \(D\) for the ordinary discriminant of
\[
 F(s,t)=\det(sV+tW)=n(s+t)^3+st(Ps+Qt).
\]
We assume \(D\ne0\). The following identities hold, with \(T>0\).
\[
             D=A^2-4nB^3=L^2-4T^3.                                      \tag{1}
\]
In fact for \((u,v_1,w_1)=v\times w\), writing \(S=u+v_1+w_1\) and
\(H=u^2+v_1^2+w_1^2+uv_1+v_1 w_1+w_1u\), one has
\[
 T=3H,\qquad L=-9(SH-uv_1w_1),\qquad
 D=-27\left((u^3+v_1^3+w_1^3)^2-4(u^3v_1^3+v_1^3w_1^3+w_1^3u^3)\right).
\]
These follow by expansion or the [discriminant in the normal vector](radial_plane_composition.md). The characteristic polynomial of \(C\) is \(X^3-3TX-L\).

**Theorem.** There exists a rational matrix \(U\) for which every point on both affine lines \(U V\) and \(U W\) has characteristic polynomial \(X^3-n\) if and only if at least one of these two cubics has a rational root.
\[
            Z^3-3 n B T Z - n (A L\pm D)/2.                              \tag{2}
\]
The intermediate \(U\) must be distinct from both endpoints. Each line is given by conjugation by a family of transvections. There are at most six possible \(U\), all recoverable by rational linear algebra from the roots. The test also covers \(P=0,\ Q=0\) individually, \(P=Q\), and \(B=0\).

The single-step obstruction of [Saturation](Dec26RSSaturation.md) thus changes at two steps. The new condition simultaneously involves the elliptic curves at **levels one and \(n\)** of the same radial plane. In particular, on planes through any of \((1,-1,-1),(-1,1,-1),(-1,-1,1)\), the test reduces to a rational root of
\[
                   Z^3-3nBZ-nA.                                         \tag{3}
\]
No integrality of the intermediate \(U\) is asserted. A necessary test for that stronger problem is given below. The result does not produce an integral endpoint in general.

## The two classes

The points
\[
    \mathcal P_1=(T,L/2),\qquad \mathcal P_n=(nB,nA/2)
\]
lie on \(J_1,J_n\), respectively, for \(J_m:Y^2=X^3+m^2 D/4\). To interpret the second point, take the radial Hessian map \(\phi\) for \(F\), with the completed-square convention of [RadialPlaneComposition](radial_plane_composition.md). The map from \(J_n\) to its target
\[
     (X,Y)\longmapsto\left(\frac{X^3+n^2D}{9X^2},
                       \frac{Y(X^3-2n^2 D)}{27 X^3}\right)
\]
sends \(\mathcal P_n\) to \(\phi(v)-\phi(w)\). Indeed the target has constant term \(-n^2 D/108\). For the subtraction, put \(b=n+P/3,\ c=n+Q/3,\ \sigma=n^2-bc\). The two points to subtract are
\[
 \left(b^2-nc,-n^3+2nbc-b^3+\sigma n/2\right),
 \qquad \left(c^2-nb,c(c^2-nb)+\sigma n/2\right).
\]
The formula follows from the slope law for unequal abscissas and extends by the elliptic addition law on the nonsingular family. Alternatively if \(B=0\) the two points agree, and for equal abscissas and \(B\ne0\) one has \(P=Q\) and uses doubling. This interpretation is not needed in the proof.

Put \(\Delta^2=D\) in the quadratic algebra \(K=\mathbb Q[\Delta]\), allowing \(\mathbb Q\times\mathbb Q\) for square \(D\). For \(B\ne0\) the test (2) says precisely that the classes of
\[
                  (L+\Delta)/2,\qquad n(A+\Delta)/2
\]
modulo \(K^{\times3}\) agree up to inversion. Indeed each has norm a cube. For \(z\) of norm \(c_0^3\ne0\), the condition \(z\in K^{\times3}\) is equivalent to a rational root of \(Z^3-3c_0 Z-\operatorname{Tr}z\). In one direction use the trace of a cube root. In the other direction, if \(z\) is rational it equals \((z/c_0)^3\). Otherwise, for such a root \(h\), write
\[
       q=(z+c_0 h)/(h^2-c_0).
\]
Here \((z-\bar z)^2=(h^2-c_0)^2(h^2-4c_0)\), so the denominator is nonzero. Then \(\operatorname{Tr}q=h,\ Nq=c_0,\ q^3=z\). Apply this criterion to the products, using conjugation as inversion modulo cubes.

For any of the three specified planes the characteristic polynomial of \(C\) has a rational root. For instance \(u=v_1+w_1\) gives \(3u\), and the expressions are symmetric. Thus \((L+\Delta)/2\) is a cube, and (2) reduces to (3) for \(B\ne0\). When \(B=0\), take \(\Delta=A\) in one component. Both \((L\pm A)/2\) are then rational cubes, so (2) is equivalent to \(nA\) being a cube, again (3).

## Normalization of the two lines

If \(U=V\) or \(U=W\), then \(P=Q=0\) and \(D=0\). For a nonzero direction \(J\) of a constant-characteristic line through \(U\) one has
\[
          J^3=0,\quad
          \operatorname{tr}(UJ)=\operatorname{tr}(U^2J)=
                    \operatorname{tr}(UJ^2)=0.                          \tag{4}
\]
This follows by expanding the trace of the square and cube, and conversely suffices. Rank one is impossible. If \(J=e f^{\mathsf t}\) has rank one, (4) and nilpotence make \(f\) annihilate \(e,Ue,U^2 e\), a basis since the characteristic polynomial is irreducible.

Take \(J=V-U\) in Jordan form with ones immediately above the diagonal. From (4) one gets \(U_{31}=0,\ U_{21}=-U_{32}=d\ne0,\ U_{11}=U_{33}\). Indeed \(d=0\) would give a triangular \(U\), and the last equality follows from \(\operatorname{tr}(U^2J)=0\). Conjugating by \(I+hJ\) makes both outside diagonal entries zero. Then \(U_{12}=U_{23}\) by the square trace, and conjugating by \(I+h'J^2\) makes them both zero. The determinant gives
\[
          U=\begin{pmatrix}0&0&-n/d^2\\d&0&0\\0&-d&0\end{pmatrix},
          \qquad [U,J^2]=dJ.                                            \tag{5}
\]
Thus \(U+tJ=(I-tJ^2/d)U(I+tJ^2/d)\) by (4) or direct multiplication. The same reasoning applies to \(W-U\). It follows that for some nonzero \(e=(a,b,c)^{\mathsf t}\), writing \(N=e(e\times Ue)^{\mathsf t}\), we have
\[
                 W=U+m[U,N],\qquad m\ne0.
\]
Indeed \((W-U)^2\) has rank one and its row annihilates its column and the image of that column under \(U\). Conversely the formula always gives a constant-characteristic line since \(N^2=NUN=0\).

Now \(\operatorname{tr}(VW)=0\) yields
\[
          \operatorname{tr}(J[U,N])=-3b(abd^3-c^2 n)/d=0.
\]
The two mixed traces are
\[
 \operatorname{tr}(U[U,N]J)=-3a(abd^3-c^2 n),\qquad
 \operatorname{tr}(UJ[U,N])=3b(a^2d^3+bc n).
\]
They are interchanged by transposing the three matrices. If \(b\ne0\) and the second trace is nonzero, transposition followed by a fresh normalization (5) therefore gives \(b'=0\). If \(b\ne0,\ abd^3=c^2 n\) and the second trace also vanishes, then \(c=0,\ a=0\) or \(c^3 n=-b^3 d^3\). The latter is impossible. In the former case normalize \(b=1\) by rescaling \(m\). Transposition and then reversing the three basis vectors gives \(d'=-d,\ e'=(0,0,1)^{\mathsf t},\ m'=-m d^3/n\), by direct multiplication. Thus in all cases we may use \(b=0\), after possibly transposing.

For \(b=0\), we have \(c\ne0\) since \(c=0\) would give \(W-U\) proportional to \(J\), and normalize \(c=1\). Set
\[
        k=3amn,\qquad r=3mn/d^2,\qquad
        P-k=mn/d,\qquad Q-k=m^2 n(n^2-a^3d^6)/d^5 .                     \tag{6}
\]
The last two identities follow by expanding the determinant of \(sV+tW\), with \(k=\operatorname{tr}(U(W-U)J)\).

## The cubic calculation

Write
\[
    J_0=9nB,\qquad I=27nA,\qquad X=k+9n,\qquad
    G(X)=X^3-3J_0 X+I.
\]
Thus \(G(k+9n)=k^3+27n(k-P)(k-Q)\). Directly from (5)–(6) we have
\[
\begin{split}
             G(X)&=n^2 r^3,\\
        (3nr)^2 T&=J_0 X^2-I X+J_0^2,\\
        (3nr)^3 L&=-I X^3+6J_0^2 X^2-3J_0 I X+I^2-2J_0^3.               \tag{7}
\end{split}
\]
For a way to check the last two identities, substitute \(m=d(P-k)/n,\ a=k/(3d(P-k)),\ d=3(P-k)/r\) in the traces and determinant. Clear powers of \(r\) and reduce by \(n^2r^3=k^3+27n(k-P)(k-Q)\). Transposing \(V,W\) negates \(L\) while preserving the other invariants.

Here and below we use \(Z\) for the root variable in (2). Take first \(B\ne0\). For \(a_\pm=(I\pm27n\Delta)/2\), one has \(a_+a_-=J_0^3\). The last two formulas of (7), together with the first, give
\[
        (L+\Delta)/2 = -a_-\left(\frac{X-a_+/J_0}{3nr}\right)^3.         \tag{8}
\]
This follows by expanding the cube and using \(a_++a_-=I\). Hence the plus test in (2) holds, with rational root
\[
                           h=(3A-2 B X)/r.                              \tag{9}
\]
Negating \(L\) corresponds to the minus test with root \(-h\).

Conversely suppose the plus test holds. Since \(n\) is a noncube, \(L+A\ne0\), for otherwise \(T^3=nB^3\). Thus the product \(z=n(A+\Delta)(L+\Delta)/4\) is nonrational. Recover \(q^3=z\) of trace the given root \(h\) as in the two-class argument. Write \(-3q/J_0=b_0-(a_+/J_0)c_0\) with rational \(b_0,c_0\), unique since \(D\ne0\). By expansion as in (8),
\[
          27n(b_0^3-3J_0 b_0 c_0^2 + I c_0^3)=1.
\]
Thus \(c_0\ne0\), since otherwise \(n\) would be a cube. With \(X=b_0/c_0,\ r=1/(3n c_0)\), we obtain (7). Indeed (8) gives the last equation and the first, then its norm gives the middle equation by injectivity of cubing over the rationals. In particular
\[
                 r=\frac{6(h^2-nBT)}{n(L+A)}                            \tag{10}
\]
by taking the coefficient of \(\Delta\).

For \(B=0\), \(D=A^2\ne0\) and (7) instead yields
\[
        (L+A)/2=I^2/(3nr)^3,\qquad h=3A/r,\qquad h^3=nA(L+A)/2 .
\]
Conversely use \(r=3A/h,\ X=-nr^2 T/(3 A)\). The equations (7) follow from \(L^2-A^2=4 T^3\). Formula (10) still holds.

In all cases put \(k=X-9n\). Then \(P-k\ne0\), since \(k=P\) would imply \(k^3=n^2 r^3\), impossible. Thus
\[
       d=3(P-k)/r,\qquad m=d(P-k)/n,\qquad a=k/(3d(P-k))
\]
give a rational model (5)–(6), with the formula for \(Q\) guaranteed by the first equation of (7). The minus test uses this construction for transposed data.

## Why this recovers the given pair

The model gives the same \(n,P,Q,T,L\). These determine the pair up to simultaneous rational conjugation when \(T\ne0\). To see this, diagonalize \(V\) over a splitting field, ordering its eigenvalues \(\lambda_i\) the same way in the given pair and the model. The diagonal of \(W\) equals \(c(\lambda_i)\) for a scalar \(c\), by the traces of \(W,VW\); \(3nc=3n+P\). The diagonal of \(W^2\) is determined by the three traces with \(I,V,V^2\), by Vandermonde inversion. Hence all pairwise products \(W_{ij}W_{ji}\) are known. They are nonzero. Otherwise, transitivity on unordered pairs of roots by irreducibility would make all three zero, giving \(T=-c^2\operatorname{tr}(V^4)=0\). The two oriented products of three off-diagonal entries have known sum from \(\det W\) and known difference from \(L\), since the commutator entries are \((\lambda_i-\lambda_j)W_{ij}\). The arrays are therefore conjugate by an invertible diagonal matrix. Indeed one may match the two entries in the first row, the two in the first column then match by the pairwise products, and the oriented products fix the two remaining entries. The simultaneous centralizer consists of scalars. The equations intertwining the two pairs are rational linear equations with a one-dimensional solution space over the splitting field. Hence they already give an invertible rational conjugator and the recovered \(U\) is unique for each branch and root.

## A necessary test for an integral intermediate matrix

Use exact positive denominators \(d_v,d_w\) and \(f=d_v d_w\). Then
\[
 T_0=f^2T,\quad B_0=f^2 B,\quad A_0=f^3A,\quad L_0=f^3L,\quad D_0=f^6 D
\]
are integers. For \(P,Q\) one clears by \(d_v^2d_w,d_vd_w^2\), respectively. Since \(D_0\equiv L_0^2\equiv A_0^2\bmod 4\), a rational root \(h\) of (2) has \(h_0=f^2 h\in\mathbb Z\) by the monic equation. Use the plus branch or replace \(L_0,h_0\) by \(-L_0,-h_0\) in the minus branch.

If \(U\) is integral, then \(k_0=fk\) is integral since \(k\) is the mixed trace above, also after transposition. Hence by (7),
\[
 n^2(fr)^3=k_0^3+27n\big(d_v^2 d_w P-d_v k_0\big)
                            \big(d_v d_w^2 Q-d_w k_0\big).
\]
In particular \(nfr\) is integral, and \(fr\) is integral when \(n\) is squarefree. Thus
\[
                  L_0+A_0\ \mid\ 6(h_0^2-n B_0 T_0).
\]
For squarefree \(n\) one may include the factor \(n\) on the left. These are necessary conditions, and the construction above allows checking integrality of the candidate matrices directly.
