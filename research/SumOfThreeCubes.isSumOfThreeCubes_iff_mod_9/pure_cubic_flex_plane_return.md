# Plane traces from the pure cubic tangent

Take \(n=3k,\ 3\nmid k\), \(\theta^3=2\), and a cubic point \(P=(a+b,a-b,-\theta a)\) with \(2ab^2=k\), integral above three. On **every rational plane** containing the conjugates, an ordinary rational group trace cannot give a rational point integral at three. This includes the trace on a plane with no rational flex, even if an arbitrary rational origin \(R\) is supplied: for the orbit divisor \(D\) of degree three, the point representing \(D-2R\) is not integral at three. If the plane has no rational integral point locally at three this is automatic. The proof below also shows that every remaining plane is smooth.

## The symmetric plane

A rational plane through the flex \((1:-1:0:0)\) and \(P\) exists precisely when \(b^2=A+B\theta\) for rational \(A,B\). Indeed its equation is a rational linear relation among \(1,a,\theta a\); dividing by \(a\) gives the criterion, since \(a\ne0\) and \(1,\theta\) are independent. Its unique symmetric equation is
\[
 A(x+y)-2Bz=k .
\]
At three \(a,b\) are units since \(a=(x+y)/2,\ b=(x-y)/2,\ 2ab^2=k\). The local integral basis \(1,\theta,\theta^2\) follows from the Eisenstein uniformizer \(\pi=1+\theta\), giving \(A,B\in\mathbf Z_3\) and \(A-B\equiv b^2\equiv1\bmod\pi\). All coordinates of a rational integral hard mark reduce to \(\epsilon=k\bmod3\). The left side then reduces to \(-\epsilon\), a contradiction. This excludes the entire plane and all its rational group combinations. The earlier [symmetric-trace calculation](field_flex_trace.md) applied to arbitrary rational rescalings of the sources and excluded the hard levels for the particular trace section.

## Any plane and any rational origin

Work in \(M=\mathbf Q_3(\theta,\zeta_3)\) with \(v_3(3)=1\), so \(v_3(\pi)=1/3\). Swap \(x,y\) if necessary. Then \(P\) reduces to \((0,\epsilon,-\epsilon)\) and \(b\equiv\epsilon\bmod\pi\): in residue, \(a=k/(2b^2)=-\epsilon\), and changing the sign of \(b\) swaps \(x,y\). In the full algebra \(\mathcal O_{\mathbf Q_3(\theta)}/3=\mathbf F_3[\pi]/(\pi^3)\), one has \(b^3=\epsilon\), hence \(a=-b\); thus \(P=(0,b,-b+\pi b)\) in this algebra.

Suppose \(Hx+Jy+Lz=W\) is the given rational plane with integral 3-adic coefficients, primitive including \(W\), and assume there is a rational integral mark on it. Comparing that mark and \(P\) modulo \(\pi\) gives \(H=L\bmod3\). If also \(J=L\bmod3\), the rational mark gives \(W=0\bmod3\), and the full plane equation at \(P\) then gives \(L\pi b=0\bmod3\). Since \(b\) is a unit, this would force \(L=0\bmod3\), contradicting primitivity. Hence \(J-L\) and \(W\) are units at three. Normalize \(W=1\), and set
\[
 A=(H+L)/2-J,\qquad j=J,\qquad m=(H-L)/2 .
\]
Then \(A\equiv-\epsilon\bmod3\) and \(m\in3\mathbf Z_3\).

For \(s=x+z\) put \(U=(x+y+z)/s,\ V=(x-z)/s\). One has \(1/s=A+jU+mV\). On the chart \(U=\pi X\) the plane cubic has equation
\[
 V^2=4k(A+j\pi X+mV)^3+1-4\pi X+4\pi^2X^2-4(\pi^3/3)X^3.
\]
Its projective coordinates are \([X:V:Z]=[(x+y+z)/\pi:x-z:x+z]\). They give a projective linear change on the plane in characteristic zero. The special cubic is \(V^2Z=-4X^3\), with unique cusp \([0:0:1]\). It is geometrically irreducible. The generic equation is smooth: for its homogeneous left side minus right side \(G\),
\[
 G_X=\pi[-12kj(AZ+j\pi X+mV)^2+4Z^2-8\pi XZ+4\pi^2X^2] .
\]
Any singular point would specialize to the cusp, since the other residue points are smooth. But at the cusp set \(Z=1\); the bracket is a unit.

Every conjugate of \(P\) has \(s,V\) units and \(v_3(U)=1/3\) because the numerator of \(U\) is \((2-\theta')a'\) for the relevant conjugates. It therefore specializes to a smooth point on this model. Conversely, for a *rational* point on the generic plane cubic, cusp reduction is equivalent to \(U,V\in3\mathbf Z_3\). In one direction this follows because \(v_3(U)>1/3\) and \(v_3(V)>0\) in the chart \(Z=1\). In the other direction reduction is immediate. When \(U,V\in3\mathbf Z_3\), the quantity \(1/s=A+jU+mV\) is a unit and
\[
 y=(U-1)s,\quad x=(1+V)s/2,\quad z=(1-V)s/2
\]
are integral. Every rational integral hard mark has three equal unit residues, so it gives \(U,V\in3\mathbf Z_3\). This proves the equivalence.

A chord or tangent with two smooth-reduction inputs has a smooth-reduction residual: its reduced line intersects the irreducible residue cubic properly, and a cusp would consume at least two of its three intersections in addition to the two already prescribed. For an arbitrary rational point \(R\), its tangent residual \(R'\) also has smooth reduction. Only the cusp case needs checking. There \(Z=1,\ U,V\in3\mathbf Z_3\), so \(v_3(G_X)=1/3\), \(v_3(G_V)\ge1\), and Euler's identity gives \(v_3(G_Z)\ge1\). The tangent specializes to \(X=0\), whose residual after the double cusp is the smooth point \([0:1:0]\).

Let \(H_0\) denote the hyperplane divisor class, so \(R'\sim H_0-2R\). Take the residuals on the chords through two of the conjugates, and through the third conjugate and \(R'\). Both residuals specialize smoothly. Their chord residual has divisor class
\(D+R'-H_0=D-2R\), and specializes smoothly once again. All these operations allow repeated points via tangents. This rational point is exactly the orbit sum for the group law with origin \(R\), since the degree-one representative of \([D-3R]\) is \(D-2R\). Smooth reduction excludes a 3-integral rational result. If a rational nonintegral point is taken as origin, *all* rational points obtained by group combinations of that point and the conjugates specialize smoothly on this plane.

There is always a rational **local** integral mark on a compatible plane: with \(V=0\), divide the right hand side at \(U=3t\) by three. Its constant is integral and its derivative is \(-4\bmod3\), giving a unique \(t\in\mathbf Z_3\). When the plane is symmetric in \(x,z\), this is a 2-torsion point relative to the flex. Global rationality of that particular point would require a rational representation \(2x^3+y^3=3k\) on the same plane.

[PureCubicFlexPlaneReturn.lean](PureCubicFlexPlaneReturn.lean) checks the symmetric-plane contradiction, mixed-plane residue compatibility and chart identities, the uniformizer identity, the general coordinate change, and the tangent derivative factorization. The projective reduction and group-law arguments are written proofs. For chords that move between different planes, see [the global cone calculation](pure_cubic_cone_chords.md).
