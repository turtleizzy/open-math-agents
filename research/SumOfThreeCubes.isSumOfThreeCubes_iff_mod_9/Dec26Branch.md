# Branch interpolation and a quadratic test

Put \(M=4n\) and \(s=x+y,\ d=x-y\). The relation we want is
\[
   A^2-B^3=-432s^3(s^3-M)r^6,\quad
   A=36s^2 d r^3,\qquad B=-12s z r^2 .
\]
The last condition on \(B\) is automatic, for some integer \(z\), if the first two hold for rational \(A,B,r\), nonzero \(s,r\), integer \(s,n\) and \(d=2x-s\) with \(x\) integral. Indeed the cube of \(-B/(12sr^2)\) is \(n-x^3-(s-x)^3\). The [Lean transfer](Dec26BranchTransfer.lean) uses the [rational denominator lemma](Dec26GUCovariant.lean).

One way to find the inputs would be to interpolate \(A,B\) of degrees at most three and two in a variable \(S\) so the difference of powers vanishes at all four roots of \(S(S^3-M)\). Dividing it out leaves a quadratic. We describe both the construction and a limitation on trying to reduce the degree further.

## An explicit test for integer solutions

Take rational parameters \(b,t,r\) with \(r\ne0\). Put
\[
\begin{aligned}
 A(S)={}&(b+Mt)^3+3(M^2 b t^3-4M^2t+4Mb+b^3t)S\\
 &+3(2M^2t^2-Mb^2t^3+b^3t^2+2b^2)S^2\\
 &+(-2M^2t^3-12Mbt^2+8M+b^3t^3+6b^2t)S^3,\\
 B(S)={}&(b+Mt)^2+2(-Mbt^2+2M+b^2t)S+(-4Mt+b^2t^2+4b)S^2.
\end{aligned}
\]
Modulo \(S^3-M\), these are the cube and square of \(b-Mt+btS+2S^2\).
Write
\[
 Q(S)=\frac{A(S)^2-B(S)^3}{4S(S^3-M)}+108r^6 S^2
     =L+JS+HS^2.
\]
This is a polynomial identity, so the coefficients also work when evaluating at a zero of the displayed denominator. They are given explicitly in [BranchResidual](Dec26BranchResidual.lean). In particular set
\[
 V=Mbt^3-3Mt+b,\qquad W=M^2t^4+4Mbt^3-8Mt+4b .
\]
Then \(L=-3(b+Mt)^3 V\) and
\[
 J^2-4LH=3b(4M^2-b^3)W^3+1296(b+Mt)^3V r^6 .
\]

For \(L\ne0\), take a rational square root \(Y\) of the right side. Seek integers \(s\ne0,x\) with
\[
 (Y-J)s=2L,\qquad A(s)=36s^2(2x-s)r^3 .
\]
The first equation gives \(Q(s)=0\), and conversely such a root gives \(Y=-J-2Hs\). A zero of \(Q\) with the displayed value of \(A\) suffices even when \(L=0\). Lean verifies the identities, this root test, and the implication to the signed three-cubes predicate.

| \(n\) | \(b\) | \(t\) | \(r\) | \(s\) | \((x,y,z)\) |
|---|---|---|---|---|---|
| 3 | \(28/3\) | 1 | \(10/3\) | 8 | \((4,4,-5)\) |
| 19 | 28 | \(1/5\) | \(14/5\) | 3 | \((19,-16,-14)\) |

The input conditions of these two examples are checked in Lean. No necessity or universal existence assertion for this family is made.

## Why making the quotient linear cannot work uniformly

**Theorem on paper.** There are only finitely many classes in \(\mathbb Q^\times/\mathbb Q^{\times3}\) of \(M\) for which some rational polynomials \(A,B\) of degrees at most three and two satisfy
\[
 0\ne A^2-B^3=S(S^3-M)R,\qquad \deg R\le1,\quad B\ne0.
\]
Here the quotient is taken before adding the \(108r^6 S^2\) term of the preceding test.

At zero the constant coefficients satisfy \(A_0^2=B_0^3\), hence are \(a^3,a^2\) for some \(a\), using \(a=A_0/B_0\) if \(B_0\ne0\). Likewise cancellation in degree six gives \(A_3=b^3,B_2=b^2\). This puts the inputs in the form called [Short](Dec26BranchShort.lean).

We may assume \(M\) is a noncube. In the field modulo \(S^3-M\), the element \(D=A/B\) squares to \(B\) and cubes to \(A\). Write \(D=x+yS+zS^2\). Expanding gives
\[
 a^2=x^2+2Myz,\quad b^2=y^2+2xz,\quad
 a^3+M b^3=x^3+M(y^3+6xyz)+M^2z^3.
\]
[Lean extraction by coprimality and remainder](Dec26BranchMod.lean)

If \(z=0\), the signs in \(a=\pm x,\ b=\pm y\) force \(a=x,b=y\), since otherwise \(M\) is a cube or the changed entries vanish. The other coefficients then give \(A=D^3,B=D^2\) as polynomials, excluded. Divide the three coefficients of \(D\), and \(a,b\), by \(z\), so now \(z=1\). Put \(u=a-x,\ v=b-y\). Eliminating \(x,y\) gives
\[
 (4M-uv)(u^3+Mv^3)=4M^3-4M^2uv-6M u^2v^2.
\]
With \(p=uv/M,\ U=u^3/M^2,\ V=v^3/M\), this says
\[
 UV=p^3,\quad(4-p)(U+V)=4-4p-6p^2.
\]
Consequently \(Y=(4-p)(U-V)/2\) gives a rational point on
\[
 \boxed{\quad Y^2=(1-p)(p^4-16p^3-12p^2-4p+4).\quad}
\]
The quintic has discriminant \(-2^8\,3^{17}\). Its smooth projective model has genus two. By [Faltings' theorem, as stated in Stoll's introduction](https://www.mathe2.uni-bayreuth.de/stoll/papers/rank1.pdf#page=1), the set of rational points is finite. We need no integrality of \(p\).

When \(v\ne0\), each point gives the cube class of
\[
                    M=v^3\frac{4-p}{2-2p-3p^2-Y}.
\]
The denominator is nonzero since it equals \((4-p)V\) and \(p=4\) violates the sum equation. If \(v=0\), then \(u^3=M^2\), which makes \(M\) a cube. This proves finiteness. Infinitely many admissible classes are already given by \(n=3\ell\) for primes \(\ell>3\).

[BranchGenus](Dec26BranchGenus.lean) checks the elimination, the fixed curve and recovery of the class. [BranchShort](Dec26BranchShort.lean) proves the finiteness implication for the normalized polynomial test **assuming** finiteness of the rational points on the displayed affine curve. The discriminant calculation, genus and Faltings input are on paper. The result concerns only this interpolation strategy.
