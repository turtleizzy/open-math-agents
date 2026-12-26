# Plane sections from two families of norm identities

Work over the rationals, with \(\theta^3=n\) in the free cubic algebra. The cubic norm \(N\) and the adjugate use the [coefficient formulas](Dec26GridCubic.lean) in the basis \(1,\theta,\theta^2\). Two different attempts to impose the norm condition in the [three-equation system](Dec26Grid.md) by identities lead to additional linear relations.

## A sum of two cubes over the cubic algebra

Choose \(h,k\) with \(h^3\ne k^3\), a nonzero scalar \(s\) and a twist \(q=r+w\theta+t\theta^2\) with \(Nq=s^3(h^3-k^3)\). Set
\[
 F=(ha+b\theta)^3+(ka+c\theta^2)^3,\qquad L=hk a^3-nabc,
\]
and write \(F_i\) for its coefficients. Choose \(a,b,c\) to solve the single cubic \((qF)_2=0\). Put
\[
 X=s(hF_0-3k^2L),\quad Y=s(-kF_0+3h^2L),\quad qF=D\theta-Z.
\]
[Lean proves both identities](Dec26HesseNorm.lean)
\[
 X^3+Y^3+Z^3=nD^3,\qquad
 (sh)^2 X+(sk)^2 Y+(r^2-nwt)Z=n(w^2-rt)D.
\]
Indeed the binary cube sum is \(s^3(h^3-k^3)N F\). The linear form in \(X,Y\) is \(Nq\cdot F_0\), so multiplying \(qF\) by the adjugate gives the second identity. For fixed parameters the image stays on a plane section.

## When the source is singular

Suppose \(nhk\ne0\). Use \(a=1\) and replace the input coefficients \(b,c\) by \(h b,k c\). A stationary zero satisfies
\[
 nt b^2+2rb+w=0,\qquad n^2t c^2+2nw c+r=0
\]
along with \((qF)_2=0\). The left sides are the partial derivatives of this coefficient divided by \(3h^3,3k^3\). Put
\[
 u=ntb+r,\quad v=ntc+w,\quad m=Nq,\quad p=u^3,\quad j=nv^3.
\]
Then \(u^2=r^2-nwt,\ v^2=w^2-rt\). Setting \(g=r^3-nw^3\) gives \(mg=p^2-j^2\), while the row equation gives
\[
 (h^3+k^3)m+(h^3-k^3)g=2(h^3p+k^3j).
\]
Elimination yields
\[
 (m-p-j)\big((h^3+k^3)m-(h^3-k^3)(p-j)\big)=0.
\]
Consequently one of \((sh,-sk,-u,v)\) and \((sh,sk,-u,-v)\) is on the target. Either point gives exactly the displayed plane by taking the tangent. [Lean factorization and point identities](Dec26HesseTangent.lean)

If \(t\ne0\), no singular point lies on \(a=0\), since there the partials in \(b,c\) are nonzero multiples of their respective squares. If \(t=0\), the plane is already tangent at \((sh,-sk,-r,w)\). These observations are direct consequences on paper. The stationary calculation works even if \(b,c\) lie in an extension field. For instance, from any seed \(h^3-k^3+z^3=n\) with \(zhk\ne0\) and \(n(n-z^3)\ne0\), take
\[
 q=(\theta^2+z\theta+z^2)^2,\qquad s=n-z^3.
\]
Direct substitution gives a stationary zero \(b=-1/z,\ c=-z/n\). The resulting tangent plane is the original one, since \(r^2-nwt=s^2z^2\) and \(w^2-rt=s^2\).

## Three triples of linear forms

Use variables \(x,y,z\), parameters \(a,b,c,t\) and the cyclic permutation of both triples. With subscripts \(1,2,3\), use first entries
\[
 A_1=x,\quad B_1=cx+acy+tz,\quad C_1=tcx+acy+tz.
\]
Write \(P_i=A_iB_iC_i\), \(U=abc,\ W=bP_1+cP_2+aP_3\). The intended column balance
\[
 t\prod B_i-\prod C_i=(t-1)(U-t)(U-t^2)xyz
\]
comes with the stronger pair of identities
\[
 \prod B_i=W+(U^2+U-3Ut+t^3)xyz,\qquad
 \prod C_i=tW+(U^2+Ut^3-3Ut^2+t^3)xyz .
\]
When the rows are linear in \(D,Z\), both column products are linear in \(D,Z,xyz\). Thus a linear output from these columns and the two row coordinates has projective dimension at most two. [Lean identities over every commutative ring](Dec26HesseLines.lean)

These results explain the dependence for the specified constructions. They give no exclusion for points arising by different methods and no guarantee of denominator one.
