# A cubic-field trace in a plane through a rational flex

Let \(u^3=2\), \(K=\mathbb Q(u)\), and fix any nonzero rational \(n\). Write \(k=n/6\). Take \(\eta=h+ju+lu^2\) with \(j^2+2hl=0\), and write \(\eta^2=a+bu\), so \(a=h^2+4jl\), \(b=2hj+2l^2\). The degree-one Vaserstein construction gives the conjugate points
\[
 (x,y,z)=\left(k/\eta^2+\eta,\;k/\eta^2-\eta,\;-ku/\eta^2\right)
\]
at the prescribed target. They lie in the rational plane \(3a(x+y)-6bz=n\). The point at infinity \((1:-1:0:0)\) is a rational flex of the smooth plane cubic, since its tangent line \(x+y=0\) cuts it with multiplicity three. On this plane use coordinates \(U=2k/(x+y), V=k(x-y)/(x+y)\). The equation becomes
\[
 V^2=U^3+\frac{k^2}{6b^3}\big((U-a)^3-2b^3\big).
\]
The three old points are \((\eta^2,\eta^3)\) and their conjugates. Interpolating the ordinates by a quadratic and taking the residual intersection gives a rational section explicitly. Set \(L=jb+al,\ N=a^3+2b^3=N_{K/\mathbb Q}(\eta)^2\). For \(bL\ne0\), put
\[
 U=\frac{6l^2N+bk^2}{6L^2},\qquad
 V=\frac{LU^2+(hb^2-ajb-2a^2l)U+lN}{b^2}.
\]
Then the displayed Weierstrass equation holds, giving the rational triple
\[
 \left((k+V)/U,\ (k-V)/U,\ k(a/U-1)/b\right).
\]
Changing both signs of \(V\) merely swaps two coordinates. At singular fibers the algebraic identity still applies. The conic parametrization is \((h,j,l)=(2r^2,2rs,-s^2)\) up to a rational scalar, with coprime integral \(r,s\) in the nondegenerate branch. The excluded cases with \(h=0\) or \(l=0\) have \(L=0\). In this parametrization \(b=2s(4r^3+s^3)\), \(L=12rs^2(r^3+s^3)\).

There is no rational zero of \(U\) for \(bL\ne0\). Indeed \(k^2=-6l^2N/b\) would require \(-6b\) a rational square, hence \(Y^2=-3(4(r/s)^3+1)\) for some \(Y\). This gives \((-12r/s,12Y)\) on \(Y'^2=X'^3-432\). The exponent-three Fermat theorem restricts its affine rational points to \((12,\pm36)\), which forces \(r=-s\) and \(L=0\). Thus this rational construction is defined at every prescribed nonzero \(n\). Its polynomial identities are in [FieldFlexTrace.lean](FieldFlexTrace.lean). Rational representability for all targets was already known.

## Integral examples and an obstruction at 3

At \((r,s)=(1,2)\) take \(k=144t\) and divide the resulting coordinates by 6. At target \(4t\) the three coordinates are
\[
 \frac{t^4+118t^2+972t-2}{18(2t^2+1)},\qquad
 -\frac{t^4+118t^2-972t-2}{18(2t^2+1)},\qquad
 -\frac{t(t^2+68)}{2t^2+1}.
\]
Allow common rational rescaling \(e\), changing the target to \(4t e^3\). At \(t=1/5\) and \(e=50\) this gives the primitive integer triple \((507,493,-630)\) at 100000. For this one shape every nonzero cubefree target is excluded. To see this put \(t=A/B\) in lowest terms with \(A,B>0\) by sign and overall negation. The pair sum is \(108eAB/(2A^2+B^2)\). If \(p\mid2A^2+B^2\), \(p\nmid6\), then \(p\nmid AB\); integrality forces \(p\mid e\) in valuation notation, so \(p^3\mid n\). At 3 dividing this denominator, \(3\nmid AB\) and cubefreeness forces \(v_3(e)=0\), hence \(v_3(2A^2+B^2)\le3\). The factor 2 has exponent at most one by coprimality. Thus \(2A^2+B^2\mid54\). The possible \((A,B)\) are \((1,1),(1,2),(1,4),(1,5),(2,1),(5,2)\), yielding primitive absolute targets 864, 221184, 262144, 100000, 8 and 40960 respectively. All other integral rescalings are their integer cube multiples.

For every shape, including arbitrary rational rescaling, an integral output has \(v_3(n)\ne1\). Suppose otherwise and let \(q\) be the common scale applied to the primitive source \(\eta_0=2r^2+2rsu-s^2u^2\), so the construction with \(k=n/(6q^3)\) on the primitive shape is rescaled by \(q\). The three integral coordinates must all be congruent to the same \(\epsilon=\pm1\) modulo 3, and \(n/3\equiv\epsilon\bmod3\). If \(3\nmid r+s\), then \(a-b\equiv1\bmod3\) since it is the square of the nonzero residue of \(\eta_0\) at \(u=-1\). The plane equation gives
\(n/3=q^2[a(x+y)-2bz]\) and the bracket is \(-\epsilon\bmod3\). This forces \(q\) a 3-adic unit and contradicts the residue of \(n/3\).

If \(3\mid r+s\) and \(r+s\ne0\), write \(w=v_3(r+s)\ge1\). The explicit formulas give \(v_3(b)=1, v_3(L)=2+w\) and \(v_3(N)=4\). For the last equality, the norm is \(4(2r^6+10r^3s^3-s^6)\) with \((r/s)^3\equiv-1\bmod9\), making the parenthesis exactly divisible by 9. Write \(f=v_3(q)\), so \(v_3(k)=-3f\). The summands of \(6l^2N+bk^2\) have distinct valuations 5 and \(1-6f\). The output sum \(x+y=2qk/U\) has valuation \(2w-2f\) for \(f<0\) and \(4+2w+4f\) for \(f\ge0\). Both are positive, while \(x+y\equiv2\epsilon\ne0\bmod3\). This excludes the entire ramified target class for this trace construction. It imposes no restriction on independent representations of the same target.

The classes \(n\equiv\pm2\bmod9\) are excluded as well. Such a triple has exactly two unit coordinates of equal sign modulo 3 and one coordinate divisible by 3. In particular every pair sum is a unit. Write \(q=3^f v\) with \(v\) a 3-adic unit. The integral plane equation forces \(f<0\) since \(v_3(n/3)=-1\). If \(3\mid s\) then \(a\) is a unit and \(b\equiv0\bmod3\), so the bracket \(a(x+y)-2bz\) would be a unit. Its valuation would have to be the odd integer \(-1-2f>0\), a contradiction.

Now suppose \(3\nmid s(r+s)\). The norm \(C=N_{K/\mathbb Q}(\eta_0)\) and \(b\) are 3-adic units, while \(v_3(L)=1+v_3(r)\). Since \(v_3(k)=-1-3f\ge2\), the numerator of \(U\) has valuation exactly 1. Thus \(v_3(x+y)=1-2f+2v_3(r)>0\).

It remains that \(3\mid r+s\). Write \(w=v_3(r+s)\ge1\). For \(f\le-2\), the two valuations in the numerator of \(U\) are 5 and \(-1-6f>5\), so \(v_3(x+y)=-1-2f+2w>0\). When \(f=-1\), we have \(k=9n/(2v^3)\). A unit pair sum forces the valuation of \(6l^2C^2+bk^2\) to be \(6+2w\). Dividing by \(3^5\) yields
\[
 2l^2(C/9)^2+(b/3)(k/9)^2\equiv0\pmod9.
\]
Put \((r/s)^3=-1+9d\) with \(d\in\mathbb Z_3\). The norm and coefficient give \(C/9=4s^6(-1+6d+18d^2)\), \(b/3=2s^4(-1+12d)\), and \(l^2=s^4\). Using \(s^6\equiv v^6\equiv1\bmod9\), substitution reduces the congruence to \(64(1-3d)\equiv n^2(1-3d)\bmod9\), forcing \(n\equiv\pm1\bmod9\). Thus every integral specialization of this trace, over all shapes and rational scales, has target residue 0, 1 or 8 modulo 9.
