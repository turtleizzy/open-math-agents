# Simultaneous Newton polygon breaks for a linear target

Assume \(x,y,z\in\mathbb Q[T]\) with
\[
 x^3+y^3+z^3=T,\qquad x(0)=1,\quad y(0)=-1,\quad z(0)=0.
\]
This normalization costs no generality. Fermat at the constant term and the nonzero derivative give \((c,-c,0)\) up to permutation, then substitute \(c^3 T\) and divide by \(c\). All denominator statements refer to this normalization.

**Theorem on paper.** Some coefficient requires a denominator divisible by \(3^{60}\). More precisely, write \(v_r(P)=\min_i(v_3(P_i)+ir)\), \(s=x+y,\ a=(x-y)/2\). At every real weight,
\[
             v_r(s)> v_r(a)+1/2 .
\]
At every break of \(v_r(a)\), each nonzero residual root of \(a\) is also a residual root of \(s\). In particular every break of \(a\) is a break of \(s\). No specialization hypothesis at three is used.

The [field obstruction](Dec27IDInsep.lean) and [polynomial obstruction](Dec27IDFace.lean) are checked in Lean. The valuation arguments are on paper. This concerns a potential uniform formula. It does not settle representability of individual integers.

## Norms in the parameter

Let \(t^3=T\), \(A=x+z,\ B=-y-z,\ S=x+y+z\). There are polynomials \(g,h,f\in\mathbb Q_3[t]\) with
\[
 N(g)=A,\quad N(h)=B,\quad N(f)=3s,\qquad g h f=t-S.
 \tag{1}
\]
Here \(N\) is the cubic norm in the parameter. To see this, \(3sAB=T-S^3\), and \(T-S(T)^3\) vanishes on each of the three factors. For any monic polynomial divisor \(P(T)\) of \(T-S(T)^3\), substitution \(t\mapsto S(T)\) gives an isomorphism
\[
 \mathbb Q_3[t]/(P(t^3),t-S(t^3))\simeq\mathbb Q_3[T]/(P).
\]
Thus the corresponding monic divisor of \(t-S(t^3)\) has degree \(\deg P\). It has roots \(S(\beta)\) over the roots \(\beta\) of \(P\), with their multiplicities. Indeed the isomorphism applies to each primary factor over the algebraic closure. Its norm is \(P\). The assignment respects products that divide \(T-S^3\). Scale the factors for \(A,B\) to have constant coefficient one, then let \(f\) be the exact quotient. This gives (1), \(g(0)=h(0)=f'(0)=1\), \(f(0)=0\).

For a polynomial \(P(t)\) use weight \(\lambda=r/3\) in \(t\), writing \(v_\lambda\) for that valuation. The norm has weight \(3v_\lambda(P)\) in \(T\). Moreover each coefficient of \(N(P)\) attaining weight strictly less than \(3v_\lambda(P)+1\) has ordinary valuation divisible by three. Indeed
\[
             N(P)=\sum_i P_i^3 T^i+\text{mixed terms}
\]
and the mixed terms have weight at least \(3v_\lambda(P)+1\). The latter follows directly by multiplying over \(t,\omega t,\omega^2 t\), or by the three-term pure cubic norm formula. This also identifies the leading residue polynomial as the cube of the leading residue of \(P\), with \(T=t^3\) and all coefficients in \(\mathbb F_3\).

## A strict gap

Put \(h_*=\min(v_r(A),v_r(B))\le0\), \(\sigma=v_r(s)\le r-1\) since \(3s'(0)=1\). For large positive \(r\), \(\sigma-h_*>1/2\). If equality ever holds, the weight \(r\) is rational, say \(p/q\) in lowest terms with \(q>0\). At this equality \(S^3=T-3sAB\) implies \(v_r(S)\ge h_*+1/2\). Since \(A-B=2S-s\), we have \(v_r(A)=v_r(B)=h_*\), with equal initial polynomials \(M\).

Use the variable \(u\) in \(T=3^r u\), and divide by the indicated powers of three before reducing. Denote the residues for \(s,S,A-B\) at weight \(h_*+1/2\) by \(P,Q,L\). Thus \(P\ne0\), and
\[
       2Q=P+L,\qquad Q^3=\epsilon u-P M^2 .
 \tag{2}
\]
Here \(\epsilon=1\) only for \(h_*=0,\ r=3/2\), and is zero otherwise. In \(L\) every surviving coefficient comes from terms with ordinary valuations divisible by three by (1). Cancellation of a smaller valuation would increase it by at least one, so cannot intervene at this weight. For the exceptional weight \(3/2\) no such term can occur at weight \(1/2\). Also (2) by differentiation gives \(M\mid 1\), hence \(M\) constant. With \(L=0\), the two degrees on the left and right of the second equation then contradict one another, as \(P(0)=0\).

Now \(\epsilon=0\). If \(L=0\) then \(Q/M\) is a nonzero constant by (2), impossible since the active exponents at weights differing by \(1/2\) are disjoint. Hence \(L\ne0\). Comparison with any term of \(M\) shows \(q\) even, \(3\nmid p\). Indeed their ordinary valuations differ by a multiple of three, so \(p(i-j)/q\equiv 1/2\bmod 3\) for the difference of the two exponents. The same congruence puts that difference at \(\pm q/2\bmod 3q\) with the sign fixed by \(p\). The valuations for \(P\) are \(-1\bmod 3\), so the exponent differences from \(M\) are \(3q/2\bmod 3q\). Consequently with \(w=u^{3q}\),
\[
    P/M=u^{3q/2}D(w),\qquad L/M=u^{\pm q/2}E(w),
    \qquad D,E\in\mathbb F_3(w),\quad D\ne0.
\]
Cubing \(2Q=P+L\) and using (2) gives \(P/M=(P/M)^3+(L/M)^3\). Thus either
\[
     D=wD^3+E^3 \quad\text{or}\quad D=wD^3+w^{-1}E^3 .
\]
Both are impossible by the two cancellation lemmas in [Dec27IDInsep](Dec27IDInsep.lean). For example the first gives \((1/D)^2=w+(E/D)^3\). A rational \(R\) with \(2RR'=1\) has no finite zero and is the reciprocal of a polynomial \(P_1\). The resulting \(P_1'=P_1^3\) is impossible by degree. Replacing \(w\) by its reciprocal and rescaling treats the second.

This proves the gap by continuity. At every weight \(S^3=T-3sAB\) now gives \(v_r(S)>h_*+1/2\), so \(A,B,a\) have equal initial terms and their common weight is \(h_*\).

## A root at a break

Fix a break of \(a\) and abbreviate \(h_*\) to \(h_0\). In
\[
                3sa^2+z^3+s^3/4=T
 \tag{3}
\]
the weight of the first term is \(1+\sigma+2h_0\le r\). The last term is strictly heavier by the gap. Equality of the first weight to \(r\) would give
\(c M^2P+Z^3=u\) for the normalized leading terms of \(a,s,z\) (allow \(Z=0\)), with \(c\ne0\). Differentiation in characteristic three gives \(M\mid1\), impossible for a break. Thus
\[
       D=r-1-\sigma-2h_0>0,\quad H=2(\sigma-h_0)-1>0,\quad
       3v_r(z)=1+\sigma+2h_0 .
\]
After scaling \(T=3^r u\), the normalized integral polynomials \(A_1,P_1,Z_1\), each of weight zero, satisfy
\[
     A_1^2 P_1+ Z_1^3+ 3^H P_1^3/4=3^D u .
 \tag{4}
\]
One may work in a finite extension with consistent chosen powers of three. Their reductions satisfy \(M^2P=-Z^3\).

Suppose a nonzero root of \(M\) is not a root of \(P\). Choose a root of \(a\) above it, say \(T=\alpha\), so \(v_3(\alpha)=r\). Such a root exists by factoring the polynomial over the algebraic closure and reducing its linear factors after normalizing their Gauss valuations. In the open disc \(T=\alpha(1+v),\ v_3(v)>0\), the polynomial \(s\) stays of constant valuation \(\sigma\). Write
\[
       F=a/s,\quad R=z/s,\quad V=T/s^3,\quad R_0=R(\alpha).
\]
Here a function with argument \(\alpha\) is evaluated in the original coordinate. For any weight \(c>0\) on \(v\), \(V-V(\alpha)\) has weight \(r-3\sigma+c\) and its initial polynomial is linear with zero constant. Indeed \(s/s(\alpha)=1+E\) with \(v_c(E)\ge c\), and \((1+E)^3-1\) has weight at least \(\min(1+c,3c)>c\).

Let \(b=v_3(R_0)\), possibly infinite. Write \(W=R-R_0\). Dividing (3) by \(s^3\) and subtracting the value at \(\alpha\) gives
\[
      3F^2+W^3+3R_0 W^2+3R_0^2 W=V-V(\alpha).
 \tag{5}
\]
The continuous function \(1+2v_c(F)\) tends to \(1+2(h_0-\sigma)<0\) as \(c\downarrow0\). This limit is less than \(r-3\sigma\) by \(D>0\). Also \(3b\ge\min(0,r-3\sigma)\) by \(R_0^3=V(\alpha)-1/4\). For large \(c\), \(1+2v_c(F)\) has slope at least two, as \(F(\alpha)=0\). Thus some rational \(c>0\) gives
\[
      L=1+2v_c(F)=\min(r-3\sigma+c,\ 3/2+3b).
\]
Continuity and rational breakpoints here just use polynomial Gauss valuations, with denominator \(s\) of constant weight.

Then \(v_c(W)\ge L/3\), since otherwise its cube would be the unique smallest term of (5). Reduce after scaling to weight \(L\). The denominators reduce to units. The result, in a new variable \(U\), is
\[
     a_1 E_1^2=b_1 E_2^3+c_1 E_2+d_1 U,
 \qquad a_1 b_1\ne0,\qquad(c_1,d_1)\ne(0,0),
\]
where \(E_2\) may be zero but \(E_1\) is a nonconstant polynomial, since \(F(\alpha)=0\). Indeed the quadratic term in \(W\) always disappears, while the linear coefficient \(c_1\) is nonzero at \(L=3/2+3b\), and \(d_1\ne0\) at \(L=r-3\sigma+c\). This is impossible. In characteristic three the cubic variable must have degree below \(\deg E_1\). Differentiation thus gives \(E_1'=0,\ c_1 E_2'+d_1=0\). Necessarily \(c_1\ne0\). Contracting \(E_1\) and \(E_2+(d_1/c_1)U\) from polynomials in \(U^3\) to polynomials in \(U\) gives the same type of equation with smaller positive square-variable degree. This descent, also allowing a constant on the right, is [checked in Lean](Dec27IDFace.lean).

This proves that every nonzero root of \(M\) is a root of \(P\). Each break of \(a\) gives at least one such root, as \(M\) has at least two terms.

## Two further bounds at a root

First,
\[
                     D\ge3 \quad\text{or}\quad D>1+2H/3 .
 \tag{6}
\]
Indeed, take a root \(\beta\) of \(A_1\) above a nonzero root of \(M\), so \(v(P_1(\beta))>0\). By (4) the valuation \(w=v(Z_1(\beta))\) is at least \(\min(D/3,H/3+v(P_1(\beta)))\). Differentiate (4) at \(\beta\) to get
\[
       D\ge 1+\min(2w,H+2v(P_1(\beta))).
\]
This proves (6).

Second, if a nonzero root is simple for both \(M\) and \(P\), then \(D=3\). In this case \(Z\) too has a simple root there. Let \(\gamma\) be the root of \(P_1\) in that disc. If \(\beta=\gamma\) then \(w=D/3\). Otherwise \(c=v(\beta-\gamma)=v(P_1(\beta))=v(Z_1(\beta)-Z_1(\gamma))\) by the simple reductions. As \(v(Z_1(\gamma))=D/3\), the previous lower bound on \(w\) implies \(c\ge D/3\), and then \(w=D/3\). In either case \(Z_1'(\beta)\) is a unit. In the differentiated equation the term from \(Z_1^3\) has valuation \(1+2D/3\), strictly smaller than the term from \(3^H P_1^3/4\). This forces \(D=1+2D/3\), giving \(D=3\).

Conversely, if \(D=3\) and \(H\ge3\), each nonzero root of \(M\) is simple for both \(M\) and \(P\). Indeed \(w=1\) directly from (4). Its derivative gives \(v(Z_1'(\beta))=0\) since \(1+H>3\). The multiplicity of this root in \(M^2P=-Z^3\) is therefore three, as required.

## The first break and the denominator

Let \(r=3\lambda\) be the largest break of \(a\). Such a break exists, since \(a(0)=1\), and a constant \(a\) would contradict the strict gap already at weight zero. At this break \(h_0=0\), and \(\lambda>1/2\) by the gap and \(\sigma\le r-1\). Write \(b=v_\lambda(f)=(1+\sigma)/3>1/2\). We have \(D=3(\lambda-b)>0\), \(H=6b-3\) in (4). Thus by (6)
\[
      \lambda\ge b+1\quad\text{or}\quad 3(\lambda-b)>4b-1 .
 \tag{7}
\]
In particular \(\lambda>5/6\), and when \(b\ge1\) we have \(\lambda\ge b+1\).

As \(a,A,B\) have the same initial forms, (1) identifies \(M\) with the common initial polynomial \(g_0=h_0^{\rm pol}\) of \(g,h\) at weight \(\lambda\), and \(P\) with the initial polynomial \(f_0\) of \(f\). We identify the parameters by renaming the residue variable, since the coefficients are in \(\mathbb F_3\) and \(T=t^3\). Here \(M(0)=1\), and \(M\) is nonconstant. Thus \(f\) too has a break. Moreover its smallest active exponent \(\ell\) is a positive multiple of three by \(M^2P=-Z^3\).

Write \(\lambda=p/q\) in lowest terms with \(p,q>0\). Let \(u\) be the negative ordinary valuation of the coefficient of \(t^\ell\) in \(f\), so \(b=\ell\lambda-u\). Then \(u>0\) since \(b<\lambda\). Also \(3\mid u\), as \(Z\) has lowest exponent \(\ell/3\) and \(v_r(z)=b\), so the corresponding ordinary valuation of the coefficient of \(z\) is \(-u/3\). Finally \(v_0(f)\le -u-p\) since another active exponent is at least \(\ell+q\).

For two useful integrality bounds put \(G=(g+h)/2,\ K=(g-h)/2\). Then
\[
         S=s/2 + N(K) + \operatorname{Tr}(G^\# K)
 \tag{8}
\]
by (1), where \(G^\#=G(\omega t)G(\omega^2t)\). The trace is three times projection to exponents divisible by three, hence has valuation at least \(1+2v_\lambda(G)+v_\lambda(K)\). The same formula holds at every weight. At weight zero let \(m=v_0(g)=v_0(h)\), so \(v_0(a)=3m\). This is negative since \(v_0(s)\le-1\). As before, \(v_0(G)=m\) and now \(v_0(K)\ge m+1\) by integrality of these valuations. Write \(b'=v_0(f)\). Then
\[
 v_0(S)=b'+2m,\qquad v_0(s)=3b'-1>b'+2m
\]
by the strict gap and the equation for \(S^3\). Both norm and trace terms in (8) have valuation at least \(3m+2\). We deduce
\[
                         -m\ge 2-b'\ge u+p+2.
 \tag{9}
\]


Let \(jq\) and \(iq\) be the widths in exponents of \(M,P\) respectively, positive multiples of \(q\) by the weights in \(g,f\). Thus the highest active indices of \(g,f\) are \(jq,\ell+iq\). Their valuations and (9) give
\[
                      -m\ge N=\max(jp,u+ip+2).
\]
We have the following additional necessary conditions.

* \(3\mid q(j-i)\) by the highest degree in \(M^2P=-Z^3\).
* If \(b<3/2\) then \(3\mid j-i\). Indeed the two extreme coefficients of \(Z\) are at indices differing by \(q(2j+i)/3\). At the first break \(v_\lambda(G)=0,\ v_\lambda(K)=\tau>0\). Since \(v_r(S)=b<\sigma\), (8) forces \(3\tau=b\) and the norm of \(K\) to be uniquely dominant. Otherwise \(\min(1+\tau,3\tau)\) could not give \(b<3/2\). Thus the leading polynomial of \(S\), equal to \(Z\), coincides with the leading polynomial of \(K\) after renaming variables. Its extreme exponents differ by a multiple of \(q\), proving the claim.
* If \(i=j=1,\ 3\nmid q\), then \(D=3\). In this case both \(M,P\), after removing their monomials, are binomials of degree \(q\), so every nonzero root is simple. They share such a root.
* If \(D=3,\ H\ge3\), then \(j\le i\). All roots of \(M\) are simple roots of \(P\), as shown after (6).

Suppose \(-m\le19\). The resulting list is very short. The [exact arithmetic check](Dec27IDFaceCheck.py) loops over \(1\le p\le14,\ 1\le q\le16\) by (7) and \(N\le19\), positive multiples of three \(\ell\le18,\ u\le15\) by \(u+p+2\le19,\ \ell<1+u/\lambda\), and all positive \(i,j\) satisfying \(N\le19\). It retains \(\gcd(p,q)=1,\ \lambda>5/6,\ 1/2<b<\lambda\), (7) and the four conditions just proved. The last column is \(L=\lambda-(b-1/2)/\ell\).

| \(p\) | \(q\) | \(\ell\) | \(u\) | \(i\) | \(j\) | \(N\) | \(L\) |
|---:|---:|---:|---:|---:|---:|---:|---:|
|4|1|3|9|1|1|15|19/6|
|4|1|3|9|2|2|19|19/6|
|5|2|3|6|1|1|13|13/6|
|5|2|3|6|2|2|18|13/6|
|6|5|3|3|2|2|17|7/6|
|7|3|3|6|1|1|15|13/6|
|8|5|6|9|1|1|19|19/12|

In each case \(i=j\). As the weight \(\mu\) decreases from \(\lambda\), until the next break of \(g\) we have
\[
 v_\mu(f)-v_\mu(g)
 \le b-(\ell+iq-jq)(\lambda-\mu)=b-\ell(\lambda-\mu).
\]
The strict gap says the difference on the left is always greater than \(1/2\). Thus \(g\) has another break in \(L<\mu<\lambda\). In every row this interval has no rational number with positive reduced numerator at most six, by testing denominators up to six since \(L>1\). By the simultaneous-root result \(f\) has a break there too. As for the first break, an exponent change lowers each new ordinary valuation by at least the reduced numerator of that break. Hence \(-m\ge N+7\ge20\), a contradiction. This proves \(v_0(a)=3m\le-60\). The strict gap gives the same minimum coefficient valuation for \(x\) and \(y\).
