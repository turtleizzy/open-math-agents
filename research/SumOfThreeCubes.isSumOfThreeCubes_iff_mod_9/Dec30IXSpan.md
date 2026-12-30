# Three quadratic graphs and a resultant with two endpoint factors

This is a collection of necessary conditions on a sequence of changes in the [single exceptional prime argument](Dec30IXJetGap.md). It does not assume a fixed upper bound on the lengths of the gaps. It applies to a run of quadratic graphs when \(\eta_0<2/5\). Proving eventual linearity or a contradiction for every such run remains open. These tests also do not construct a row or an integral representation.

## A determinant with only one loss at each endpoint

Write \(A,D\) for nonzero integer binary forms of degrees \(d,m\), with \(m=d-1\) and \(d\ge2\). Suppose two forms \(J_i\) of positive degrees \(n_i\) have
\[
                 L_i J_i\in(A,D)\qquad(i=1,2),
\]
where \(L_i\) is primitive linear, vanishing at the primitive vector \(u_i\), and the ideal is over the integers. Put \(h_i=\gcd(A(u_i),D(u_i))\). Suppose \(n_1+n_2\ge d+m\). Then
\[
       \operatorname{Res}(A,D)\mid h_1 h_2\operatorname{Res}(J_1,J_2).       \tag{1}
\]
In fact one can replace \(h_i\) by any integer clearing the ratio at the endpoint in the following sense. Write \(L_iJ_i=A E_i-D C_i\) with homogeneous coefficients of the indicated degrees. It suffices that
\[
           h_i (C_i(u_i),E_i(u_i))=\beta_i(A(u_i),D(u_i))
\]
for an integer \(\beta_i\). For \(h_i\) given by the gcd this follows from the primitive direction of the pair of values, with the zero pair trivial for divisibility.

Take \(k=n_1+n_2-1\). In the degree \(k\) Sylvester matrix for \(J_1,J_2\), put \(b_i=k-n_i\ge0\). In the block for \(J_i\) change the multiplier basis to \(L_i\) times the monomials of degree \(b_i-1\), followed by \(W_i^{b_i}\), where \(W_i(u_i)=1\) and \(L_i,W_i\) are a unimodular pair. This is a unimodular change, including when \(b_i=0\). Multiply the last column by \(h_i\). All columns are now in the degree \(k\) image of multiplication by \(A,D\). Indeed, in the last column subtract the syzygy from the coefficients of \(h_i W_i^{b_i}(A E_i-D C_i)\). Namely, replace \(h_i W_i^{b_i} E_i\) by
\[
              h_i W_i^{b_i} E_i-\beta_i W_i^{k+1-d-m}D
\]
and similarly use \(A\) in the other coefficient. Both new coefficients vanish at \(u_i\), so divide integrally by \(L_i\). This proves the assertion after canceling the linear factor.

For completeness, every determinant of \(k+1\) degree \(k\) columns in that image is a multiple of \(\operatorname{Res}(A,D)\). Order rows by increasing degree in \(Y\). Set \(e=k+1-d-m\). First take the ordinary \(d+m\) Sylvester columns raised to degree \(k\) by \(X^e\), then the extra \(e\) shifts of \(D\), then the extra \(e\) shifts of \(A\). The matrix has the shape
\[
 [M\ U], \qquad M=\begin{pmatrix} S&T\\0&B\end{pmatrix},
\]
where \(S\) is the ordinary Sylvester matrix and \(B\) is triangular with diagonal \(D(0,1)\). By an integral shear at the start we can arrange \(D(0,1)\ne0\). The \(e\) shifts of the syzygy \((D,-A)\) have last block \(B\), hence \(M K+U B=0\) for an integral \(K\). Consequently
\[
      \det(M X+U Y)=\det S\cdot
                    \det\begin{pmatrix}X&K\\Y&B\end{pmatrix}.
\]
Multiply the last block matrix on the left by \(\left(\begin{smallmatrix}M&U\\0&1\end{smallmatrix}\right)\) and cancel \(\det B\). This proves (1). In particular neither shared content of the two endpoint gcds nor denominator content in \(D\) requires a change of the loss.

[Lean checks the general block identity](Dec30IXSpan.lean). For \(d=n_1=n_2=2\), [the column matrix](Dec30IXSpanColumn.lean), [the two-block change](Dec30IXSpanLift.lean) and [the endpoint argument](Dec30IXSpanCut.lean) prove (1) in the form `edge_resultant`, with \(D(0,1)\ne0\), complements of determinant one, and specified ratios at the endpoints. The interpretation for arbitrary degrees is a paper argument.

## The two planes

For quadratic \(A,C_i,J_i\) and linear \(D,E_i\), put \(\mathcal P=A-D Z\). Then
\[
    h_i E_i-\beta_i D=H_i L_i,\qquad h_i C_i-\beta_i A=K_i L_i,
    \qquad h_i J_i= H_i A-D K_i .
\]
Here \(H_i\) is an integer and \(K_i\) a linear form. Write \(p_i=(K_{ix},K_{iy},H_i)\), encoding the plane \(K_i-H_i Z=0\). Take \(W\) to be the cross product of the coefficient rows \((K_{ix},K_{iy},-H_i)\). There is an exact identity
\[
 h_1^2 h_2^2 \operatorname{Res}(J_1,J_2)
             =\operatorname{Res}(A,D)\mathcal P(W).                     \tag{2}
\]
This follows by expansion, as [verified in Lean](Dec30IXSpanDual.lean). If \(h_1h_2\operatorname{Res}(A,D)\ne0\), the two-cut resultant vanishes exactly when the planes are dependent or their projective intersection belongs to the conic. If the resultant vanishes and the planes are independent, their intersection is rational and belongs to all three conics, since
\[
            h_i(C_i-E_i Z)-\beta_i \mathcal P=L_i(K_i-H_i Z).
\]
A zero resultant case therefore still requires attention.

## A dual vector at each change

All logarithms below are to base \(p\), with errors \(o(h)\) in comparisons at scale \(p^h\). Equivalently take limits after dividing by a common logarithmic scale on subsequences with bounded scale ratios. We use the scalar test, the adapted bases and the [primitive graphs](Dec30IXJetGap.md), with \(E\) supported at \(p\). Take \(\eta_0<\eta<2/5,\ a=1-\eta,\ L=1/(2\eta)-1,\ \sigma=1/2-L\). We may take \(\eta\) as close to \(2/5\) as desired.

At consecutive balanced powers \(B=p^h,\ B'=BPQ=p^{h'}\) use basis matrices \(U=(u,v)\) and \(U'=U T\), with
\[
 T=\begin{pmatrix}P&l\\0&Q\end{pmatrix},\qquad
 \log P=w+O(1),\quad \log Q=w,\quad h'=h+2w+O(1),\quad |l|\ll Q .
\]
For a changing edge \(w/h\) is bounded away from zero along any sequence of such changes. Indeed for \(w=o(h)\) the ordinary cross difference is too small for its precision by the strict bound \(\sigma<1/4\). Here \(u\) is primitive, \(v_p(u_y-r u_x)=h+w\), and \(r,s_*\) denote the fixed lattice slope and mark in the scalar test.

Take quadratic laws \(A/D,A'/D'\) in these bases, with minimal losses of precision \(z,t\), measured in powers of \(p\), and let
\[
 V=\max(\log\|D\|,\log\|A\|-h/2),\qquad V'\ \text{defined at }h'.
\]
Thus \(V\le\sigma h-z,\ V'\le\sigma h'-t\) up to the indicated errors. The congruences are \(A\equiv(SX+T_0Y)D\bmod p^{h-z}\) and the corresponding one at the right with mark \(P S X+(l S+Q T_0)Y\), where \(S=s_*u_x,\ T_0=s_* v_x\).

As in the [midpoint comparison](Dec30IXWide.md), write the shared value as
\[
 M=A_0/D_0=A'_0/(P D'_0)=k/g,\qquad
 p\nmid g,\quad(g,k)=1,\quad g>0,
\]
with subscript zero for the coefficient independent of \(Y\). Write
\[
  D_0=g\alpha,\quad D'_0=g\alpha',\qquad
  s=v_p(\alpha),\quad s'=v_p(\alpha').
\]
The shared value follows from the small lift for \(u\) at \(BQ\), compared with each graph using the strict margin \(2\sigma<1/2\). Only the degree-two case is needed here.

Form the physical conic
\[
 \mathcal P_U(X,Y,Z)=B^{-1} A(\operatorname{adj}U\, (X,Y)^t)
                             - Z D(\operatorname{adj}U\, (X,Y)^t).
\]
It has denominators only at \(p\), cleared by \(p^z\). In fact the mark composed with the adjugate is \(s_* B X\). Also \(\|\mathcal P_U\|\ll p^{h/2+V}\). At a change there is a nonzero rational linear form \(\pi\) with
\[
        Q\alpha'\mathcal P_U-\alpha\mathcal P_{U'}
                  =\det(u,(X,Y)^t)\,\pi(X,Y,Z).                        \tag{3}
\]
Indeed the two conics at \(u\) are \(B\alpha(k-gZ)\) and \(BQ\alpha'(k-g Z)\). Their indicated combination vanishes on the plane spanned by \((u,0)\) and the last coordinate vector, and the laws differ.

Put \(d_*=\max(0,z-s',t-s)\). The plane \(\widehat\pi=p^{d_*}\pi\) has integral coefficients, by (3) and primitivity of the linear factor. Its height satisfies
\[
   \log\|\widehat\pi\|\le
          w+d_*+\max(V+\log|\alpha'|,\ V'+\log|\alpha|)+o(h)=:\mathcal H.
                                                                         \tag{4}
\]
Indeed the height of the linear factor is comparable with \(p^{h/2}\), and the norm of a product of two real forms of fixed degrees is bounded below by a fixed positive constant times the product of the norms.

There is also the full midpoint congruence
\[
                      v_p(\widehat\pi(1,r,s_*))\ge h+w .                 \tag{5}
\]
To see it, set \(m=v_p(M-S)-h\). Then \(m\ge w-t-s'\) by the right constant coefficient. The coordinates of \(\operatorname{adj}U\,(1,r)^t\) have orders at least \(h,h+w\), respectively. Inserting the residual with the mark subtracted gives
\[
 v_p(\mathcal P_U(1,r,s_*))\ge 2h+\min(m+s,w-z),\qquad
 v_p(\mathcal P_{U'}(1,r,s_*))\ge 2h'-t.
\]
After multiplying by \(p^{d_*}\), each summand on the left of (3) has order at least \(2h+2w\). Divide by the exact order \(h+w\) of the linear factor.

In particular, for two successive changes at logarithmic midpoints \(j=h+w\le j_1\), the following alternative holds on any limiting sequence:
\[
 \widehat\pi,\widehat\pi_1\text{ are proportional},\qquad\text{or}\qquad
                   \mathcal H+\mathcal H_1\ge a j .                    \tag{6}
\]
In fact two independent integral forms vanishing at \((1,r,s_*)\) modulo \(p^j\) give, by their cross product, a nonzero triple \((x,y,k)\) satisfying \(y\equiv r x,\ k\equiv s_* x\bmod p^j\). If the product of their heights is at most \(p^{aj}\), its first coordinate cannot be zero for large \(j\), and this violates the scalar test with both multipliers one. The [finite cross-product test](Dec30IXSpanVector.lean) is checked in Lean. If the planes eventually have one fixed direction, the corresponding exact rational linear relation at \((1,r,s_*)\) contradicts the scalar test as in the [linear bridge](Dec30IXBridge.md). Indeed its last coefficient is nonzero by irrationality of \(r\), and a fixed linear lift works on every balanced power.

## Normalizations on the two sides

Form the binary quadratic \(J\) by
\[
           Y J=(A\circ T)D'-(D\circ T)A'.
\]
The first coefficient vanishes by the shared value, and the change means \(J\ne0\). Let
\[
 \theta_R=\max(z,t+s'),\qquad \theta_L=\max(z+s,t),\qquad
 J_R=p^{-h-w+\theta_R}J,\qquad J_L=p^{-h'-w+\theta_L}(J\circ\operatorname{adj}T).
\]
Both forms are integral. For \(J_R\), subtract the mark on both sides before taking the cross difference. The terms on the left containing \(QY\) have order at least \(h+w-z\), the term from the first coefficient has order at least \(h+w-t-s'+s\), and the other product has order at least \(h'-t\). For \(J_L\), use
\[
 Y(J\circ\operatorname{adj}T)=Q\big(PQ A(D'\circ\operatorname{adj}T)
                                      -D(A'\circ\operatorname{adj}T)\big).
\]
Subtracting the mark gives order at least \(h'+w-\max(z,t)\).

Use \(R=\operatorname{Res}(A,D),\ \rho=v_p(R)-h+z\ge0\), and similarly \(R',\rho'\). Put \(D^\perp=(-D_1,D_0)\) and likewise for \(D'\). The following evaluations hold:
\[
          v_p(J_R((D')^\perp))\ge w+\rho',\qquad
          v_p(J_L(D^\perp))\ge \rho.                                  \tag{7}
\]
For example, before normalization \(D'_0 J((D')^\perp)=-(D\circ T)((D')^\perp)R'\). Use the corresponding formula with the adjugate for the other side.

Write \(\mu_R,\mu_L\) for the logarithmic heights of \(J_R,J_L\). Both have the bound, with the corresponding choice of \(\theta\),
\[
 \mu\le w-h/2+\max(V+\log\|D'\|,\ V'+\log\|D\|)+\theta+o(h).            \tag{8}
\]
This follows from the two cross products and \(\|T\|,\|\operatorname{adj}T\|\ll p^w\). In the case of full precision and unit first denominators, this gives
\(\mu\le 3w/2-(1/2-2\sigma)(h+w)+o(h)\).

## The intervening interval

Take a quadratic graph unchanged between the right endpoint \(a_0\) of a change and the left endpoint \(b_0\) of the next change. Denote the logarithmic scales by \(h_a,h_b=h_a+e\) and the intervening basis matrix by \(M_0\), so
\[
        \det M_0=p^e,\qquad \|M_0\|\ll p^{e/2}.
\]
We allow \(e=0\), including a change of short basis there. The estimates below concern sequences with bounded \(h_b/h_a\). Write \(J_-\) for \(J_R\) at the incoming edge and \(J_+\) for \(J_L\) at the outgoing edge. The endpoint multipliers of the middle graph are
\[
          \alpha_a=D_{a,0}/g_{\mathrm{in}},\qquad
          \alpha_b=D_{b,0}/g_{\mathrm{out}}.
\]
Use \(u_a=\log|\alpha_a|-v_p(\alpha_a)\) and \(u_b=\log|\alpha_b|-v_p(\alpha_b)\) for the sizes of their parts away from \(p\).

With choices of simultaneous signs, there is a \(q\) with \(0\le q\le e\) such that
\[
       A_a\circ M_0=p^q A_b,\qquad D_a\circ M_0=p^q D_b.
\]
Indeed the pairs are primitive, the matrix is invertible at every other prime, and the two denominators have unit content at \(p\). Applying the adjugate to the denominator identity gives \(q\le e\). Put
\[
    \delta_-=\max(0,z_b-z_a),\qquad \delta_+=\max(0,z_a-z_b).
\]
Unless \(\operatorname{Res}(J_-\circ M_0,J_+)=0\), we obtain
\[
 \boxed{\quad
  \log|R_a|-h_a+z_a
      \le 2q+\delta_-+2\delta_+ + u_a+u_b+2\mu_-+2\mu_+ + O(1).
 \quad}                                                               \tag{9}
\]
Here \(\mu_\pm\) are the actual logarithmic heights before composition by \(M_0\). In particular there is no added term \(2e\) from the archimedean size of that composition.

To prove this, at each prime different from \(p\), all basis changes and all powers used in normalizing the cuts are units or unimodular matrices. Apply (1) to the middle graph and its two cuts in the same coordinates. The gcd at each endpoint, away from \(p\), is the prime-to-\(p\) part of the indicated \(\alpha\) by reduction of \(k/g\). The computation can be made over the integers localized at that prime by the same determinant argument. Thus the prime-to-\(p\) part of \(R_a\) divides the corresponding part of \(\alpha_a\alpha_b\operatorname{Res}(J_-\circ M_0,J_+)\).

For the prime \(p\), work in coordinates whose first variable is the denominator, completed to a unimodular basis independently at both ends. The substitution becomes
\[
                X\longmapsto t_0 X,\quad Y\longmapsto l_0 X+r_0Y,
                \quad t_0=p^q,\quad r_0=p^{e-q}.
\]
We may take determinant-one coordinate changes. If \(q>0\) and \(e>q\), then \(l_0\) is a unit. Indeed the unchanged-interval basis matrix has a unit entry, since the later basis has an element with unit first coordinate in physical space.

Write \(F_i=(A_i-\text{mark}_i D_i)/p^{h_i-z_i}\). Its last coefficient in these coordinates has order \(\rho_i\), by the resultant formula. The exact identity
\[
           p^{\delta_-} F_a\circ M_0=t_0^2 r_0 p^{\delta_+} F_b
\]
implies
\[
      \rho_a+\delta_-\ge2q,\qquad
      \rho_b+\delta_+=e-q+\rho_a+\delta_- -2q .
\]
For the first inequality let \(a X^2+bXY+cY^2\) denote \(p^{\delta_-}F_a\) in these coordinates. Then \(t_0^2\) divides both \(t_0^2 a+t_0 l_0 b+l_0^2 c\) and \(t_0 b+2l_0 c\), hence divides \(l_0^2 c\). If \(r_0=1\) use the last coefficient directly.

Set \(z_*=p^{\rho_a+\delta_- -2q}\). By (7), the last coefficients of \(p^{\delta_-}J_-\) and \(p^{\delta_+}J_+\) are divisible by \(t_0^2 z_*\) and \(r_0 z_*\), respectively. After the substitution their resultant is divisible by \((t_0 r_0)^2 z_*\). This is immediate by inserting the first transformed coefficient triple
\[
                (t_0 x,\ t_0 r_0 y,\ t_0^2 r_0^2 z_* c_1)
\]
and the second triple \((a_2,b_2,r_0 z_* c_2)\) in the quadratic resultant. [Lean checks these coefficient and divisibility calculations](Dec30IXSpanOrder.lean). Removing the two scalar multiples gives
\[
  v_p\big(\operatorname{Res}(J_-\circ M_0,J_+)\big)
          \ge 2e+\rho_a-2q-\delta_- -2\delta_+ .
\]
The upper bound for the logarithm of the same nonzero integer is
\(2e+2\mu_-+2\mu_++O(1)\). Combining the primes proves (9).

## Scope

The plane identity, the block determinant, the quadratic endpoint theorem and several integer divisibility steps above have Lean proofs under their stated algebraic hypotheses. Translating the row into these data, making changes of frame over the local rings, comparing heights and taking limiting subsequences are paper arguments. The general exclusion of nonlinear changes remains open.
