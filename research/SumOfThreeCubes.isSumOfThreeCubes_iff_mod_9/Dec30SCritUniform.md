# A uniform price for the rational center

This paper argument quantifies
[the endpoint characterization](Dec30SCritEndpoint.md).
It uses the same notation. The estimate for a given single-pole
center is elementary, including the inverse sum in
[SCritDensity](Dec30SCritDensity.md). The application to arbitrary
rows inherits the affine paper input of
[SCritSparse](Dec30SCritSparse.md).

Fix a noncube integer \(n\) and \(C>0\). Suppose a row has local
points \(U_\ell=P=A/D\) at every \(\ell\ne p\), where \(P\) is of
level \(n\), in reduced form, \(D=p^d,\ d>0\). At \(p\) write
\(U=U_p\), and assume \(J(A)\cdot U=nD^2\).
Put \(H=\max(D,\|A\|_\infty)\). Then
\[
 \boxed{\quad
   \limsup_{X\to\infty}\frac{E_C(X)}{X^{1/3}}\gg_{n,C} H^2,\qquad
   \liminf_{X\to\infty}\frac{E_C(X)}{X^{1/3}}\gg_{n,C}
                     \frac{H^2}{\sqrt p}\ge H^{3/2}.\quad}        \tag{1}
\]
In the second estimate the last comparison concerns the two height
factors. No balance condition on \(U\) is needed. The threshold
in \(X\) used for a given center need not be uniform.

Consequently if \(n\) has no representation, then for each fixed
\(C>0\)
\[
        \inf_{\text{rows}}\ \limsup_{X\to\infty}
                  E_C(X)/X^{1/3}>0 .                             \tag{2}
\]
Indeed any row with finite limsup has the required single-pole form
by the endpoint characterization, and its height is at least one.
If there are no rows, the infimum is understood as \(+\infty\).
Conversely a constant integral solution gives zero in (2).
Thus even rows depending on a small constant \(\epsilon>0\)
would suffice if they could achieve
\(E_C(X)\le\epsilon X^{1/3}\) eventually for every \(\epsilon\),
with \(C\) fixed. In a family with a common finite bound on the
limsup and no representation, only finitely many rational centers
can occur.

## Two normalizations

Let \(h=\gcd_i A_i^2\), \(W=J(A)/h\), and
\(L=\|W\|_2^{1/2}\). Here \(h\mid n\), since \(h\mid nD^3\)
and \(p\nmid h\). Also \(L^2\gg_n H^2\) since
\(|n|D^3\le3\|A\|_\infty^3\). Complete \(W\) to a unimodular
column basis \(E_1,E_2,W\). In that basis write
\[
                    J(U)=c_1E_1+c_2E_2+c_3W
                         \qquad(c_i\in\mathbb Z_p).
\]
Put \(r=\min(v_p(c_1),v_p(c_2))\). In fact \(r\le v_p(n)\).
For every \(a\le r\), pairing the congruence
\(J(U)\equiv c_3 W\bmod p^a\) with \(U\) gives
\(n\equiv c_3 n D^2/h\bmod p^a\), and \(1-c_3D^2/h\)
is a unit. Exchange the first two columns if needed and write
\[
             c_1=K u,\quad c_2=K u\beta,\quad c_3=u s,
             \qquad K=p^r\le |n|,\quad u\in\mathbb Z_p^\times.
\]
Both \(\beta,s\) are locally integral.

For \(B=p^e\), project the lattice on \(E_1,E_2\) orthogonally to
\(W^\perp\) by \(\pi\). Its area is \(1/\|W\|_2\) by the three-column
determinant. Imposing \(y\equiv\beta x\bmod B\) on the coefficients
gives area \(B/L^2\). Thus there is a nonzero pair with
\[
         V_0=xE_1+yE_2,\qquad \|\pi V_0\|_2\le 3\sqrt B/L .       \tag{3}
\]
For example take the difference of two points in a square of
larger area with the same image in the quotient torus.
For the fixed basis \(\max(|x|,|y|)\ll_{E_1,E_2,W}\sqrt B\);
in particular \(x\ne0\) for all large \(B\) by the congruence.
Choose \(z\equiv sx\bmod B\) and put
\[
      a=V_0\cdot W/\|W\|_2^2,\qquad \theta=(z+K a)/B,\qquad
                         N=L^3\sqrt B .
\]

For any integer \(b>0\) and \(1\le G\le N\) prime to \(3np\),
take \(j\equiv bGz\bmod B\) minimizing \(|j+bG K a|\).
Then
\[
 V=bG K V_0+j W,\qquad
 \|V\|_2\le 3bG K\sqrt B/L+L^2 B\|bG\theta\|_{\mathbb R/\mathbb Z}. \tag{4}
\]
This vector is proportional to \(J(U)\bmod B\), and to
\(J(A)\bmod G\).

## Retaining the full modulus in the phase

For any admissible \(Z\) at \(BG\), \(3 V\cdot(DZ-A)\) is
divisible by \(G^2\) by the expansion at \(A\). At the pole
we have \(B^2\mid3V\cdot(Z-U)\) locally by Taylor expansion
and the gradient congruence. After multiplying by \(D\) this
retains the full modulus **\(DB^2\)**. Since
\(W\cdot(DU-A)=0\),
\[
 \frac{3V\cdot(DZ-A)}{G^2}
       \equiv b\gamma\overline G\bmod DB^2,\qquad
                 \gamma=3K V_0\cdot(DU-A)\in\mathbb Z_p .          \tag{5}
\]
In particular when estimating the fractional part, division by
\(DB^2\) cancels the variable denominator \(D\).

The local order satisfies \(v_p(\gamma)\le e/2+O_{\rm row}(1)\).
Indeed \((E_1+\beta E_2)\cdot(DU-A)\ne0\), since it is a nonzero
scalar multiple of \(J(U)\cdot(DU-A)\) by tangency, and the latter
is nonzero by the [no-line argument](Dec30SCritDensity.md#the-center-and-the-pole).
Use \(y\equiv\beta x\bmod B\) and the bound on \(|x|\).
For every fixed \(b\), the effective denominator of the left
phase below is therefore \(p^m\) with
\(3e/2-O_{\rm row,b}(1)\le m\le2e+d\).

If \(M(BG)\le C(BG)^{4/3}\), (4) and (5) give for all sufficiently
large \(B\)
\[
 \left\|\frac{b\gamma\overline G}{DB^2}\right\|_{\mathbb R/\mathbb Z}
 \le C_0\big(\|bG\theta\|_{\mathbb R/\mathbb Z}+bG/N\big)(N/G)^{2/3},
                                                                    \tag{6}
\]
with \(C_0\) depending only on \(n,C\). In fact use
\(\|Z-P\|_\infty\le(C+1)(BG)^{4/3}\) in the absolute value
bound from (5). The normalized contributions of the two terms
of (4) are \(3bK(G/N)^{1/3}\) and
\(\|bG\theta\|_{\mathbb R/\mathbb Z}(N/G)^{2/3}\), respectively.

## Uniformity of the counting constant

For each fixed row, the [inverse sum estimate](Dec30SCritDensity.md#an-elementary-inverse-sum)
applies to the left phase of (6) for every fixed \(b\) on intervals
in \([1,N]\) and uniformly against linear twists. The proof works
unchanged with \(m\le2e+d\) for fixed \(d\), since the progression
lengths are still \(\gg_{\rm row} p^{e/10}\). The little-oh
also holds uniformly over subintervals, by approximation with
a fixed fine grid and then refinement.

We claim that eventually at least \(c(n,C)N\) of these \(G\)
give failures, for a positive constant independent of the row.
Otherwise one can take a sequence of rows and sufficiently large
exponents on each so that the failure fractions tend to zero.
In making the \(i\)-th choice ensure \(N\to\infty\), (6) holds,
and the normalized inverse sums have absolute value below \(1/i\)
for \(1\le b\le i\), uniformly over subintervals and twists.
This is possible since otherwise a uniform eventual lower bound
would already hold. Pass to a subsequence with \(p\) fixed or
tending to infinity. In the latter case omission of multiples of
\(p\) costs a vanishing fraction, so the counts for the allowed
\(G\) use the fixed coprimality condition with \(3n\).

Apply the two alternatives of
[the single-pole proof](Dec30SCritDensity.md#the-two-real-phases)
to \(\theta\) on this sequence. If \(N\|b\theta\|_{\mathbb R/\mathbb Z}\)
is bounded on a subsequence for some fixed \(b\), use that \(b\)
and a sufficiently small fixed interval
\(G/N\in[c,2c]\). The right side of (6) is below \(1/6\).
Otherwise use \(b=1\) and a continuous nonnegative weight supported
on \(\|G\theta\|_{\mathbb R/\mathbb Z}\le\delta\) and positive near
zero, taking \(c\) and then \(\delta\) small. The weight has total
\(\gg N\) by geometric summation for the fixed coprimality
condition. In both cases the cosine of \(2\pi\) times the left
phase exceeds \(1/2\) at every successful modulus in the support,
contradicting the selected inverse sum bounds, using trigonometric
approximation of the weight. This proves the claim.

Taking \(X=L^3 B^{3/2}\) now gives the first inequality of (1),
since \(N/X^{1/3}=L^2\). For arbitrary large \(X\) use the
largest power \(B\) with \(L^3 B^{3/2}\le X\), for which
\(N/X^{1/3}\ge L^2/\sqrt p\). This proves the second inequality.
