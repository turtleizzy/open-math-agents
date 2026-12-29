# A sharp lower bound from one planar exponent

Keep the centered-row notation of [the improved threshold](Dec29ICNCenter.md).
In particular \(n\) is a noncube, the center is in lowest terms, and
\(p\) divides its denominator. Suppose the height exponent is
\(1+\eta_0\) with \(\eta_0<2/5\). That note produces slopes \(r,s\in\mathbb Z_p\)
and the forbidden configuration (2), for any
\(\max(0.385,\eta_0)<\eta<2/5\). Only the steps before the exponent
choices there are needed. They apply since \(1-\eta>1/2\).

**Theorem.** Let \(B=p^h\) and let \(\lambda_h\) be the minimum of
\[
       \Lambda_h=\{(x,y)\in\mathbb Z^2:y\equiv rx\bmod B\}.
\]
If \(\lambda_h\gg B^a\) for some \(a>2\eta/(2-\eta)\), this row
cannot exist. In particular if \(\lambda_h=B^{1/2+o(1)}\), every such row has
\[
        \limsup_{q\to\infty}\frac{\log(1+\|T(q)\|)}{\log q}\ge 7/5 .
\]
This uses no assumption on the second slope \(s\). In the last assertion
it suffices to have a denominator prime at which the projection of the
local gradient has the indicated minimum growth. The same conclusion
holds for an irrational algebraic \(r\) by the \(p\)-adic Roth theorem.
Indeed for primitive pairs the inequality \(|y-rx|_p\le B^{-1}\)
forces \(\|(x,y)\|\gg_\epsilon B^{1/(2+\epsilon)}\), and division by
the common factor gives the same bound for all pairs.

One application is to the local data of
[the all-moduli construction](Dec29Seven.md). There the first slope
\(t\) has the minimum property almost surely. The coordinates used here
and there for projection are two rational linear coordinate systems on
the quotient by the gradient of the center. The minimum property is
unchanged under such a coordinate change, as shown below. Thus this gives
another proof of the [almost-sure lower bound](Dec29SevenLower.md) with a
weaker hypothesis on the local data.

## Bounded changes of basis

Use Euclidean lengths in this paragraph. Choose \(v_h\) shortest and
extend it to a basis \(v_h,w_h\) of \(\Lambda_h\), reducing \(w_h\)
so its projection along \(v_h\) has length at most \(\|v_h\|/2\).
The determinant has absolute value \(B\). Thus
\(\|w_h\|\ll B/\lambda_h\) since \(\lambda_h\ll\sqrt B\).
Write \(U_h=(v_h,w_h)\) with the vectors as columns. There is an
integer matrix \(M_h=U_h^{-1}U_{h+1}\) since the lattices are nested.

The entries of \(M_h\) are bounded just in terms of \(p\).
Indeed \(\lambda_{h+1}\le p\lambda_h\). If the shortest vectors
are independent, their determinant has absolute value at least \(B\),
so \(\lambda_h\gg_p\sqrt B\). Both bases then have size
\(O_p(\sqrt B)\) and the result follows by the inverse formula.
Otherwise \(v_{h+1}=b v_h,\ w_{h+1}=u v_h+c w_h\) with
\(|bc|=p\). Taking projections along \(v_h\) shows
\(|u|\le(|b|+|c|)/2\).

We also have \(\lambda_h\asymp_p\sqrt B\) infinitely often. Otherwise
the same determinant argument gives eventual dependence of consecutive
shortest vectors, contradicting irrationality of \(r\) as in the
[balanced powers argument](Dec29ICNCenter.md).

## Scalar labels

Decreasing \(a\) a little, assume \(a<1/2\). Define
\[
 L=(a-\eta)/\eta,\qquad \alpha=\eta-(1-\eta)L,\qquad H=1-L .
\]
The hypothesis \(a>2\eta/(2-\eta)\) gives \(\alpha<L\).
We also have \(0<\alpha<L<1/2\) and
\[
                 1-a+L=1-\alpha=(1+L)(1-\eta).
\]
For any fixed integer \(J\), and every nonzero
\(z\in\mathbb Z^2\) with \(\|z\|\le J\), set
\((x,y)=U_h z\). Its size is \(O_J(B^{1-a})\), so \(x\ne0\) for
large \(h\). Exactly as in the Dirichlet and shift argument of
[the improved threshold](Dec29ICNCenter.md), we obtain a label
\[
             G>0,\quad G\ll B^\alpha,\quad |k|\ll B^H,
             \qquad k\equiv G s x\bmod B .                   \tag{1}
\]
Indeed with \(K=\lfloor B^L\rfloor\), a Dirichlet denominator
\(d\ge B^\alpha\) gives a shifted multiplier \(g\asymp B^L\)
and both the scalar and \(g\|(x,y)\|\) are \(O(B^{1-\alpha})\).
This is forbidden. Otherwise \(G=Ed\) and the original residual give (1).
All implied constants can depend on \(J\). For any given \(x\),
\(k/G\) is unique under these bounds. The cross product of two labels
is divisible by \(B\) and is \(O(B^{H+\alpha})=o(B)\).

## One rational function across all powers

Choose an integer \(d\ge1\) so large that
\[
                   (d+2)\alpha<(d+1)L .
\]
Fix \(J\) large enough to cover \(z=(1,j)\) for \(0\le j\le4d+3\)
and all \(M_h(1,j)\) for \(0\le j\le2d+1\). This is possible by
bounded changes of basis. Form a matrix with one row per label at \(h\),
consisting of all degree \(d+1\) monomials in \(z\) multiplied by \(G\),
followed by all degree \(d\) monomials in \(z\) multiplied by \(k\).
Every maximal square minor is divisible by \(B^{d+1}\). Indeed \(x\)
is an integer linear form in \(z\), so subtract suitable first-block
columns from the last \(d+1\) columns using (1). The minors are
\(O_J(B^{(d+2)\alpha+(d+1)H})=o(B^{d+1})\), so all vanish.
This is the [block determinant argument](Dec29ICNGraphMatrix.lean)
applied to [homogeneous powers](Dec29ICNGraphPowers.lean).

Consequently there are homogeneous rational forms \(P_h,Q_h\) of
degrees \(d+1,d\), respectively, satisfying
\[
            G P_h(U_h z)=k Q_h(U_h z)                       \tag{2}
\]
at every label, with \(Q_h\) nonzero. Here we have already changed
variables via \(U_h^{-1}\) to the physical coordinates. If the second
form vanished identically, the first would vanish on more than \(d+1\)
directions, contradicting a nonzero kernel vector.

For \(z=(1,j)\), \(0\le j\le 2d+1\), (2) at \(h+1\) and (2) at \(h\)
with \(M_h z\) use the same physical vector. By uniqueness, the two
ratios of scalar labels agree, as reduction modulo \(B\) is valid for
both and \(p\) is fixed. Thus
\[
                P_h Q_{h+1}=P_{h+1}Q_h.
\]
Indeed their difference vanishes on \(2d+2\) directions, more than
its degree. The [finite transfer lemma](Dec29ICNGraphStable.lean)
applies after dehomogenization in these coordinates and clearing
denominators. We obtain a single rational function \(P/Q\) independent
of \(h\) for all large \(h\). If it is nonzero, choose coprime integral
homogeneous forms of degrees \(e+1,e\) for its numerator and denominator.
For zero take \(P=0,Q=1,e=0\).

## The denominator must be constant

Take the infinitely many balanced \(h\). Among \(0\le j\le4d+3\)
at most \(d\) indices have \(Q_h(U_h(1,j))=0\). At least half of all
indices have the first coordinate of \(U_h(1,j)\) prime to \(p\), since
the lattice contains a vector with first coordinate 1. So at least \(d+2\)
indices satisfy both nonvanishing and this unit condition. Each physical
vector \(v=U_h(1,j)\) so obtained is primitive, since its common divisor
divides \(\det U_h\). We have \(Q(v)\ne0\) and \(G P(v)=k Q(v)\).

For primitive pairs, \(\gcd(P(v),Q(v))\) divides a fixed nonzero integer.
For instance, apply polynomial Bézout after dehomogenizing in each of
the two coordinates and clear denominators, giving fixed integer
multiples of powers of the two coordinates in the ideal \((P,Q)\).
Hence \(|Q(v)|\ll G\ll B^\alpha\) for all these indices.
By interpolation at \(e+1\) of them, all coefficients of \(Q\circ U_h\)
are \(O_d(B^\alpha)\), with a fixed constant since the indices are bounded.
But \(U_h^{-1}=O_p(B^{-1/2})\) in these bases. Substituting it back
bounds the coefficients of the fixed nonzero \(Q\) by
\(O(B^{\alpha-e/2})\), impossible for \(e\ge1\).

Now \(Q\) is constant, say positive, and \(P\) linear or zero.
For the same physical vectors with first coordinate \(x\) prime to \(p\),
(1) and \(G P(v)=kQ\) give
\[
                   G x(P(1,r)-s Q)\equiv0\bmod B .
\]
Since \(G\ll B^\alpha\) with \(\alpha<1\), we get \(P(1,r)=sQ\).
Taking \(g=1,\ G=Q,\ k=P(v)\) in the forbidden configuration (2)
of [the improved threshold](Dec29ICNCenter.md) now gives a contradiction,
since these vectors have size \(O(\sqrt B)\).

## Changing projection coordinates

If \((1,t)\) and \((1,r)\) describe the same projected line in two
rational coordinate systems, fix an integral invertible-over-\(\mathbb Q\)
matrix \(C\) with \(C(1,r)=c(1,t)\), \(c\ne0\). Since \(r,t\) are
integral at \(p\), we have \(c\in\mathbb Z_p\). Thus \(C\) sends the
lattice for \(r\) at each power into that for \(t\) with a bounded
increase of size. Interchanging the slopes gives comparability. The
[all-moduli construction](Dec29Seven.md) and the present projection use
two rational pairs of independent forms annihilating \(J(A)\), so this
argument applies directly.

The three linked ICN Lean modules prove the arbitrary-size determinant
and minor estimates, their use for the homogeneous monomials, and the
uniqueness and consecutive polynomial transfer. The lattice, asymptotic
and fixed-denominator arguments are on paper.
