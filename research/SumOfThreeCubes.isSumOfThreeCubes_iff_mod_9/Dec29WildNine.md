# A degree bound of 72 at levels of 3-adic valuation one

**Theorem.** Let \(x,y,z\in\mathbb Q[T]\) be a nonconstant triple such that
\(x^3+y^3+z^3\) has degree at most one. Suppose that at some rational
parameter all three coordinates are integral at three, with cube sum of
3-adic valuation one. Then
\[
                     \max(\deg x,\deg y,\deg z)\ \ge 72.
\]
The first critical weight at that parameter has reduced denominator
divisible by 27. In the linear case the critical weight is greater than
\(1/2\) in the normalization below.

This strengthens the [bound of 24](Dec26Wild.md). It applies both to
[polynomial covers](polynomial_residue_certificate.md) and to polynomial
curves on a single fixed level. It gives no height bound or obstruction
for isolated integer solutions. The theorem is proved here on paper.
The Lean results are listed at the end.

## The critical weight

Use the notation of the [previous proof](Dec26Wild.md). Move the rational
point to zero and scale the parameter to write
\[
 n=x^3+y^3+z^3=3(c+\epsilon T),\quad v_3(c)=0,\quad
 \epsilon\in\{0,1\}.
\]
Use the Gauss valuation \(v_\rho(f)=\min_i(v_3(f_i)+i\rho)\) and let \(r=a/b\)
be the least weight making all three coordinates integral, in lowest terms.
Their constant coefficients have a common nonzero residue \(\kappa\) by
reduction modulo nine. Write
\[
 U=x+y,\quad D=(x-y)/2,\quad C=z,\quad S=U+C .
\]
Choose \(x,y\) as in the previous proof. In particular for \(0<\rho<r\)
they are the unique pair of minimum valuation, with opposite initial forms.
The identities used below are
\[
\begin{aligned}
 4(c+\epsilon T)&=S^3/3+C^3-S^2C+SC^2+4UD^2,\\
 3(c+\epsilon T)&=S^3+3U(D^2-(C+S)^2/4).
 \tag{1}
\end{aligned}
\]

For \(\epsilon=1\) the previous argument gives \(r>0,\ 9\mid b\).
In fact \(r>1/2\). Equality is excluded by the denominator. If \(r<1/2\),
substitute \(T=\pi t\) with \(\pi^2=3\). Every nonconstant term of each
coordinate now has valuation at least \(1/2\). Both \(D,S\) vanish modulo
\(\pi\). The coefficient of \(\pi\) in the first line of (1), modulo
\(\pi^2\), gives \(t=H^3+H\) for \(H=\overline{S/\pi}\), impossible by
degree. In the constant case we may arrange \(r>1/2\) by rescaling the
parameter by a power of three. This shifts the critical weight by an integer.

## Pair sums and their common scalar

Put \(A=x+z,\ B=-y-z\). Each of \(A,B,U\) is a rational scalar times a
norm from \(\theta^3=n\), of an element \(g=g_0+g_1\theta+g_2\theta^2\)
with \(g_i\in\mathbb Q_3[T]\). Indeed \(3UAB=n-S^3\). For constant \(n\)
one can factor a monic divisor over the algebraic closure, grouping its
roots \(\alpha\) with multiplicity according to \(S(\alpha)\). The group
for \(S(\alpha)=\theta\) gives a monic polynomial defined over
\(\mathbb Q_3(\theta)\) whose norm is the divisor. Here \(v_3(n)=1\)
ensures that the three groups are conjugate.

For linear \(n\) this follows from the [norm factorization in the level
variable](Dec27IDWeights.md). Furthermore \(A\) and \(B\) can use
**the same scalar**. To check the permutation, use the variable \(n\)
itself, writing the coordinates as rational polynomials in \(n\). At
\(n=0\) the values are \(d,-d,0\) in some order, \(d\ne0\), by Fermat
for exponent three and the derivative of the equation. Let \(w=v_3(d)\).
At weight \(\lambda\) on \(n\), the minimum \(m_0\) of the coordinate
valuations is at most both \(w\) and \(\lambda-1-2w\), the latter by
differentiation at zero. Hence \(3m_0+1<\lambda\) away from
\(\lambda=3w+1\). At equality of weights, \(m_0=w\) would give a triple
integral at three after taking \(n=3^{3w+1}t\) and dividing the coordinates
by \(3^w\), with cube sum \(3t\). The reductions would sum to zero and
multiply to \(t\) by (1), impossible.

Thus the [strict inequality argument](polynomial_boundary_reduction.md)
keeps the same opposite pair for all \(\lambda\). Weight one on \(n\)
equals weight zero on \(T\), since \(n/3=c+T\) is an integral translation.
The opposite pair at this weight persists locally. So the values at \(n=0\)
are \(x=d,\ y=-d,\ z=0\) in our order. In particular \(A=B=d\) there.
Writing the norm factors as polynomials in \(\theta\) and normalizing
both to have constant coefficient one gives
\[
                           A=d\,N(g),\qquad B=d\,N(h).
\]

## Projecting to degrees divisible by three

Write \(f^\flat(V)=\sum f_{3j}V^j\), so \(f^\flat(T^3)\) retains only
these degrees. Say that the discarded terms have weight at least \(L\)
if \(v_\rho(f-f^\flat(T^3))\ge L\). For \(\rho>0\) put
\(\delta=\min(1,\rho)\). For any scalar multiple \(f\) of one of the
norms above, the discarded terms have weight at least
\(v_\rho(f)+\delta\), with \(\delta=1\) allowed for constant \(n\).

In fact, for \(M=\min_j(v_\rho(g_j)+j/3)\), the norm
\[
             N(g)=g_0^3+n g_1^3+n^2g_2^3-3n g_0g_1g_2
\]
has valuation \(3M\). All mixed terms, including those inside the cubes,
have weight at least \(3M+1\). Replacing \(n\) by \(3c\) in the pure
terms costs at least \(\rho\) in weight above \(3M\). The remaining terms
are scalar multiples of \(T^{3i}\). At a given \(i\), the three possible
ordinary coefficient valuations are distinct modulo three, so there is
no cancellation of the minimum. This proves the claim.

There is a useful refinement at any weight where \(A,B\) both have
valuation \(m\). The discarded terms of \(A-B\) have weight at least
\[
                   \min(m+1,\ v_\rho(A-B)+\delta).                  \tag{2}
\]
For constant \(n\) this is immediate. In the linear case,
\(A-B-dN(g-h)\) has weight at least \(m+1\) by the norm difference
identity. Indeed every correction term has a factor of three and the
same weighted degree, with \(g_j,h_j\) of weight at least
\((m-v_3(d)-j)/3\). Apply the projection bound to \(d N(g-h)\),
whose weight is at least \(\min(m+1,v_\rho(A-B))\). This also works if
\(g=h\).

At \(r\) all the pair sums are units because their constant coefficients
are units. Thus every discarded term of \(C,D,U,S\) has weight **greater**
than \(1/2\), by linear combination. Consequently for the projected
polynomials the first line of (1) still holds through weight \(1/2\),
with the constant left side \(4c\), at weight \(3r\) on \(V\). For
\(S^3/3\) this uses \(v_r(S)=1/3\). The pure cube of the discarded part
has weight greater than \(3/2\) before division, and all mixed terms
have a factor of three.

## The stronger denominator

Use \(\pi^b=3,\ T=\pi^a t\). Write \(e,d_0,s\) for the reductions of
\(C,D,S/\pi^{b/3}\). The [critical-face calculation](Dec26Wild.md)
gives
\[
  e^3-e d_0^2+s^3=\bar c,\quad (e,d_0)=1,\qquad
  0<\deg s<\deg d_0,\quad \deg e<\deg d_0.
\]
All three polynomials are in \(\mathbb F_3[t^3]\). Write \(Y=t^3\) and
use the same letters for the polynomials in \(Y\). Coprimality and the
degree comparisons persist. Exponents of \(e,d_0\) are multiples of
\(b/3\), hence of three. Set \(\ell=b/3\).

Work in \(\mathbb F_3[\pi,Y]\) modulo \(\pi^{\ell+1}\). Use the
projected polynomials at \(V=\pi^{3a}Y\), writing \(E=-U^\flat\),
\(D_1=D^\flat\), \(L=S^\flat/\pi^\ell\) at this argument. Their
reductions modulo \(\pi\) are \(e,d_0,s\). Since \(C=S-U\), (1) gives
\[
        L^3+E^3+\pi^\ell L E^2-E D_1^2\equiv\bar c
                                      \pmod{\pi^{\ell+1}}.          \tag{3}
\]
Differentiate in \(Y\). The derivative of \(E D_1^2\) is divisible by
\(D_1\). Removing \(\pi^\ell\) and reducing therefore gives
\(d_0\mid s'e^2\), using \(e'=0\). This removal is valid since \(D_1\)
is nonzero modulo \(\pi\). Coprimality and degree imply \(s'=0\).
Thus any active exponent \(i\) of \(s\) in \(Y\) satisfies
\(3\mid i,\ 3ai\equiv\ell\bmod 3\ell\). Since already \(3\mid\ell\),
this proves \(9\mid\ell\), or \(27\mid b\).

## Transferring the next break

Suppose the original degrees are at most 71. The projected degrees are at
most 23. At weight \(R=3r\) on \(V\) the reduced denominator is divisible
by nine. We can now use the small-shape and next-coefficient calculations
of the [earlier proof](Dec26Wild.md#two-small-shapes) for the projected
polynomials. To make precise why this transfer works, the following are
all the inputs to those calculations.

* The reductions satisfy the same face equation with the same degree
  comparisons. The exponents of \(e,d_0\) are multiples of the reduced
  denominator of \(R\). The exponents of \(s\) have weight congruent to
  \(1/3\) modulo one. The initial shapes are therefore
  \(d_0=\lambda Y^{9h},\ e=\kappa,\ s=\kappa Y^{6h}\)
  with \(h=1,2\), \(\lambda=\pm1\).
* Write \(R=A_0/(9h)\) without requiring lowest terms, and now take
  \(\pi^{9h}=3,\ V=\pi^{A_0}Y\). The exponents have precisely the same
  congruences as before, \(A_0\equiv2\bmod3\), and the projected
  identity holds through order \(4h\), since \(4/9<1/2\).
  This includes the derivative in \(Y\), taken after passing to the
  truncated polynomial ring. Its left side is zero. In particular the
  coefficient and derivative comparisons in the old proof at orders
  \(3h,4h\) apply unchanged. They force \(A_0\equiv5\bmod9\) and a term
  of \(D^\flat\) in degree \(11h\) of weight \(1/9\) with initial
  coefficient \(-\lambda\).
* Hence the first tie in \(D^\flat\) below \(R\) is at some \(R_*\)
  with \(R_*\ge R-1/(18h)\). In original weights
  \(\rho=R_*/3\ge 1/2\), since \(2A_0>27h\) in integers.
  For every weight between \(\rho\) and \(r\), the minimum below \(r\)
  is attained by \(D\) and by both \(A,B\), with \(U,C\) strictly higher.
  Thus \(D\) has exactly the leading terms of its projection throughout
  that interval, by the single-norm estimate applied to \(A,B\).
  This also holds at \(r\).

For clarity the [tie enumeration](Dec26Wild.md#the-next-change-of-weight)
gives the following complete table. Here \(q\) is the reduced denominator
of \(R_*\), \(m=v_\rho(D)=-j/q\), and \(D_*\) is the initial polynomial
of the projection at \(R_*\), in the new residue variable \(W\).
All displayed \(\mu\) are nonzero.

| \(h\) | \(q\) | \(j\) | \(D_*\) |
|---|---|---|---|
|1|11|1|\(W^9(\lambda+\mu W^{11})\)|
|1|13|2|\(W^9(\lambda+\mu W^{13})\)|
|1|2|1|\(W^9(\lambda-\lambda W^2+\cdots)\)|
|2|4|2|\(\lambda W^{18}(1-W^4)\)|

It remains to verify the lifting step, since the original coordinates
can have exponents outside the projection. Write \(u=v_\rho(U)\),
\(s_0=v_\rho(S)\). The second line of (1) gives
\[
              -1/2\le m<u\le0,\qquad 3s_0=1+u+2m .
\]
Indeed \(U\) has a unit constant term and \(v_\rho(C+S)>m\).
In particular \(u\le s_0<u+1/3\). Since \(A-B=2S-U\), (2) and the
bound for \(U\) show that the discarded terms of \(S\) have weight
at least
\[
                     \min(m+1,u+\delta)>s_0.
\]
Thus both \(u,s_0\) lie in \((1/q)\mathbb Z\). As in the old tie table,
\(3q s_0=q+qu-2j\) forces \(u=0\). For \(j=2\) the only alternative
\(qu=-1\) would require \(3\mid q-5\) at \(q=13,4\).
Now the discarded terms of \(S,U\) have weight at least \(1/2\), and
those of \(D\) have weight at least \(m+\delta\ge0\).

The leading polynomials of the projections satisfy
\(S_*^3+U_*D_*^2=0\). In every row \(D_*\) has a nonzero root of
multiplicity prime to three over the algebraic closure of the residue
field. In row three the factor with nonzero constant and quadratic
terms cannot be a cube. In the other rows the nonzero roots are simple.
Both \(S_*,U_*\) vanish at the chosen root.

Lift the root in an unramified extension with a \(q\)-th root of three
adjoined, so the value group is \((1/q)\mathbb Z\). For \(j=1\) any
lift suffices. For \(j=2\) use Hensel's lemma to lift to a root of the
normalized \(D^\flat\). Scaling back gives an element \(V\) of valuation
\(R_*\) in this field. Take **any** \(T\) with \(T^3=V\), allowing a
further field extension. By the discarded-term bounds,
\[
               v(D(T))\ge0,\qquad v(S(T)),v(U(T)),v(C(T))>0 .
\]
The second line of (1) forces \(v(S(T))=1/3\). But
\(v(S(T)-S^\flat(V))\ge1/2\), so \(v(S^\flat(V))=1/3\) in the
original field, where \(3\nmid q\). This contradiction proves the
degree bound.

## Lean scope

* [Weight one half and cancellation of a uniformizer](Dec29WildNineJet.lean)
* [Derivative of the truncated equation](Dec29WildNineCompress.lean)
  and [norm terms and descent in characteristic three](Dec29WildNineNorm.lean)
* [The factor of 27 from an uncompressed congruence](Dec29WildNineFace.lean)
* [Norm identities, projection inequalities and degree arithmetic](Dec29WildNineShift.lean)
  and the [earlier shape and tie calculations](Dec26WildSmall.lean)

The norm factorization, Gauss valuations, passage to truncated
polynomials, extraction of the higher coefficients and the lifting of
roots remain written arguments. The files do not assert a Lean proof
of the degree theorem or of the general three-cubes conjecture.
