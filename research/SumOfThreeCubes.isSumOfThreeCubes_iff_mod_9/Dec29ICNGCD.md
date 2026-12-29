# The common divisor on the Hesse sequence

Write \(\rho=(3+\sqrt5)/2\) and let
\[
 A_n=\mathbb Q[t,s,u]/(t^3+s^3-n-tsu).
\]
Take a fixed nonzero integer \(n\). On the integral points in question, \(ts\ne0\), \(L=\log|s|\to\infty\), and \(\log|t|=\rho L+O(1)\). The constant implicit in this last bound is fixed throughout. The [cubic exchanges](Dec29ICN.md) give such points with \(u=-3z\).

1. If \(P,Q\in\mathbb Z[t,s,u]\) have only finitely many geometric common zeros on this surface, then
   \[
     \log\gcd(P(t,s,u),Q(t,s,u))\ll_{P,Q,n} \sqrt{L}.
   \]
   The implicit constant also depends on the fixed bound for the logarithmic error. In particular, a common zero cannot occur for large \(L\).
2. For noncube \(n\), **any fixed rational function** in the three coordinates that assumes integer values at such points of unbounded \(L\) belongs to \(A_n\).
3. Suppose in addition three such rational functions produce integer triples of a fixed nonzero level \(m\) for unbounded \(L\). Either the triple is constant, or all outputs lie on one polynomial family over \(\mathbb Q\) of constant cube sum \(m\). In the nonconstant case the family contains an integral point. The result applies to every finite list of fixed rational recipes by passing to a subsequence.

Thus a rational correction of the near cancellation that succeeds unboundedly often must already be regular and have at most a one-dimensional image. The theorem leaves open changing the recipe as the input grows and does not preclude an isolated success.

The [effective estimate in Lean](Dec29ICNQuant.lean) starts with integer multiplication matrices acting on a common vector modulo the divisor. [A separate subpower bound](Dec29ICNSmall.lean) starts with a finite-dimensional quotient and a clearing condition, with no quantitative input about multiplication matrices. The construction of these data from the hypothesis on common zeros, the ring arguments and the classification of images are on paper.

## Growth of each regular function

Use \(u=(t^3+s^3-n)/(ts)\). This embeds \(A_n\) into the Laurent ring in \(t,s\), since the defining equation is primitive and linear in \(u\). Every nonzero Laurent polynomial has a unique term of maximal weight \(\rho i+j\), where \((i,j)\) is the exponent pair. Thus its absolute value on the specified points is comparable to \(\exp((\rho i+j)L)\) for this pair. In particular the points of any such sequence are Zariski dense. See [Track](Dec29ICNTrack.lean) and [Weight](Dec29ICNWeight.lean).

A nonconstant element of \(A_n\) has **positive** maximal weight. Let \(i,j\) be the separate minimum exponents in the support. For \(i<0\) the coefficient of \(t^i\) is divisible by \((s^3-n)^{-i}\) in the Laurent ring in \(s\). Indeed the term with \(t\)-exponent \(i=a+3l-k\) in \(t^a s^b u^k\), for nonnegative \(a,b,k\), has a factor \((s^3-n)^{k-l}\), with \(k-l\ge-i\). Since \(n\ne0\), its Laurent width after summing is at least \(-3i\) if this coefficient is nonzero. The same width inequality is vacuous for \(i\ge0\). Interchanging the variables gives two supported terms
\[
   (i,x),\quad (y,j),\qquad x\ge j-3i,\quad y\ge i-3j .
\]
If all weights were nonpositive these would give
\[
   j\le (3-\rho)i,\qquad \rho i\le(3\rho-1)j.
\]
Since \(3-\rho=1/\rho\) and \(3\rho-1=\rho^2\), we get \(i=\rho j\), hence \(i=j=0\), leaving only a constant. This argument works over every characteristic-zero extension of the coefficient field. It also shows all geometric units of \(A_n\) are constant, since weights add under multiplication.

## The short projection argument

Set \(V=A_n/(P,Q)\). By the assumption on geometric zeros this is a finite-dimensional \(\mathbb Q\)-algebra, say of dimension \(D\). In the zero ring the common divisor divides a fixed nonzero integer by clearing denominators in an expression for one. For any \(x\in\mathbb Z[t,s,u]\), its image in \(V\) satisfies a nonzero polynomial \(f\in\mathbb Z[X]\) of degree at most \(D\). After another clearing, every common divisor divides \(c f(x)\) on the points for a fixed nonzero integer \(c\) depending on \(x\). This is the input and conclusion of [Finite](Dec29ICNFinite.lean), with the finite-dimensional argument using the minimal polynomial.

For integers satisfying \(h a^3+b^3+d=abv\), put
\[
 c=bv-ha^2,\qquad v'=cv-hab^2 .
\]
We have \(ac=b^3+d\). The new row \((b,c,v',hd,hd^2)\) satisfies the same equation, with entries listed in the order \((a,b,v,h,d)\). Start at \((t,s,u,1,-n)\). For any fixed number \(j\) of steps the second entry \(b_j\) is an integral polynomial and
\[
   \log|b_j|=\rho^{-j}L+O_j(1)
\]
by induction. Take \(x=b_j\) in the projection argument. Then \(f(x)\ne0\) for sufficiently large \(L\), giving a bound \(D\rho^{-j}L+O_j(1)\) for the logarithm of the common divisor. This proves the bound \(o(L)\) by taking \(j\) large, and already suffices for the rational-function claim.

## A quantitative projection

Here \(D>0\). Choose a rational basis of \(V\) represented by integer polynomials \(e_i\) beginning with \(e_1=1\). For each \(x=t,s,u\), express \(x e_i\) in this basis modulo \((P,Q)\), including polynomial witnesses for membership in the ideal. Choose a positive integer \(k\) such that \(k^2\) clears all denominators in these expressions and \(|n|\le k^2\). Thus there are integer matrices \(M_x\) such that for every positive common divisor \(m\), with \(w=(e_i)\) evaluated modulo \(m\),
\[
      M_x w=k^2 x w\pmod m,\qquad w_1=1 .
\]
Take an integer \(B\) at least \(2D,k^2\) and the largest absolute entry of any of these matrices.

Say that an integer \(x\) has exponent \(p\ge1\) if
\[
   M w=k^p x w\pmod m,\qquad |M_{ij}|\le B^{p-1}
\]
for some integer matrix \(M\). If \(x,y\) have exponents \(p,q\), a product \(hxy\) can use any exponent \(r\ge p+q\) with \(|h|\le k^{r-p-q}\). The matrix \(k^{r-p-q}h M_x M_y\) has entries bounded by \(D B^{r-2}\), since \(k^2\le B\). Two such products at the same exponent may be subtracted, since \(2D\le B\). See [Scale](Dec29ICNScale.lean).

If \(a,b,v\) in a row have exponents \(p,q,r\), maintain
\[
  1\le p\le q\le r,\qquad r\le(\rho-1)q,
  \qquad |h|\le k^{r-q},\quad |d|\le k^q .
\]
These conditions start with \(p=q=r=2\). After the exchange they hold with
\[
   p'=q,\qquad q'=q+r,\qquad r'=q+2r.
\]
Indeed the two differences defining \(c,v'\) have the required margin because \(r-q\le q+r-2p\) and \(r-q\le q+2r-(p+2q)\). The inequality on \(r'\) follows from \(\rho^2=3\rho-1\). Thus \(q_j\le2\rho^j\) at every step. See [Box](Dec29ICNBox.lean).

Choose \(C\ge\max(2,\log B)\) so \(|\log|t|-\rho L|\le C-2\). As long as \(4C\rho^{2j}\le L\), the row at step \(j\) satisfies
\[
 \left|\log|a_j|-\rho\log|b_j|\right|\le C\rho^j-2,
 \qquad \left|\log|b_j|-L/\rho^j\right|\le C\rho^j .
\]
Indeed the second bound gives \(\log|b_j|\ge 3C\rho^j>q_j\log B\), hence \(|b_j|>|d_j|\) and \(|b_j|>1\). Writing \(A=\log|a_j|,\ T=\log|b_j|\), we have \(\log|c|=3T-A+\epsilon\) with \(|\epsilon|\le1\). Consequently the slope error at the next step is \(\rho(A-\rho T-\epsilon)\) and the second coordinate has logarithm \((3-\rho)T-(A-\rho T)+\epsilon\), proving the bounds inductively. See [Band](Dec29ICNBand.lean).

For \(L\ge4C\) take the largest \(j\) in this range. Then
\[
     q_j\log B < \log|b_j|\le37 C\sqrt L .
\]
For the matrix of \(b_j\), put \(x=k^{q_j}b_j\). The determinant of \(xI-M\) is nonzero since \(|x|>D B^{q_j-1}\), by considering a maximal coordinate in any nonzero kernel vector. This determinant is divisible by \(m\) by the adjugate identity and \(w_1=1\). The entries are at most \(2|b_j|^2\) in absolute value. Hence
\[
      \log m\le\log(D!)+D\left(1+74 C\sqrt{L}\right).
\]
See [Matrix](Dec29ICNMatrix.lean) and [Quant](Dec29ICNQuant.lean).

## Rational functions with integer values

If \(n\) is a noncube, \(t,s\) are prime elements of \(A_n\). For example, the quotient by \(t\) is \(\mathbb Q[s,u]/(s^3-n)\), a domain. Localizing at both elements gives a Laurent polynomial ring. By the localization criterion for unique factorization, \(A_n\) is a UFD. Write a rational function in lowest terms as \(P/Q\), clearing scalar denominators in \(P,Q\). These polynomials have finitely many common geometric zeros. Indeed in the two-dimensional UFD they have no common height-one prime, so the quotient is zero-dimensional or zero. If \(Q\) is nonconstant, it has positive weight \(v\), hence \(\log|Q|=vL+O(1)\). Integer values would require \(Q\mid P\), impossible for large \(L\) by either common divisor estimate. Thus \(Q\) is a nonzero constant. [Small](Dec29ICNSmall.lean) checks the final incompatibility with divisibility under the width and finite quotient assumptions.

## Three simultaneous outputs

Suppose \(f,g,h\) are the three rational functions. By the preceding argument they are regular, and \(f^3+g^3+h^3=m\) identically by density. In the Laurent ring put
\[
   J(f,g)=(t\partial_t f)(s\partial_s g)-(s\partial_s f)(t\partial_t g),\qquad
   W=\frac{fJ(g,h)+gJ(h,f)+hJ(f,g)}m .
\]
Differentiating the identity gives \(f^2 W=J(g,h)\), and cyclically. Choose \(f\) of largest weight \(v\) among the three, ignoring zero polynomials. If \(W\ne0\), the weight of \(J(g,h)\) is strictly less than \(2v\). Indeed logarithmic derivatives preserve exponents, and if \(g,h\) both have weight \(v\) their top monomials have the same exponent and so have zero bracket. Hence \(W\) has negative weight. The identical argument with opposite weight also gives negative weight, impossible. Thus all brackets vanish. In characteristic zero the three functions generate a field of transcendence degree at most one by the differential criterion.

If the triple is nonconstant, it defines a dominant map to its affine image curve, meaning the closure of its image. This curve is rational, since on the Laurent chart one can fix one variable to a suitable rational value to obtain a nonconstant one-variable map and apply Lüroth's theorem. The map from the surface factors through the normalization of the curve, since \(A_n\) is integrally closed. This normalization is an open subset of \(\mathbb P^1\) with at least one point omitted. If it omitted two distinct geometric points, their ratio of vanishing linear forms would be a nonconstant geometric unit whose pullback contradicts the weight argument. Thus a single point is omitted, necessarily rational. The normalization is \(\mathbb A^1\), proving the polynomial-family claim.
