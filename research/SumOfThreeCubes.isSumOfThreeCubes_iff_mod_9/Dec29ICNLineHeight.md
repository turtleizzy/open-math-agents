# Polynomial height for every integral image of the split-line map

Let \(F(x,y,z)=x^3+y^3+z^3\), and let
\[
             G(x,y,z)=2x^3+2y^3-3xy(x+y)+z^3 .
\]
On the affine surface \(G=n\), write
\[
   s=x+y,\qquad d=x-y,\qquad L=\frac{3xys}{F(x,y,z)},\qquad
   (a,b,c)=(s-Lx,\ s-Ly,\ (1-L)z).                                \tag{1}
\]
This is a dominant rational map of degree six to \(F=n\).
It is one mark of the [split-line construction](Dec29ICNLine.md).
The other marks use the same map with relabeled inputs.

**Theorem.** There are absolute constants \(C,K>0\) such that
for every noncube integer \(n\), every rational input with
\(G=n,\ F\ne0\) whose image in (1) is integral satisfies
\[
               \max(|a|,|b|,|c|)\le C |n|^K .
\]
The ordinary rational heights of \(x,y,z,L\) satisfy such a bound
as well. In particular, each fixed noncube level has only finitely
many integral images from *all rational inputs*. The proof gives
no numerical bound for the last image.

The theorem does not bound arbitrary triples at \(F=n\). In
particular it does not decide whether there is an integral triple
on every admissible level. The input being rational, as opposed
to integral on a chosen parameter chart, matters for applying the
result to the previous construction.

The proof is on paper, with Lean checks of the normal form,
the inverse equation, denominator restrictions, and the weighted
order estimate. The main input is Schmidt's Subspace Theorem, in
its usual form for integer vectors and algebraic linear forms at
the real place. One can take the archimedean case of
[Evertse, Theorem 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf#page=1),
as in the [earlier local argument](Dec29ICNAlgebraic.md).
We use that for a basis of real algebraic linear forms, integer
vectors with product of absolute values \(<\|X\|^{-\epsilon}\)
are contained in finitely many proper rational subspaces.
The same conclusion for nonprimitive vectors follows immediately
by dividing out the common factor.

## Identities and the degree

From (1), direct expansion gives
\[
\begin{aligned}
 F(a,b,c)&=G(x,y,z)=n,& 4n&=-s^3+9sd^2+4z^3,\\
 3F(x,y,z)&=n+s^3+2z^3,&
 L(n+s^3+2z^3)&=2s^3+z^3-n,\\
 (2L-1)z^3&=(2-L)s^3-n(1+L),&
 3(2L-1)s d^2&=(2L-3)s^3+4nL .
\end{aligned}                                                       \tag{2}
\]
The split coordinates of [the line](Dec29ICNLine.md) are
\(A=s,\ B=x-2y,\ C=-z,\ H=1\). Thus \(AB(A+B)=C^3+n\).
For \(J=A\) the old denominator is \(-9F(x,y,z)\), and its
three numerators are this same multiple of \(a,b,c\).
Every affine rational split input is obtained since
\(x=(2A+B)/3,\ y=(A-B)/3\).
[Lean identities](Dec29ICNLineLift.lean)

To invert (1), let \(T\) be a candidate for \(L\). For
\(T\notin\{0,1,2\}\) use
\(s=(a+b)/(2-T),\ d=(b-a)/T,\ z=c/(1-T)\). Put
\[
 P(T)=(2T-1)(2-T)^2c^3-(1-T)^3(a+b)^3+n(1+T)(2-T)^2(1-T)^3 .
\]
After substitution of \(a=s-Tx,\ b=s-Ty,\ c=(1-T)z,\ n=F(a,b,c)\),
it is exactly
\[
             T^2(2-T)^3(1-T)^3(TF(x,y,z)-3xys).
\]
Thus every such root gives a preimage unless \(F(x,y,z)=0\).
This exception with \(a+b\ne0\) forces \(xy=0\), hence
\(s^3=n,\ z^3=-n\) by the level identity, even over the
algebraic closure. It requires \((a+b,c)\) to lie on one of
finitely many lines. The values \(0,1,2\) are also avoided
generically since the corresponding polynomial values are
\(3(a+b)(a-b)^2,\ c^3,\ (a+b)^3\).
The leading coefficient is \(-n\), and at \((a,b,c)=(1,2,3)\)
the sextic is separable by the
[Lean Bézout identity](Dec29ICNLineInverse.lean).
Over the algebraic closure this example scales to every nonzero
level. Thus the general geometric fiber has six distinct points.

## Why two independent pole parameters occur

Suppose the image is integral. The following restrictions are proved
in [Lean](Dec29ICNLineIntegral.lean):
\[
  2s,\ z,\ Ld\in\mathbf Z,\qquad q^3\mid 8n,\qquad
                  2s\mid32n\,r^3,\qquad L=r/q\text{ reduced}.    \tag{3}
\]
For explanation, \(a+b=(2-L)s,\ c=(1-L)z,\ b-a=Ld\).
If \(z\) has a pole at \(p\), then \(L\equiv1\bmod p\), so
\(s\) is integral and \(2L-1\) a unit, contradicting (2).
If \(s\) has a pole then \(L\equiv2\bmod p\). For odd \(p\)
this makes \(d\) integral, and the equation for \(4n\) in (2)
is monic up to sign in \(s\), a contradiction. At two a pole of
order at least two would force \(L\equiv2\bmod4\), hence
\(v_2(d)\ge-1\), and then \(s^3\) has uniquely lowest valuation
in that same equation. Thus \(2s\) is integral. Now \(2Lx,2Ly,2Lz\)
are integers, giving \(q^3\mid 8n\) by homogeneity of \(G\).
Finally multiply the last equation of (2) by \(L^2\) and clear
denominators to get
\[
  32nr^3=2s\bigl(12q^2(2r-q)(Ld)^2-(2r-3q)r^2(2s)^2\bigr).
\]

Assume that no polynomial bound holds. Since \(n\) is a noncube,
\(s=0\) is impossible by (1), and \(2L=1\) would give \(s^3=n\)
by (2). The equation for \(z^3\) bounds it in terms of
\(O((1+q)(|s|^3+|n|))\). Then \(L\) is bounded polynomially in
\(|s|+|n|\) by (2), since \(n+s^3+2z^3\) is a nonzero multiple
of \(1/8\). This also bounds \(d\) via the equation for \(4n\).
When \(L\ne0\), the denominator of \(d\) divides \(|r|\), and
when \(L=0\), either \(x=0\) or \(y=0\). Thus it suffices to bound
\(|s|\). Passing to a sequence, we may assume
\[
                  H=|s|\longrightarrow\infty,\qquad |n|=H^{o(1)}.
\]
Take \(n\) constant or pairwise distinct. The case \(L=0\)
cannot persist. It gives \(2s^3+z^3=n\), and
\(z/s\) would approximate \(-\sqrt[3]2\) with error
\(H^{-3+o(1)}\) and denominator \(O(H)\), contrary to Roth's
theorem, or the two-variable Subspace Theorem. Therefore (3)
and (2) give, on a further subsequence,
\[
                  |L|=H^{t+o(1)},\qquad \tfrac13\le t\le3.        \tag{4}
\]

## The monomial and Taylor estimates

We will use the Subspace Theorem twice. In the variable-level case
the method for keeping the forms fixed is the following.
Start with \(M\) rational functions \(f_i\), independent over
\(\mathbf Q(n)\) as functions with indeterminate \(n\).
Assume their values, on the sequence in question, have at most
polynomial growth in \(H\) and a common denominator \(H^{o(1)}\).
In place of the \(M\) coordinates, take the \(MT\) coordinates
\[
                n^h f_i,\qquad 0\le h<T,
\]
for an arbitrarily large but fixed integer \(T\). Clear the common
denominator throughout. This costs a factor \(H^{o(1)}\) in every
archimedean bound.

Suppose after removing a common scale of absolute value
\(H^{P+o(1)}\) the functions have expansions with terms ordered
by weights \(w_0\le w_1\le\cdots\), all nonnegative. We will only
use the first \(M\) terms. Each coefficient here is in
\(\overline{\mathbf Q}(n)\) with real algebraic constants,
and each term contributes at most \(H^{-w_k+o(1)}\).
Assume also that the tail beginning at each such term has this
bound. For the constant-level case, regard coefficients simply as
real algebraic numbers with that \(n\) fixed.

For variable levels, making the first \(k\) coefficients vanish
identically as rational functions of \(n\) costs at most \(k(T+B)\)
linear conditions with real algebraic coefficients for some fixed
\(B\) independent of \(T\). Indeed clear the finitely many
coefficient denominators and compare polynomial coefficients in
\(n\). We can choose \(T-MB\) independent linear forms for each
\(k=0,\ldots,M-1\), cancelling the first \(k\) coefficients,
all independent together. Choose in descending \(k\), since the
space available has dimension at least \(MT-k(T+B)\), which
is at least \((M-k)(T-MB)\). Complete the resulting forms to a
basis with forms making no cancellations. The mean weight gained
is at least
\[
                 (1-MB/T)\frac1M\sum_{k=0}^{M-1} w_k.
\]
For a fixed level take \(T=1,\ B=0\), using the same argument
with coefficients evaluated at that level.
Thus if the mean of the \(M\) weights strictly exceeds \(P\),
there is a basis of fixed real algebraic linear forms whose product
is \(O(H^{-\eta})\) for some \(\eta>0\), choosing \(T\) large
enough. With our polynomial coordinate bounds, this suffices for
the Subspace Theorem. Its conclusion gives a nontrivial fixed
rational linear relation on an infinite subsequence.

## First application of the Subspace Theorem

Use the following rational monomials, together with each of their
products by \(Ld\):
\[
 s^i z^j L^k,\qquad i+j\le24,\quad 0\le k\le24,\qquad
                       j\le2 \text{ if } k>0.
\]
There are \(M=2(\binom{26}2+24\cdot 3\cdot24)=4106\).
Their ordinary values have polynomial growth with common
denominator dividing \(2^{24}q^{24}=H^{o(1)}\) by (3).
Write \(K=\mathbf Q\) for constant level and \(K=\mathbf Q(n)\)
for varying level. As functions of independent \(s,z\) and the
chosen square root \(d\), these monomials are independent over
\(K\). Indeed the denominator \(n+s^3+2z^3\) and numerator
\(2s^3+z^3-n\) for \(L\) in (2) are coprime as polynomials in
\(s,z\), since linear combinations give multiples of
\(s^3-n,\ z^3+n\). Clearing a dependence and reducing modulo
the denominator forces the coefficient of the highest positive
power of \(L\) to vanish, since it has \(z\)-degree at most two.
Repeat, and note that
\[
                  d^2=\frac{4n+s^3-4z^3}{9s}
\]
has \(s\)-valuation \(-1\) in \(K(s,z)\), so adjoining \(d\)
is genuinely quadratic.

Set \(u=1/s,\ v=1/L\). By (2) the two ratios
\[
   (z/s)^3=\frac{2v-1-n(1+v)u^3}{2-v},\qquad
   (d/s)^2=\frac{2-3v+4nu^3}{3(2-v)}
\]
have analytic real cube and square roots near
\((nu^3,v)=(0,0)\), with real algebraic Taylor coefficients.
Fix the sign of \(d/s\) on a subsequence. Multiplying all the
coordinates by \(u^{25}v^{25}\) gives products of nonnegative
powers of \(u,v\) and these analytic functions, so our common
scale exponent is \(P=25(1+t)\). Order the pairs of nonnegative
integers \((i,j)\) by the weights \(i+tj\), breaking ties
arbitrarily, and denote the resulting weights by \(w_k\)
starting with \(k=0\). These count all potential terms \(u^i v^j\),
including those with zero coefficient. Each coefficient is a
polynomial in \(n\) with algebraic constants. The expansion after
removing the first \(k\) terms is \(O(H^{-w_k+o(1)})\).
Indeed truncate at fixed total degree \(>4 w_k+100\) in
\(u,v,nu^3\), use absolute convergence locally and the bound
\(H^{-1/3+o(1)}\) on all three variables for the remainder,
and bound the remaining finite sum term by term.

For clarity, let \(m=\lfloor w_k\rfloor+1,\ r=\lfloor w_k/t\rfloor+1\).
The first \(k+1\) pairs in the rectangle
\([0,m]\times[0,r]\) are disjoint from their images under central
reflection, since \(m+tr>2w_k\). Thus
\[
  2t(k+1)\le t(m+1)(r+1)\le (w_k+2)(w_k+2t)\le(w_k+1+t)^2 .
\]
The inequality \(\sum_{j=1}^M \sqrt j\ge \frac23 M\sqrt M\)
now gives
\[
 \frac1M\sum_{k=0}^{M-1} w_k
          \ge\frac23\sqrt{2t\,4106}-1-t>25(1+t).
\]
For the last inequality use \((1+t)^2/t\le16/3\) from (4)
and \(4106>6\cdot26^2\). See the
[Lean reflection argument](Dec29ICNLineCount.lean)
and [mean weight estimate](Dec29ICNLineWeight.lean).

Our first application of the Subspace Theorem therefore gives
a nontrivial \(K\)-linear relation among the monomials on a
subsequence, with coefficients evaluated at each level. Taking
the quadratic norm to eliminate \(d\), substituting for \(L\),
and clearing denominators gives a nonzero polynomial relation
\[
                          P(n,s,z)=0.                              \tag{5}
\]
Nonvanishing as a polynomial follows from the independence just
proved. The substitutions only use denominators nonzero on the
sequence. In the following argument the symbol \(P\) denotes
a polynomial, rather than the common scale exponent above.

## Second application of the Subspace Theorem

Pass to a further subsequence and take \(P\) irreducible in
\(K[s,z]\), clearing coefficients in \(n\) when necessary. No
nonzero polynomial in \(K[s]\) can vanish on the sequence.
Indeed all nonzero coefficients, being rational functions of \(n\)
with rational constants, have magnitude \(H^{o(1)}\) and at
least \(H^{-o(1)}\) after finitely many levels are discarded.
The highest power of \(s\) must dominate. This same size estimate
for coefficients holds with fixed algebraic constants, by leading
term dominance as \(|n|\) tends to infinity in the variable-level
case. In particular \(P\) depends on \(z\).

Write \(D\) for its total degree in \(s,z\), and set
\[
       \alpha=-\sqrt[3]{1/2},\qquad V=z/s-\alpha
                         =O(H^{-1/3+o(1)}).
\]
For polynomials \(A,B\) over \(K(\alpha)\) write
\[
 u^D P(n,1/u,(\alpha+V)/u)=V^e A(n,V)+u B(n,u,V),
 \qquad A(n,0)\ne0.
\]
Here the part independent of \(u\) is nonzero because of the
choice of \(D\). The coefficient bounds and (5) imply \(e\ge1\).
Also \(e\le D/3\), since \(e\) is the multiplicity of a root
\(\alpha\) of degree three over \(K\) in the univariate
polynomial given by the top homogeneous part at \(s=1\).
For varying level, \(n\) here is indeterminate so this degree
is still three.

Fix a sufficiently large integer \(U>D\), and choose a subset of
the monomials \(s^i z^j,\ i+j\le U\) giving a basis of their
span modulo \(P\) over \(K\). Its size is
\[
            M'=\binom{U+2}2-\binom{U-D+2}2=DU+O_D(1),
\]
since the multiples of \(P\) in this degree range are exactly
its products by polynomials of degree at most \(U-D\).
Use this basis for a second application of the Subspace Theorem.
The common denominator divides \(2^U\), and multiplying by
\(u^U\) leaves polynomials in \(u,V\).

For each such polynomial, along the sequence and to any fixed
order \(R\), we have an expansion
\[
     \sum_{r<R,\ 0\le k<e} c_{rk}(n)\, u^r V^k
                             +O(H^{-R+o(1)})
\]
with coefficients in \(K(\alpha)\). To see this, take any rational
function over this field regular at \((u,V)=(0,0)\), and reduce
it modulo \(u\), then modulo \(V^e\). This writes it as
\[
          \sum_{k<e} c_k(n) V^k+u R_1+V^e R_2
\]
with \(R_1,R_2\) regular at the origin. On the sequence we have
\(V^e=-uB/A\), so the remainder is \(u\) times a regular rational
function. Iterating \(R\) times proves the claim. Each regular
function occurring here has value \(O(H^{o(1)})\), since a
denominator nonzero at the origin has constant term of magnitude
at least \(H^{-o(1)}\), whereas all other terms decay by a fixed
power of \(H\).

Use the weights \(r\), each repeated \(e\) times, bounding \(V^k\)
by a constant. Take \(R>M'\). The mean of the first \(M'\)
weights is at least \(M'/(2e)-1\), which exceeds the common
scale exponent \(U\) for \(U\) sufficiently large since \(D/e\ge3\).
Thus there is another nontrivial \(K\)-linear relation among
the chosen monomials on a subsequence. Its polynomial is nonzero
modulo \(P\) by the basis choice. Eliminating \(z\) by the
resultant therefore gives a nonzero polynomial of \(K[s]\)
vanishing on this subsequence, contradicting the dominance of
the highest power of \(s\).

This rules out the superpolynomial sequence and proves the theorem.
The two uses of Schmidt's theorem and the arguments with rational
function fields and Taylor expansions are on paper. None of the
five linked Lean files assumes a global finiteness or approximation
statement.
