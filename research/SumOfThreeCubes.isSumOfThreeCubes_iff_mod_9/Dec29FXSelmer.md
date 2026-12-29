# Pair-sum coverings with an exact denominator law

Use the reduced \(n\), \(h,N,u=CP,Q=u^3-N,D=uQ,\Delta=729u^3Q\)
and the cubic fields from [the local power basis construction](Dec29FXMonic.md).
This note includes the same exceptional case \(v_3(n)=2\). In that case
the selected fields do **not** give integral solutions, even though their
coverings are locally soluble.

For each selected prime set
\[
 r=\begin{cases}
  1& N\equiv\pm1\bmod9,\\
  2& v_3(n)=3,\\
  0&\text{otherwise},
 \end{cases}
 \qquad L=3^r,\qquad \Delta_*=\Delta/L^6,\qquad k=-27u^3Q/4 .
\]
Write \(E_m:Y^2=X^3+m\). The pair equation
\(4w^3-3uv^2=Q\) becomes \(E_k\) under \(X=3uw,\ Y=9u^2v/2\).

## Result on paper

For any positive integer \(j\) and finite set of places \(T\), one can
make the choices in the local construction so that for
\(\gg_{n,j,T} B/\log B\) primes \(P\le B\) all of the following hold.

* There are at least \(3^j\) pairwise nonisomorphic cubic fields
  \(F\) with orders \(S\) of discriminant \(\Delta_*\). Their index
  forms \(f\) yield distinct nonidentity classes of the dual
  3-isogeny Selmer group for \(E_{-27k}\to E_k\), trivial locally at
  \(T\). In particular the kernel of localization at \(T\) on that
  Selmer group has dimension at least \(j+1\).
* Each form \(f\) has integral quadratic and cubic covariants \(W,V\)
  in the normalization below, satisfying
  \[
                4W^3-3uV^2=Q f^2 .                              \tag{1}
  \]
  For **every** primitive pair \(x,y\in\mathbb Z\) and every prime
  \(p\) with \(p^3\mid f(x,y)\),
  \[
    v_p(W(x,y))=\boldsymbol1_{p\mid 3u},\qquad
    v_p(V(x,y))=v_p(2)+
       \tfrac{3\boldsymbol1_{p\mid3u}-v_p(3u)}2.                 \tag{2}
  \]
* Thus a primitive integral representative of a projective point
  \(z^3=f(x,y)\) gives \(w=W(x,y)/z^2,\ v=V(x,y)/z^3\).
  The positive reduced denominator of \(w\) is exactly
  \[
                   z^2/\gcd(z,\operatorname{rad}(|3u|)).       \tag{3}
  \]
  In particular \(w\) is integral if and only if \(|z|=1\). That
  condition gives both integral pair coordinates and three integral
  cubes of sum \(n\). It holds for some point precisely when \(S\)
  is monogenic.
* If \(v_3(n)\ne2\), each \(f\) represents 1 over every \(\mathbb Z_p\)
  and over \(\mathbb R\). If \(v_3(n)=2\), it does so away from 3,
  but cannot do so at 3. At that place it has a projective root.

Neither a rational point on a covering nor the condition \(|z|=1\)
is established globally. In particular the large kernel in the first
assertion supplies no rank lower bound here.

## Choice of fields and orders

Choose all auxiliary primes outside \(T\). In addition to the conditions
already imposed on the order-three ray class characters, require
vanishing at a prime over each rational prime in \(T\) split in the
quadratic field \(K\). This costs at most \(|T|\) further linear
conditions. At inert or ramified primes of \(K\) in \(T\) the cubic
algebra already has a linear factor. Taking enough auxiliaries thus
gives the desired number of fields whose local cubic algebras have
linear factors throughout \(T\). At infinity all are split.

Locally take the generators \(\beta\) from the earlier construction.
Replace \(\mathbb Z_p[\beta]\) by \(\mathbb Z_p[\delta]\) for
\(\delta=\beta/L\). Only 3 can change. At \(r=1\) the old model had
\(W_0=3b,\ V_0=0\), and at \(r=2\) it had \(u=9a,\ W_0=3b\).
Thus the new polynomials at 3 are respectively
\(T^3-3ubT\) and \(T^3-3abT+a^2V_0\). They are integral.
The old exceptional polynomial \(T^3-9T\) at 3 is unchanged and can be
written using \(W_0=1/u,\ V_0=0\). In all cases the local polynomial is
\[
            T^3-3tT+q,\quad
            t=3u W_0/L^2,\qquad q=9u^2 V_0/L^3,                 \tag{4}
\]
with \(t,q\) integral at the place. Patch these orders in \(F\) as
before. The discriminant is \(\Delta_*\) because scaling the generator
by \(1/L\) scales its power basis discriminant by \(1/L^6\).

## Index forms and Selmer classes

Take a global basis \(1,\alpha,\gamma\) of \(S\), possible since 1 is
primitive. Set \(f(x,y)=\det(1,\eta,\eta^2)\) in this basis for
\(\eta=x\alpha+y\gamma\). A basis change modulo the constant line by
\(M\in\mathrm{GL}_2\) replaces \(f\) by \(\det(M)^{-1}f\circ M\).
In a local basis \(1,\delta,\delta^2\) the form is
\(x^3-3txy^2+qy^3\). Thus the ordinary discriminant of \(f\) is
\(\Delta_*\). Indeed both the form discriminant and the basis
discriminant transform by \(\det(M)^2\) and agree in a power basis.
The mixed coefficients of \(f\) are multiples of three by the local
description at 3. A local power basis of exact discriminant
\(\Delta_*\) has determinant \(\pm1\) in the global basis, so the
index form represents 1 there after changing sign if necessary.
The exceptional failure follows from the earlier 3-adic obstruction.

Over a splitting field the determinant factors into the three pairwise
differences of embeddings of \(\eta\), divided by the determinant of the
basis under the embeddings. These are distinct linear factors since the
discriminant is nonzero. Their Galois set identifies with the three
embeddings by sending a pair to the missing embedding. Thus each \(f\)
is irreducible over \(\mathbb Q\), two nonisomorphic fields cannot give
equivalent forms, and a linear factor of the local cubic algebra gives
a local projective root.

In the convention of [Bhargava, Elkies and Shnidman, §2](https://arxiv.org/pdf/1610.05759#page=6),
the reduced discriminant is \(-\Delta_*/27=4k/L^6\).
Apply [their Theorem 33](https://arxiv.org/pdf/1610.05759#page=14)
to \(f\), or to \(L^3 f\) of reduced discriminant \(4k\).
The latter gives the asserted classes directly. Local solubility of
\(z^3=L^3 f(x,y)\) follows from local representations of 1 by \(f\),
or from a projective root in the exceptional case. By the same orbit
description over each local field ([Corollary 22](https://arxiv.org/pdf/1610.05759#page=10)), reducibility gives
the identity there. The count of nonidentity elements in the kernel
is at least \(3^j\), so its order exceeds \(3^j\).

## Covariants

For \(f=ax^3+3bx^2y+3cxy^2+dy^3\) put
\[
 H=(b^2-ac)x^2+(bc-ad)xy+(c^2-bd)y^2,\qquad
 G=(f_x H_y-f_y H_x)/3 .
\]
Under \(f\mapsto\det(M)^{-1} f\circ M\) these transform by composition
with \(M\), by the Hessian determinant and chain rule. Set
\[
             W=\frac{L^2 H}{3u},\qquad V=-\frac{L^3 G}{9u^2}.
\]
Indeed \(G^2=4H^3-(\Delta_*/27) f^2\), giving (1).
To see integrality use (4) locally. In the power basis
\[
 H=t x^2-qxy+t^2y^2,\quad
 G=-q x^3+6t^2x^2y-3tqxy^2+(q^2-2t^3)y^3 .
\]
Away from 3, or if \(r=0\), the divisibilities follow from
\(3u\mid t,\ 9u^2\mid q\) locally. At 3 with \(r=1,2\) both prefactors
of \(H,G\) are integral. This proves the assertion in every global basis.

## Proof of (2)

Fix a prime \(p\) such that \(p^3\mid f(x,y)\). Complete the primitive
column \((x,y)\) to determinant one, so \(a=f(x,y)\) and
\(H(x,y)\) in the original coordinates is now \(b^2-ac\).
The reduced discriminant is
\[
        D_*=a^2d^2-3b^2c^2+4ac^3+4b^3d-6abcd=-\Delta_*/27.
\]

First take \(p\nmid3u\). If \(p\mid H(x,y)\), then \(p\mid b\).
Writing \(a=p^3 A,\ b=p B\), the identity
\[
 \Delta_* =p^2\big((9Bc)^2-27p(p^3 A^2d^2+4Ac^3+4B^3d-6pABcd)\big)
\]
forces \(p^2\mid\Delta_*\) with \(\Delta_*/p^2\) square modulo \(p\),
and square modulo 8 for \(p=2\). For odd \(p\) the only possibilities
with \(p^2\mid\Delta_*\) are the auxiliaries, where this quotient is a
nonsquare as prescribed. For \(p=2\) the only possibility here is
\(N\) odd with \(D/4\equiv3\bmod4\), also impossible. Thus \(H\)
and \(W\) are units at \(p\).

For \(p=3,\ r\in\{1,2\}\), \(v_3(\Delta_*)=3\), so \(D_*\) is a unit.
Again \(3\mid H\) would give \(3\mid b\) and hence \(3\mid D_*\).
Therefore \(H\) is a unit and \(W\) has valuation one.

For all remaining \(p\mid3u\), use the local power basis (4). In these
cases \(v_p(t)=1,\ v_p(q)\ge2\). At \(P\) and at 2 when \(2\mid u\)
this uses the unit \(W_0\) of the construction, and at \(3,\ r=0\)
it uses \(u,W_0\) units. In the new coordinates, divisibility of the
form by \(p\) forces \(x\equiv0\bmod p\), hence \(p\nmid y\).
In \(H=t x^2-qxy+t^2y^2\) only the last term has valuation two, so
\(v_p(H)=2\), giving \(v_p(W)=1\).
In (1) the valuation of \(4W^3\) is now known and at most 5 in every
case. The right side has valuation at least 6, proving (2) for \(V\).

If \(z^3=f(x,y)\) is primitive, then \(x,y\) are coprime and \(z\ne0\)
by irreducibility. Applying (2) at each divisor of \(z\) proves (3).
The reconstruction follows by (1) and the parity argument of the
local power basis note. Finally \(|f(x,y)|=1\) is exactly the global
power basis criterion.

[Covariants](Dec29FXCovariant.lean) and
[local discriminant and denominator steps](Dec29FXDenominator.lean)
check the elementary identities and implications in Lean. The field
supply, patching, Selmer interpretation, verification of the local
hypotheses and assembly of the valuation formulas are on paper.

## Uniqueness inside each selected cubic field

Suppose a solution of the pair equation in integral coordinates gives
a polynomial \(T^3-9uwT+9u^2v\) whose root \(\beta'\) generates the
selected field \(F\). Then
\[
                          S=\mathbb Z[\beta'/L].                \tag{5}
\]
Consequently no choice among several orders inside the same field is
needed to capture such a solution. Here are local details.

At 3 when \(u\) is a unit, \(3\mid v\) is necessary. Otherwise the
polynomial has no 3-adic root, since the constant term has valuation
two and the linear coefficient has valuation at least two.
All selected cubic algebras at 3 have a linear factor. This also
excludes the exceptional case by the original local argument.
For \(r=1\) it follows that \(\beta'/3\) is integral, and \(3\mid w\)
by the equation. For \(r=2\) we again have \(3\mid w\), and
\(\beta'/9\) is integral by its polynomial. Thus \(\beta'/L\) is always
integral, of power basis discriminant \(\Delta_*\).

For \(r=0\) at 3, \(\gamma'=\beta'/3\) generates the maximal order
\(\mathcal O\) of the local algebra, since the discriminant after
division is a unit. Its trace is zero and the trace of its square is
\(2uw\), a unit. Thus \(1,\gamma'\) span the trace kernel modulo
three. The order generated by \(\beta'\) is
\(\mathbb Z_3+3\mathbb Z_3\gamma'+9\mathcal O\), determined just by
that kernel. This is the same order as before.

At \(p=3,\ r\in\{1,2\}\), at \(p=P\), and at \(p=2\) when \(2\mid u\),
the cubic algebra is the product of the ground field with a ramified
quadratic field. The new order and \(S_p\) both have index \(p\) in the
maximal order. Indeed their discriminant valuation is 3 at odd \(p\)
and 4 in the indicated case at two. The quadratic discriminant
valuation is 1 at odd \(p\) and 2 at two, the latter since
\(D/4\equiv3\bmod4\). Indeed the quadratic generators at odd primes
are square roots of elements of valuation one, and at 2 we can use
\(1+\sqrt{D/4}\). Each has Eisenstein polynomial, so its powers
are an integral basis by the distinct valuations modulo the degree.
The maximal order modulo \(p\) is
\(\mathbb F_p\times\mathbb F_p[\epsilon]/(\epsilon^2)\).
Both generators reduce with a single residue by their polynomials,
which have a triple root modulo \(p\). The two-dimensional image
of each order must therefore be
\(\{(a,a+b\epsilon)\}\). Both contain \(p\) times the maximal order,
so they coincide.

At an auxiliary with unramified cubic algebra, the two orders again
have index \(p\). The maximal order modulo \(p\) is now
\(\mathbb F_p\times\mathbb F_{p^2}\), with only one two-dimensional
unital subalgebra. Surjectivity onto the second factor would give
a unital map from \(\mathbb F_{p^2}\) to \(\mathbb F_p\), which is
impossible. The subalgebra must be \(\mathbb F_p\times\mathbb F_p\).
At a totally ramified auxiliary both orders are maximal, by the
discriminant valuation two of the tame totally ramified cubic field,
using the Eisenstein basis for \(T^3-p\).

At 2 with \(N\) odd the ramified quadratic factor already accounts
for the discriminant valuation two. At all remaining primes the
discriminant valuation is at most one. These orders are maximal,
finishing (5).
