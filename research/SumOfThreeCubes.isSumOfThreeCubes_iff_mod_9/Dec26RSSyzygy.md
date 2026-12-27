# A moving binary cubic for exact transfers and a height bound

This note concerns exact solutions on
[the balanced family](Dec26RSBalanced.md). A linear relation
among the values of three sextics can be much shorter than
their coefficients suggest. Here we determine all such relations
using two polynomial rows of degree three. The
[Lean file](Dec26RSSyzygy.lean) checks their three minors, the
normalization and the exact transfer identities. The arithmetic
bounds are on paper.

Write \(F=\mathbb Q(\omega)\), \(E=\mathbb Z[\omega]\),
\(J=1+2\omega\), \(Q(V)=V\bar V\), \(\ell(x+\omega y)=x+y\).
For \(r\in F^\times\) distinguish two heights.
\[
 \begin{aligned}
  H_E(r)&=\max(|A|,|B|) \qquad
       (r=B/A \text{ reduced over }E),\\
  H_{\mathbb Q}(r)&=\max(a,|b|,|c|) \qquad
       (r=(b+\omega c)/a,\ a>0,\ \gcd(a,b,c)=1).
 \end{aligned}
\]
The complex absolute value is used in \(H_E\).

**Theorem.** Fix any noncube integer \(n\), any nonzero rational
\(u\), and any \(\gamma\in F^\times\). Take \(P,c,Z,F_*,G_*\)
from (2) of [the balanced family](Dec26RSBalanced.md) with
\(F_*,G_*\) denoting the two cubic norms there. Set
\[
                C=\gamma G_*,\qquad
                s=Q(F_*)/(P^3 Q(\gamma)).
\]
Thus \(n-Z^3=s Q(C)\) and \(C,s,Z\) have degree six.
For each rational \(t\), let \(H\) be the ordinary height of
\(t\), the maximum absolute value of its reduced numerator and
denominator. For **every** rational solution
\[
      X^3+Y^3=n-Z(t)^3,\qquad
      r=\frac{X+\omega Y}{C(t)}
\]
we have
\[
         H_E(r)\gg (H^3 |r|)^{3/11},\qquad
         H_{\mathbb Q}(r)\gg H^{9/8}.                            \tag{1}
\]
In particular \(|r|\gg1\), so even without controlling the
size of \(X,Y\) the first bound is at least a constant times
\(H^{9/11}\). The implied constants depend only on the fixed
data. On a fixed integral progression as in the balanced
construction, \(|Z(t)|\asymp H^6\) in the tail. An exact
transfer must then have \(H_E(r)\gg |Z(t)|^{3/22}\).
This excludes in particular the small transfers in §4 there
from attaining an exact hit for sufficiently large parameters.

There is an explicit binary cubic test for all exact solutions.
The coefficient sizes of that cubic are \(O(H^9)\) after one
fixed clearing of denominators, whereas the homogeneous residual
itself has size comparable to \(H^{18}\). The test includes
the final divisibility for integral pairs. It does not assert
that any given parameter has such a pair.

## 1. The rows

Write \(C=x+\omega y\) for the polynomial in the theorem.
Consider the row
\[
                \mathcal P=(x+y,\ x-2y,\ -s).
\]
We first construct two polynomial vectors \(U,V\in\mathbb Q[t]^3\)
of degree three such that \(U\times V\) is a fixed nonzero
rational multiple of \(\mathcal P\).

For reproducibility set
\[
        q=u^3/n,\qquad z=Jct,\qquad
        v=1-\frac{u^2}{2n}\theta+\frac un\theta^2,\quad \theta^3=n.
\]
Use the following polynomials, also named \(X,Y,D\) in the
Lean file. Here \(\mathcal X,\mathcal Y\) are unrelated to the
proposed solution \(X,Y\).
\[
\begin{aligned}
 \mathcal X&=-q(q+8)^3-72q(q+8)z^2-96(q+2)z^4-64z^6,\\
 \mathcal Y&=12q(q+8)^2 z+16(q^2+22q+4)z^3+192z^5,\\
 \mathcal D&=64(1-q-z^2)^3+q(q+8)^3 .
\end{aligned}
\]
Then
\[
 64 c^3G_*=\mathcal X+\mathcal Y,\qquad
 64 Q(F_*)=\mathcal D.
\]
Indeed the first norm after moving \(c\) inside has argument
\(zv-z^2-c\theta^2\). Use \((\theta/u)^3=1/q\) in the cubic
norm formula. The second follows from
\(v^2=1-q+c\theta^2\) and \(64n^2 c^3=q(q+8)^3\).

Use the two triples \(E_i,O_i\), \(i=1,2,3\), given explicitly
in [the certificate](Dec26RSSyzygy.lean). Their cross product
is
\[
          -d_4(q)d_6(q)(\mathcal X,\mathcal Y,\mathcal D),
\]
where
\[
\begin{aligned}
 d_4&=q^4+4q^3+168q^2-352q-64,\\
 d_6&=q^6+28q^5-160q^4+4000q^3-2560q^2-20480q-512 .
\end{aligned}
\]
Neither monic integer polynomial has a rational root, by the
rational root theorem and the five-residue check modulo five.
The entries of the first triple have parities even, odd, even
as polynomials in \(z\), the other triple has opposite parities.
Thus for the row \((\mathcal X,\mathcal Y/J,\mathcal D)\)
we may use the rational vectors
\[
               (E_1,J E_2,E_3),\quad J(O_1,J O_2,O_3).
\]
Their cross product is a nonzero rational multiple of that row.
The passage to \(\mathcal P\) is a constant invertible rational
change of coordinates. Apply its inverse to these two vectors,
viewed as columns, to obtain \(U,V\).

The row \(\mathcal P\) has no common zero, including at infinity
after homogenization to degree six. In fact \(n-Z^3\) is separable
by §2 of the balanced construction and the four polynomials
\(F_*,\bar F_*,G_*,\bar G_*\) have disjoint roots. They have
no real roots since a real root would belong to the conjugate
factor too. The polynomial \(s\) is irreducible over \(\mathbb Q\)
up to a scalar. At any of its roots \(\tau\), \(Z(\tau)\)
is a cube root of \(n\), so \(3\mid[\mathbb Q(\tau):\mathbb Q]\).
The degree cannot be three. In that case the field could not
contain \(\omega\), so the two conjugate factors would vanish
together at \(\tau\). This proves irreducibility since \(s\)
has degree six.

## 2. The exact binary cubic test

At the given parameter, write \(C=C(t),s=s(t)\).
Use
\[
          (A,B,d)=\alpha U(t)+\beta V(t),\qquad
          W=A+\omega B,\qquad
          \mathcal B_t(\alpha,\beta)=d\,Q(W).                    \tag{2}
\]
Here \(\alpha,\beta\) are scalar variables. The condition for a
rational pair is
\[
            k^3=\mathcal B_t(\alpha,\beta),\qquad k\ne0
\]
over \(\mathbb Q\). The pair is recovered as
\[
                  X+\omega Y=WC/k .                             \tag{3}
\]
For an integral pair one imposes \(WC/k\in E\).
All these conditions respect a common scaling of the three
variables \(\alpha,\beta,k\). In (2) one may use the homogeneous
rows at the reduced numerator and denominator of \(t\), clearing
their constant coefficient denominators. This gives the indicated
coefficient bound.

Indeed orthogonality to \(\mathcal P\) is exactly
\(\ell(WC)=sd\). Multiplying by \(Q(WC)\) proves the equation
for the two cubes using \(k^3=d Q(W)\). Conversely for an exact
pair \(C'=X+\omega Y\) put
\[
      W=Q(C') C'\bar C,\qquad d=Q(C)^2,\qquad k=Q(C)Q(C').
\]
These satisfy all the equations, and the two independent rows
span the required plane. These identities are valid also when
the two sides of the original norm equation are signed.

An alternate integrality test is
\[
                         sd/k,\quad k Q(C)/d \in\mathbb Z .      \tag{4}
\]
These numbers are \(X+Y,Q(C')\). If they are integers then
\(3(X-Y)^2=4Q(C')-(X+Y)^2\) is integral, forcing \(X-Y\) integral
by its rational denominator. Reduction modulo four gives the
needed parity, proving (4) sufficient.

## 3. The size of every integral linear relation

Use the primitive homogeneous parameter \([T:S]\) with \(t=T/S\)
and integer polynomial rows obtained after fixed clearings.
The identity for the cross product still holds with a fixed
nonzero scalar. For any primitive integer vector \((A,B,d)\)
orthogonal to \(\mathcal P\) at this input, choose coprime
integers \(p,q'\) with
\[
      (A,B,d)=\frac{p U(T,S)+q' V(T,S)}{g},\qquad
      P_1=\max(|p|,|q'|).
\]
The integer \(g\) is the signed gcd of the three entries of the
numerator. Taking cross products with \(U,V\) shows it divides
every minor of the two rows, since \(p,q'\) are coprime.
The minors have no common projective zero. Consequently \(|g|\)
is bounded by a fixed constant. For instance Bézout identities
on the two affine charts show that it divides fixed integer
multiples of powers of both \(T,S\).

On the compact set of real inputs \((T,S)/H\) and \((p,q')/P_1\),
the indicated combination of the two rows never vanishes by
independence. Therefore
\[
              \max(|A|,|B|,|d|)\asymp P_1 H^3 .                \tag{5}
\]
In particular the row coefficients have no relation of uniformly
smaller order, even if the relation is chosen separately at
each parameter.

Write \(e=\gcd(A,B)>0\), assuming \(A,B\) do not both vanish.
There is a second important bound
\[
                              e\ll P_1^6 .                       \tag{6}
\]
Indeed \(e\) is prime to \(d\). The relation shows that \(e\)
divides the value of the fixed homogeneous sextic representing
\(s\) after clearing the denominators of \(\mathcal P\).
It also divides the value of at least one **nonzero** homogeneous
cubic representing \(pU_i+q'V_i\), \(i=1,2\). By irreducibility
of the sextic, its resultant with that cubic is nonzero.
It has degree six in the cubic coefficients, hence
\(O(P_1^6)\). At a primitive integer parameter a common divisor
of the two values divides their homogeneous resultant. This
follows by applying the adjugate of the Sylvester matrix to
obtain the resultant times pure powers of both inputs. This
proves (6).

## 4. Deducing the two transfer bounds

With \(C'=X+\omega Y=rC\), the projective vector corresponding
to (2) is
\[
                 [\,A+\omega B:d\,]=[\,rQ(r):1\,]
\]
where the first slot denotes the two rational coordinates.
Take its primitive integer representative. Since
\(|s|/|C|\) is bounded above and away from zero by the absence
of real roots, \(|r|\gg1\) follows from
\(\ell(rC)Q(r)=s\). Hence
\[
                   |A+\omega B|\asymp P_1 H^3 .
\]

Write \(r=L/K\) in reduced Eisenstein terms and \(R=H_E(r)\),
so \(|L|\asymp R,\ |K|\asymp R/|r|\). Before dividing out
the ordinary integer content, the representative is
\[
                         [\,Q(L)L\bar K:Q(K)^2\,].
\]
Consequently
\[
                P_1 H^3\ll R^4/|r|,\qquad
                P_1 H^3\ll e R^2/|r| .
\]
For the second inequality the content of the first slot before
primitive reduction is at least \(Q(L)\), so its magnitude
divided by its content is at most \(|L\bar K|\). This ratio
does not change on primitive reduction. With (6) the two
inequalities give
\[
             R^4\gg P_1 H^3 |r|,\qquad
             R^2\gg H^3 |r|/P_1^5 .
\]
Take the fifth power of the first and multiply by the second.
This gives \(R^{22}\gg(H^3|r|)^6\).

For the rational height write \(r=L/a\) with \(a\) a positive
integer and \(L=b+\omega c\) as in its definition. Use the
representative \([Q(L)L:a^3]\). For \(R'=H_{\mathbb Q}(r)\)
we get
\[
                 (R')^3\gg P_1 H^3,\qquad
                    R'\gg H^3/P_1^5 .
\]
The same multiplication yields \((R')^{16}\gg H^{18}\),
proving (1).
