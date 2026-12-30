# Primitive integral points on a toric cubic at every level

Consider the auxiliary surface
\[
                 a+b+c=n,\qquad abc=d^3.                            \tag{1}
\]
Call an integral point primitive if \(\gcd(a,b,c)=1\).
We give a positive supply result at every nonzero signed integer \(n\),
together with an arithmetic condition for recovering three cubes.
These statements are checked in Lean 4.33.1 in the namespace
`ThreeCubesResearch.NX.Toric`. The printed axioms for the final results
are `propext`, `Classical.choice`, and `Quot.sound`.

**Density theorem.** Suppose \(n\ne0\).
For infinitely many negative \(s\in\mathbb Q\) there are infinitely many
negative \(r\in\mathbb Q\) for which a primitive integral point of (1) has
\[
                     s=d/c,\qquad r=d/a.
\]
In particular these pairs are Zariski dense in the plane. One can also
require any fixed congruence condition on \((a,b,c,d)\) symmetric in the
first three entries, if already met by one primitive integral point with
\(cd<0\). See [Grid](Dec30NXTorGrid.lean) and
[Density](Dec30NXTorDensity.lean). The pair determines the point through
\[
 (a,b,c,d)=\frac{n}{s+r+s^2r^2}(s,s^2r^2,r,sr).
\]
The identity for \(c\) used in the proof is
[checked here](Dec30NXTorRatios.lean).

If \(s/r\) is a rational cube then \(n\) is a sum of three integer cubes.
The existence of such a pair remains open for general admissible \(n\).
In fact the density theorem includes the two prohibited classes modulo
nine, where the additional cube condition necessarily fails.

## Arithmetic of a primitive point

Assume \(d\ne0\). Write \(\kappa(P)\) for the class of \(a/b\) in
\(\mathbb Q^\times/\mathbb Q^{\times3}\). The ratios \(b/c,c/a\)
have the same class since \(ac/b^2=(d/b)^3\). Thus the triviality of
one class means that all three coordinates are proportional over the
rationals to a triple of cubes.

If the point is primitive, in this case \(a,b,c\) are themselves signed
integer cubes. Indeed clear the denominators of the cube roots of the
ratios to obtain a primitive integral triple \(x,y,z\) with
\((a:b:c)=(x^3:y^3:z^3)\). Cubing preserves primitivity. Two primitive
proportional triples differ by at most a common sign, which can be absorbed
in the cube roots. [Primitivity](Dec30NXTorPrimitive.lean) and
[recovery](Dec30NXKappa.lean) give the details.

The [pointwise equivalence](Dec30NXTorCriterion.lean) is the following.
An integer \(n\) is a sum of three integer cubes exactly when it is a
sum of two cubes or \(n=g^3m\) for some positive integer \(g\) with a
primitive point of (1) at \(m\) having \(d\ne0\) and
\(\kappa(P)=1\). For the forward direction remove a common divisor of
the original coordinates and use their cubes as \(a,b,c\).

## Starting everywhere

Put
\[
     H=1-w,\qquad Q=1+4w-8w^2,\qquad
     P(w)=(HQ^2,-Q,64w^3H^2,-4wQH).
\]
Then \(P(w)\) has level \(3w\) in (1). The last two of \(a,b,c\)
are coprime when \(w\not\equiv1\bmod3\), since \(Q\) is odd, prime
to \(w\), and \(Q\equiv-3\bmod H\).
For \(3\mid n\) take \(w=\pm n/3\) with this restriction.

For \(3\nmid n\) take \(w=\pm n\) with \(w\equiv1\bmod3\).
Write \(H=3u,\ Q=3K\), where \(K=-1+12u-24u^2\).
Now
\[
        P(w)/3=(9K^2u,-K,192w^3u^2,-12wKu)
\]
is integral at level \(w\). Again \(b,c\) are coprime since
\(K\) is coprime to \(6uw\).
Undo any sign change by negating all four coordinates.
Use \((1,1,-1,-1)\) and its negative for the exceptional unit levels.
For nonzero \(n\), we get \(d\ne0,\ bd<0\). Swap the last two entries of
the triple to get \(cd<0\). [Starting points](Dec30NXToric.lean)
and [supply](Dec30NXTorSupply.lean) include the sign choices.

## Two conics

At a point with \(cd<0\) write \(d/c=u/v\), \(u<0<v\).
Put
\[
   L=v^3-4u^3,\quad D=vL,\quad
   X=Lc-v^3 n,\qquad Y=v(a-b).
\]
Equation (1) on this plane becomes
\[
                   X^2-DY^2=4u^3v^3 n^2<0.                        \tag{2}
\]
Here \(D>0\) is nonsquare. Otherwise \(1-4(u/v)^3=y^2\) for some
rational \(y\), so \(q=(1-y)/2\) satisfies \(q(1-q)=(u/v)^3\).
For \(q=h/k\) in lowest terms, \(h(k-h)k\) is an integer cube.
The three factors are nonzero and pairwise coprime, hence cubes, contrary
to Fermat's theorem in exponent three.
[Discriminant](Dec30NXTorSquare.lean) and
[conic equations](Dec30NXTorConic.lean).

For any positive \(M\), ordinary Pell units in (2) make \(|X|\)
arbitrarily large while preserving \(X,Y\) modulo \(2Lv n M\).
For instance choose arbitrarily large \(m\) divisible by this modulus
and a solution \(x^2-m^4 D y^2=1,\ y\ne0\), using
\(m^4D=\operatorname{discr}(mu,mv)\). The square of
\(x+m^2y\sqrt D\) has coefficients \(U,V\) congruent to \(1,0\)
respectively. One of \(UX\pm DVY\) has absolute value at least
\(|DVY|\), and \(Y\ne0\).
If the changes in \(X,Y\) are \(2Lv n M i,2Lv n M j\), the changes
in \(a,b,c,d\) are
\[
        n M (Lj-vi,-Lj-vi,2vi,2ui).
\]
These preserve primitivity because every common prime divisor of the
new triple divides \(n\). They preserve (1) by reversing (2).
See the [Pell move](Dec30NXTorJump.lean) and the
[integral orbit](Dec30NXTorOrbit.lean).

This gives arbitrarily large \(|c|\) at fixed \(s\), even subject to
the congruence condition. Since \(ab<0\), interchange \(a,b\) if
needed to obtain \(ad<0\). Infinitely many different \(r=d/a\)
must occur because \(s,r\) determine \(c\). Use \(a\) in place of
\(c\) at each such point and apply the same construction again. This
proves the density theorem, after relabeling the two parameters.

## Product on a secant

Let \(P=(a,b,c,d),\ Q=(u,v,w,h)\) be integral points at level \(n\).
Define
\[
 E=ubc+avc+abw-3d^2h,\qquad J=avw+ubw+uvc-3h^2d.
\]
Then \(T=E Q-J P\) lies at level \((E-J)n\), and
\[
                au T_1=(du-ah)^3
\]
with the analogous formulas for the other two entries.
If \(E\ne J\), the third point on the secant is \(R=T/(E-J)\).
When all three points have nonzero last entry, these identities give
\(\kappa(P)\kappa(Q)\kappa(R)=1\).
Thus inverse input classes suffice if \(R\) is primitive and integral.
[Product identities](Dec30NXTorLine.lean) and
[secant recovery](Dec30NXTorChord.lean).
