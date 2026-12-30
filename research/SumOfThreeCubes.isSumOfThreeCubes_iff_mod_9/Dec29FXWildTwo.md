# A constant quotient excludes minimum minus two

Write \(R=\mathbb Z_{(3)}[t]\), with coefficientwise divisibility
by powers of three, and \(k=\mathbb F_3\). Bars denote reduction
to \(k[t]\).

**Theorem.** Suppose \(U,D,Z,N\in R\) satisfy
\[
           U D^2+Z^3+27U^3/4=81N,\qquad
           \bar N=n\in k^\times.                                   \tag{1}
\]
If \(\bar U\ne0\), \(\bar D\ne0\), then
\(\bar D\) is constant.

**Application.** Take a polynomial triple as in
[the hard-level degree theorem](Dec29WildNine.md) with
\(x^3+y^3+z^3=3(c+\epsilon T)\), \(c\) a 3-adic unit,
\(\epsilon\in\{0,1\}\), and integral values at zero. For **every
positive integer** \(\rho\) the minimum coefficient valuation
after \(T=3^\rho t\) cannot be \(-2\).
This uses the constant reduction of the quotient, a distinction
illustrated by [an example at a different scale](Dec29WildThree.md).

Indeed, assume this minimum is \(-2\). Multiply all coordinates by
9 and reduce, obtaining three polynomials whose sum is zero. One
of the polynomials vanishes: the sum before reduction is divisible by
3, and the sum-of-cubes identity shows the product of the three pair
sums vanishes modulo 3. Permute so the first two have opposite
nonzero reductions. Write
\[
          U=x+y,\qquad D=9(x-y)/2,\qquad Z=3z
\]
after substitution. Thus \(D\) has coefficient valuation zero and
\(\bar D(0)=0\), while \(Z\in R\). The original identity gives
(1), with \(N=c+\epsilon3^\rho t\). The valuation of \(U\) is at
least \(-1\). If it is \(-1\), the term \(U D^2\) alone has
negative valuation, impossible. Hence \(U\in R\), and \(U(0)\)
is a unit since the three original values at zero must all be
congruent and nonzero modulo 3, by reduction modulo 9. The theorem
now gives a contradiction.

## Extracting the leading factors

Reduce (1). There are coprime \(C,H\) in \(k[t]\) and a nonzero
polynomial \(B\) such that
\[
             \bar U=C^3 B,\qquad \bar D=H^3B,\qquad
                        \bar Z=-CH^2B.                              \tag{2}
\]
Indeed \(\bar D/\bar U=(-\bar D/\bar Z)^3\). Use the reduced fraction
\(H/C=-\bar D/\bar Z\), then clear denominators. Lift \(C,H,B\)
arbitrarily to \(R\), using the same letters. In
\[
       U=C^3B+3u,\quad D=H^3 B+3d,\quad Z=-CH^2 B+3W
\]
the coefficient after division of (1) by 3 and reduction gives
\(H^3\bar u=C^3\bar d\), since the common factor \(B^2H^3\)
is nonzero. By coprimality we can replace \(B\) by \(B+3E\)
for a suitable \(E\) to obtain
\[
       U=C^3 B+9u,\quad D=H^3 B+9d,\quad Z=-CH^2 B+3W,                 \tag{3}
\]
with new \(u,d,W\) in \(R\).

Put \(L=H^3u+2C^3d+C^2 HW\). On expanding the left side of (1)
its first term is \(9B^2 H^3 L\), and all other terms have a factor
27. Thus \(L=3L_1\) in \(R\). Divide by 27. We obtain
\[
\begin{aligned}
3N\equiv{}& B^2H^3 L_1+W^3+C^9B^3/4-CH^2 B W^2\\
          &\hspace{12mm}+3 B(C^3d^2+2H^3ud)\pmod9.                  \tag{4}
\end{aligned}
\]
In particular \(\bar B\) is constant. If it had an irreducible
factor, that factor would divide \(\bar W\) by (4) modulo 3.
Reduce (4) modulo a monic lift of that factor. The right side now
vanishes modulo 9, whereas \(3N\) does not, since the quotient by a
monic polynomial is free over the coefficient ring. Absorb the
nonzero constant \(\bar B\) into \(C,H\) in (2) and repeat (3)
so that \(\bar B=1\).

## Reading the constant one digit further

Assume \(\bar H\) nonconstant. Modulo \(\bar H^3\) in \(k[t]\) use
\(v=\bar W/\bar C^3,\ \Delta=1+v\), inverting \(\bar C\) by
coprimality. By (4) modulo 3,
\[
                  \bar C^2\Delta^3
                       \equiv\bar H^2 v^2\pmod{\bar H^3}.           \tag{5}
\]
In particular \(v\) is a unit modulo \(\bar H\) and
\(\bar H^2\mid\Delta^3\). Differentiating the congruence is
legitimate since the derivative of \(\bar H^3\) is zero. All terms
are divisible by \(\bar H^2\) except possibly
\(2\bar H\bar H'v^2\), so \(\bar H\mid\bar H'\).
Degree forces \(\bar H'=0\).

Take \(H=h^3\) for a lift \(h\) of the cube root of \(\bar H\),
with unit leading coefficient, and repeat (3)–(5) with this choice.
Then \(\bar h^2\mid\Delta\). Work in the ring \(R/(9,h^6)\).
Here \(B,C\) are units since their reductions are prime to \(\bar h\).
Use \(\widetilde v=W/(C^3B),\ \widetilde\Delta=1+\widetilde v\).
We have \(\widetilde\Delta^3=0\) in the ring: the lift differs from
a multiple of \(h^2\) by a multiple of 3. Also \(L=3L_1\) gives
\(d\equiv0\bmod(3,h^3)\), so \(3d^2=0\) in the ring.
Divide (4) by \(C^9B^3\) to obtain
\[
     3N/(C^9 B^3)=\widetilde v^3+1/4
            =3(-1/4+\widetilde\Delta-\widetilde\Delta^2).
\]
Upon removing the factor 3 we have in \(k[t]/(\bar H^2)\)
\[
        n/\bar C^9=-1+\Delta-\Delta^2,\qquad
                        \Delta=-1-\bar C^9/n,                      \tag{6}
\]
the second equality by multiplication by \(1+\Delta\).
The removal uses freeness over \(\mathbb Z_{(3)}\) before imposing
9, as \(h^6\) has unit leading coefficient.

## Descent

Drop bars and put \(P=n C^9\), using \(n^2=1\). Substitution of
(6) into (5) yields
\[
               H^3\mid C^2(P+1)^3+H^2(P-1)^2.                     \tag{7}
\]
We show that such a divisibility with \(H,C\) coprime is impossible
for any nonconstant \(H\). First \(H^2\mid(P+1)^3\) and
\((H,P-1)=1\). As in (5), differentiation forces \(H'=0\).
Write \((P+1)^3=H^2 L\), so \(C^2 L+(P-1)^2\) is divisible by \(H\)
and \((H,L)=1\). Differentiating (7) again, with the information
\(H'=P'=0\), gives \(H\mid C'\). The remainder \(C\bmod H\) has
derivative divisible by \(H\), hence zero.

Replacing \(C\) by this remainder preserves (7), since it changes
\(P\) by a multiple of \(H^9\), and the factor of \(C^2\) is already
divisible by \(H^2\). Both polynomials are now cubes. Taking cube
roots gives the same divisibility and coprimality, with the positive
degree of \(H\) divided by three, a contradiction by descent.
This proves the theorem.

The result does not exclude other negative minima or isolated
integral triples.

## Lean scope

The [combined theorem](Dec29FXWildTwo.lean) proves
`Reduction.constant_quotient` in any characteristic-zero
integral domain surjecting to \(k[t]\) with kernel generated by
three. It uses the cleared equation
\[
            4(UD^2+Z^3)+27U^3=81N'
\]
with \(N'=4N\). The reduction to \(k[t]\) is instantiated for
\(\mathbb Z[t]\) in `integer_constant`.
For \(R\) one can clear all coefficient denominators coprime to
three by scaling \(U,D,Z\) by the same integer \(s\) and \(N'\)
by \(s^3\). This last step and the valuation application are on
paper.

The underlying modules prove
[the derivative criterion](Dec29FXWildDerivative.lean),
[degree descent](Dec29FXWildDescent.lean),
[the leading factorization](Dec29FXWildInitial.lean),
[the second lift](Dec29FXWildLift.lean),
[the digit equation](Dec29FXWildDigits.lean), and
[the final reduction](Dec29FXWildLast.lean).
