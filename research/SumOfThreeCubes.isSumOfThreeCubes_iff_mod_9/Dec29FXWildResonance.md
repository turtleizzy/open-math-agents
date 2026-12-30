# Two resonances between the positive integral weights

The [gap argument](Dec29FXWildGap.md) also controls moderate growth
at rational weights. Write \(x,y,z\in\mathbb Q_3[T]\) integral at
zero, with
\[
              x^3+y^3+z^3=3(c+\epsilon T),
       \qquad v_3(c)=0,\quad \epsilon\in\{0,1\}.
\]
Let \(U=x+y\) and \(D=(x-y)/2\). Assume \(U(0)\) is a unit and
\(v_\rho(U)=0\). At a positive rational weight \(\rho=a/b\) in
lowest terms put \(k=-v_\rho(D)\).

**Proposition.** The following restrictions hold.

* For \(1/2<k<2\), we have \(9\mid b(2-k)\).
* For \(1/8<k<1/2\) and \(\epsilon=0\) or \(\rho>(1-2k)/3\),
  we have \(9\mid b(2-k)\) or \(9\mid b(1-2k)\). In this bullet
  the condition \(1/8<k<1/2\) applies in both cases.

In particular on any open interval of either type on which
\(k=A-d\rho\) with \(A,d\in\mathbb Z\), one has \(9\mid d\).
In the first range \(A\equiv2\bmod9\). In the second range
\(A\equiv2,5\bmod9\). Indeed the fractions with denominator a
power of two in the interval realize every \(3\)-adic residue
modulo nine. If \(9\nmid d\), the image of the affine function
on these residues has cardinality at least three.

## Scaling

Take \(e=2b\), choose \(\eta\) with \(\eta^e=3\), and allow an
unramified extension of the coefficients. Work in the formal
power series ring \(\mathcal A=\mathcal O[[t]]\) after substituting
\(T=\eta^{2a}t\). Its reduction modulo \(3\) identifies with
\(R[q]/(q^e)\), where \(R=\mathbf F[[t]]\) over the residue field
and \(q\) is the class of \(\eta\). Bars denote reduction modulo
\(\eta\). The operator \(E=q\,d/dq\) preserves every ideal
\((q^j)\). It kills cubes, and \(Ef\) has zero constant term
as a polynomial in \(q\).

Set \(X=-z/U,\ N=c+\epsilon T\). The exact relation is
\[
              X^3=3(D/U)^2+1/4-3N/U^3 .                           \tag{1}
\]

## The range above one half

Here \(v_3(X)=(1-2k)/3\) in the Gauss valuation after substitution.
In particular \(b(2k-1)/3\) is an integer \(i>0\), with \(2i<e\).
Take
\[
        x_0=\eta^{2i}X,\quad y_0=\eta^{3i+e/2}D/U,\quad
        \nu^2=-1/4+3N/U^3.
\]
These are in \(\mathcal A\), after an unramified extension if needed
for the square root. In fact \(\nu\) is constant modulo \(3\),
since \(2\) is a unit and its square is constant and nonzero there.
The reduction of \(y_0\) is nonzero but has zero constant term in \(t\).

By (1), \(x_0^3=(y_0+\eta^{3i}\nu)(y_0-\eta^{3i}\nu)\). As in the
gap argument, factor
\[
             y_0+\eta^{3i}\nu=u A^3,\qquad
             y_0-\eta^{3i}\nu=v B^3
\]
with \(u,v\) units, so \(uv=\gamma^3\) for another unit
\(\gamma\). The approximation in the first range of the gap proof,
applied successively at \(0\le j<i\), gives
\(A=B C+\eta^i d\) with \(C\) a unit. This only uses
\(2j<e,\ 3j<3i\), with no hypothesis \(6i>3e\).

Absorb \(C\) into \(B\), adjusting \(v\) and \(\gamma\).
Now \(A\equiv B\bmod\eta^i\), so \(u\equiv v\bmod\eta^{3i}\)
by primitivity. Put \(L=\gamma^2/u\).
As \(L^3=v^2/u\equiv u\bmod\eta^{3i}\), multiplying both \(A,B\)
by \(L\) and dividing the units by \(L^3\) makes
\(u\equiv v\equiv1\bmod\eta^{3i}\). In this notation
\(\gamma^3=uv\) implies \(\gamma\equiv1\bmod\eta^i\):
if the order of \(\gamma-1\) were \(j<i\), the order of
\(\gamma^3-1\) would be exactly \(3j\). Thus we may also replace
\(B\) by \(\gamma B\) and \(v\) by \(u^{-1}\). We have reached
\[
         A=B+\eta^i d,\qquad u=1+\eta^{3i} W,\qquad v=u^{-1}.
\]

Write \(\ell=e-2i\). Subtract, multiply by \(u\), divide by
\(\eta^{3i}\), and reduce modulo \(q^{\ell+1}\). This takes place
in characteristic three since \(0<\ell<e\).
With the same letters for the resulting series, the equation is
\[
     2\nu u=u^2(d^3+q^\ell B^2d)+(2W+q^{3i}W^2)B^3.                 \tag{2}
\]
In particular \(\bar d\) is a unit of \(R\), since \(\bar B\)
is not a unit. Apply \(E\) to (2) and use \(Eu=q^{3i}EW\).
It follows that
\[
        F\, EW +\ell q^\ell\bar B^2\bar d=0\bmod q^{\ell+1},
             \qquad \bar F=2\bar B^3.
\]
Indeed the \(E(B^2d)\) term has positive order and \(E\nu=0\).
Thus \(q^\ell\mid EW\) because \(R\) is a domain and \(\bar B\ne0\).
At order \(\ell\) we obtain \(\bar B\mid\ell\bar d\).
As \(\bar d\) is a unit and \(\bar B\) is not, \(3\mid\ell\).
The equality \(\ell=4b(2-k)/3\) proves the assertion.

## The range below one half

Here \(X\equiv1\bmod\eta\). Set \(J=2ke,\ L=(e-J)/3\).
In \(X^3-1=3((D/U)^2-1/4-N/U^3)\) the right side has order
\(e-J<e\). Consequently \(X-1\) has order \(L\), which is
integral and positive. The restriction \(k>1/8\) says \(J>L\).
Write
\[
                 X=1+\eta^L h,\qquad V=\eta^{J/2}D/U .
\]
Then \(V,h\) are primitive modulo \(\eta\), and \(\bar V\)
vanishes at \(t=0\). Through order \(J+L<e\) equation (1) gives
\[
                    V^2=h^3+q^J G^3+q^{J+L} h,                     \tag{3}
\]
where \(G=1+\bar c/U\) in characteristic three. This uses
\(\epsilon=0\) or \(\rho>L/e\). In particular
\(\bar V^2=\bar h^3\), so \(\bar V\nmid\bar h\) by \(t\)-orders.
Apply \(E\) to (3). Since \(\bar V\ne0\), we have \(EV=q^J W\).
Divide the differentiated equation by \(q^J\), obtaining
\[
                2VW=JG^3+(J+L)q^L\bar h\bmod q^{L+1}.
\]
Apply \(E\) again. The term \(EV\) vanishes at this precision
as \(J>L\), so \(2V EW=L(J+L)q^L\bar h\bmod q^{L+1}\).
As above, \(q^L\mid EW\) and \(\bar V\mid L(J+L)\bar h\).
Therefore \(3\mid L\) or \(3\mid J+L\). These are exactly the two
stated divisibilities. Neither this argument nor the gap argument
controls discs on which the pair sum already has negative valuation.

## Lean scope

[WildEuler](Dec29FXWildEuler.lean) and
[WildResonance](Dec29FXWildResonance.lean) prove the two divisibilities
\(3\mid\ell\) and \(3\mid L\) or \(3\mid J+L\) from (2) and (3)
over a characteristic-three GCD domain. In (2) take
\(P=q^{3i}\), \(U=u\), \(D=d\), and absorb the higher terms and
the factor \(u^2\) into \(T\) multiplying \(q^\ell\).
In (3) the factor of \(q^{J+L}\) incorporates every higher term.
Both hypotheses then give exact polynomial equalities.
The scaling, factor normalization and arithmetic consequences
remain written arguments.
