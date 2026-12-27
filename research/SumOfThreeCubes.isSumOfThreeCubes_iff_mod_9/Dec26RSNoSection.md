# The exact transfer has no rational section for almost every seed

Continue with the [moving binary cubic](Dec26RSSyzygy.md).
Here "almost every" excludes a **finite** set of rational parameters
at each fixed noncube level. The result applies to unrestricted
rational functions, of any degree and with any number of poles.

**Theorem.** Fix a noncube integer \(n\). For all but finitely
many \(u\in\mathbb Q^\times\), there are no \(X,Y\in\mathbb Q(t)\)
with
\[
 \begin{aligned}
                  X^3+Y^3&=n-Z(t)^3,\\
        Z(t)&=-\frac{u^4+8nu+3T^2}{4(n-u^3)},\\
        T&=-2t(1-u^3/n+3c^2 t^2),\qquad
                             c=\frac{u^4+8nu}{4n^2}.
 \end{aligned}                                                     \tag{1}
\]
Equivalently, the binary cubic equation (2) in the linked paper
has no solution with \(k\ne0\) in \(\mathbb Q(t)\) at those
\(u\). In particular no rational formula over \(\mathbb Q(u,t)\)
can give such a solution. The theorem does not rule out any
individual rational or integral parameter from having an exact
pair, or rule out a section after a nontrivial base change in \(t\).

Here is a sufficient test for nonexistence using just rational
power tests. Write \(q=u^3/n\) and
\[
\begin{aligned}
 S(q)&=q^2-20q-8,\\
 R(q)&=27q^4+136q^3+6720q^2+12288q+512,\\
 H(q)&=27q^4+712q^3+4992q^2+14016q-64,\\
 A(q)&=(q+8)S(q)/R(q),\qquad B(q)=(q-1)(q+8)^2R(q).
\end{aligned}
\]
It suffices that
\[
 \begin{gathered}
       -H(q),\ H(q)/3\quad\text{are nonsquares},\\
       R(q),\ A(q),\ B(q),\ A(q)B(q),\ A(q)/B(q)
                         \quad\text{are noncubes}.               \tag{2}
 \end{gathered}
\]
The proof is a three-isogeny descent over the function field.
The [Lean file](Dec26RSNoSection.lean) checks the three norm
calculations and the curve identities.
We give the elementary formulas to specify the local conditions
and the final degree descent. Finiteness of the exceptions uses
Faltings' theorem.

## 1. Factorization and norm residues

Use \(F=\mathbb Q(J)=\mathbb Q(\omega)\), \(J^2=-3\), and write
\(\theta^3=n\) with \(\theta\) real. Set \(z=Jct\) and use
\(\mathcal X,\mathcal Y,\mathcal D\) from §1 of
[the binary cubic calculation](Dec26RSSyzygy.md).
Define monic polynomials in \(z\) by
\[
\begin{aligned}
 f&=(1+z)^3-q^2/8+q+3q(1+z)/2,& f^-&=-f(-z),\\
 g&=(-\mathcal X-\mathcal Y)/64,& g^-&=g(-z).
\end{aligned}
\]
Thus \(ff^-=-\mathcal D/64\). The polynomial \(D=n-Z^3\)
is, up to a rational cube, \(ff^-gg^-\). Indeed (3) of
[the balanced family](Dec26RSBalanced.md) gives
\(D=-ff^-gg^-/(c^6(n-u^3)^3)\).
As a polynomial in \(t\), its leading coefficient is a rational
cube and its degree is 18.

The eighteen roots are simple, since the critical values of \(Z\)
are rational and \(n\) is a noncube. In \(F[t]\), \(f,f^-\) are
irreducible, as the field of a root contains a cube root of \(n\)
and has degree at most three over \(F\). Write
\(v=1-u^2\theta/(2n)+u\theta^2/n\).
In the extension \(K=F(\theta)\) the quadratic defining the norm
factor \(g\) is \(3ct^2+Jvt-\theta^2\). Its discriminant is
\[
       \Delta=-3(1-q-3c\theta^2),\qquad
       N_{K/F}(1-q-3c\theta^2)=-H(q)/64.
\]
The first two tests of (2) make this discriminant a nonsquare
in \(K\), since a rational square in \(F\) is a rational square
or \(-3\) times one. Every root of \(g\) generates a field
over \(F\) containing \(K\), so \(g,g^-\) are irreducible
of degree six over \(F\). Conjugation over \(\mathbb Q\)
interchanges the two factors in each pair up to sign. Thus
over \(\mathbb Q\) the two irreducible factors of \(D\) are
\(ff^-,gg^-\), up to constants.

At a root of \(f\) use the identification with \(K\) given
by \(z=-v\). Here
\[
\begin{aligned}
 N_{K/F}(f^-)&=(q+8)^4 S(q)/64,\\
 N_{K/F}(g)&=(q-1)^2(q+8)^4 R(q)/4096,\\
 N_{K/F}(g^-)&=q^3(q-1)^4(q+8)^5/4096 .                        \tag{3}
\end{aligned}
\]
For example write \(p=\theta/u,\ qp^3=1\).
The three arguments after substitution are
\[
\begin{aligned}
 &(q+8)(q-4-6qp^2)/4,\\
 &(q+8)(q^2+64q+16-3q(5q-32)p+3q(q^2+2q+24)p^2)/16,\\
 &q(q-1)(q+8)(q-4-3qp+6qp^2)/16 .
\end{aligned}
\]
Apply \(N_{K/F}(a+qbp+qdp^2)=a^3+q^2 b^3+qd^3-3qabd\).
These factorizations also show that no value of \(S,R,H\)
here is zero, by separability of \(D\). We have \(q\ne0,1,-8\)
by our original assumptions.

## 2. Two descent classes

Let \(a=4D,\ b=3Ja=12JD\). For \(d=a,b\) write
\[
              E_d:\qquad y^2=x^3+d^2 .
\]
The two curves are defined over \(\mathbb Q(t)\). We use
\(\delta_d(x,y)=y+d\) modulo cubes, for \(x\ne0\).
On \(E_a\) we work over \(\mathbb Q(t)\) and on \(E_b\)
we take the class in \(F(t)\), always starting with rational
\(x,y\).

Here are the local facts needed for these classes. At any finite
polynomial prime outside \(D\) the valuation of \(y+d\) is a
multiple of three by
\((y+d)(y-d)=x^3\). Indeed either \(y\) has a pole, or at least
one factor is a unit. At a simple zero of \(D\), write
\(i\in\{0,1,-1\}\) for the valuation of \(y+d\) modulo three.
Then
\[
               (y+d)D^{-i}
\]
has a leading residue that is a cube, meaning the residue after
removing a cube of a local uniformizer to make a unit.
For \(x\) a unit or a pole this follows by reducing the leading
terms in \(y^2=x^3+d^2\), so the leading coefficient of \(y\)
is a cube. Otherwise \(x\) vanishes and \(y\) agrees with \(d\)
or \(-d\) to first order. Thus one factor has first term
\(\pm 2d\), and the assertion follows since \(2a/D=8\) and
\(2b/D=24J=(-2J)^3\). These arguments are in residue
characteristic zero. A coefficient field \(F\) may be used
throughout the local calculations.

**On \(E_b\) the class is trivial.** Since conjugating \(y+b\)
gives \(y-b\) and their product is a cube, §1 and unique
factorization give a representative of the following form.
\[
             c_0(f/f^-)^i(g/g^-)^j,\qquad
             c_0\in F^\times,\quad i,j\in\{0,1,-1\}.
\]
At the root of \(f\), remove \(D^i\) and take the cubic norm
of the leading residue. The norm of \(c_0\) is already a cube.
Using (3), the remaining class is
\[
         N_{K/F}\left(
            \left(\frac{f^-}{gg^-}\right)^i
            \left(\frac{g}{g^-}\right)^j\right)
                   \equiv A(q)^i B(q)^j\pmod{F^{\times3}} .
\]
Indeed the exponent \(-2i\) on \(f^-\) is \(i\) modulo three.
A rational cube in \(F\) is a cube over \(\mathbb Q\) by the
degree. Thus (2) forces \(i=j=0\). Now \(c_0\) is a cube in
\(K\) by the same local condition. Its class in \(F\) is
therefore a power of \(n\). To see this, a cube root in
\(K\) is an eigenvector for the automorphism
\(\theta\mapsto\omega\theta\), and the three eigenspaces over
\(F\) are generated by \(1,\theta,\theta^2\).
But \(c_0\bar c_0\) is a cube, so this power is zero modulo
three. This proves triviality.

**On \(E_a\) the class is a power of \(D\).** Here we start
with a representative \(c_0(ff^-)^i(gg^-)^j\) with \(c_0\)
rational. At \(f\) the same norm calculation gives
\(R(q)^{j-i}\) modulo cubes. Thus \(j=i\).

To see that the remaining constant is a cube, use infinity in
the variable \(t\). Write the leading coefficient of \(D\) as
\(c_1^3\), and scale \(x,y\) by dividing by \(c_1^2t^{12}\)
and \(c_1^3t^{18}\), respectively. The reduced equation is
\[
                         y_0^2=x_0^3+16 .
\]
Its only finite rational points are \((0,\pm4)\). Indeed
for \(x_0\ne0\) the map of §3 below with parameter 4 sends the
point to \(Y^2=X^3-432\), where every rational point has
\(X=12\). For this last assertion \(X\ne0\), and
\((36+Y)/(6X),(36-Y)/(6X)\) have cubes summing to 1. Apply
Fermat's theorem for exponent three. But
\(x_0^3-12x_0^2+64=0\) has no root modulo five and no rational
root. This proves the assertion on the reduction.
Consequently the leading residue of \(y+a\) at infinity is
a cube. For a pole of the scaled ordinate use the leading terms
of its equation. At the two finite reductions use that at least
one of the scaled factors \(y\pm a\) reduces to \(\pm8\),
then their product is a cube. The scaling of \(y\) itself is a
cube. Since the same leading-residue assertion holds for \(D\),
the remaining constant in the class of \(y+a\) is a cube.

## 3. Explicit degree descent

Use the map
\[
 \phi_d:E_d\longrightarrow E_{3Jd},\quad
        (x,y)\longmapsto
    \left(\frac{x^3+4d^2}{x^2},\,
          \frac{y(x^3-8d^2)}{x^3}\right)
\]
at points with \(x\ne0\). Its curve equation follows immediately
by substitution. If \((X,Y)\) lies on \(E_{3Jd}\) with
\(X\ne0\) and \(Y+3Jd=z_1^3\), set
\[
       z_2=X/z_1,\quad x=2Jd/(z_1-z_2),\qquad
       y=x(z_1+z_2)/2 .
\]
Then \(z_2^3=Y-3Jd\) and this gives a preimage. Indeed
\(z_1^2+z_1z_2+z_2^2=3x\) proves the curve equation, and
\(z_1,z_2=(y\pm Jd)/x\) give the two map formulas.

Suppose there is a finite rational point \((X,Y)\) of \(E_b\).
Its abscissa is nonzero since \(-3\) is not a square. By §2 the
preimage formula with \(d=a\) gives a point \((x,y)\) of \(E_a\)
over \(\mathbb Q(t)\). Indeed \(\bar z_1=z_2\), as
\(z_1\bar z_1\) and \(X\) have equal cubes and are rational.
We may arrange \(y+a\) to be a cube in \(\mathbb Q(t)\).
To see this put \(r=(y-a)/x\) and replace \((x,y)\) by
\[
                  (x',y')=(r^2-x,-a-r(r^2-x)).
\]
This preserves the equation and the abscissa under \(\phi_a\).
In fact \(x'=-2a(y-a)/x^2\ne0\), and the preservation follows
by substitution. Moreover
\(y'+a=2a(y-a)^2/x^3\), whose class is \(D\) times that of
\(y+a\), since \((y+a)(y-a)=x^3\).
By §2 at most two replacements suffice.

Now \((9x,-27y)\) belongs to \(E_{-27a}=E_{3Jb}\), and
\(-27(y+a)\) is a cube. The preimage formula with \(d=b\)
has rational inputs \(z_1,z_2\), and \(Jb\) is rational. Hence
there is a new rational point \((X_1,Y_1)\) on \(E_b\),
with \(X_1\ne0\), such that
\[
         X=\frac{x^3+4a^2}{x^2},\qquad
        9x=\frac{X_1^3+4b^2}{X_1^2}.
\]

In the fixed function field with \(\tau^3=D(t)\), divide
\(X,x,X_1\) by \(\tau^2\). The two displayed maps become
constant rational maps of degree three in the normalized
abscissas. The normalized \(X\) and \(X_1\) are nonconstant
because \(D\) has simple zeros. Thus the degree of the function
\(X/\tau^2\) is nine times the degree of \(X_1/\tau^2\).
Here degree can be computed by the extension degree over the
field generated by the function, working over
\(\overline{\mathbb Q}\). Iteration is impossible. This proves
that \(E_b\) has no finite rational point. Finally a pair in
(1) would give such a point with coordinates
\[
               \frac{12D}{X+Y},\qquad
               \frac{36D(X-Y)}{X+Y},
\]
proving the sufficient test.

## 4. The exceptional set is finite for each fixed level

The polynomials \(H\) and \((q-1)(q+8)S R\) are squarefree.
Their discriminants are respectively
\(-2^{28}3^{21}7^2\) and \(-2^{82}3^{88}19^6\).
None has a zero at zero. Consequently each of the first two
square tests that fails gives a rational point on a fixed
hyperelliptic curve with twelve distinct finite branch points,
using \(q=u^3/n\). For a failed cube test use the curve
\[
          y^3=W(u^3/n),\qquad
                W\in\{R,A,B,AB,A/B\}.
\]
Each of these rational functions \(W\) has at least three
distinct nonzero zeros or poles of order prime to three.
In particular for \(AB\) one can remove the cube
\((q+8)^3\) to obtain \((q-1)S\).
After substitution there are at least nine distinct geometric
branch points. These covers are geometrically integral by the
simple branching orders, and their smooth projective models
all have genus greater than one by Riemann–Hurwitz.
[Faltings' theorem, Satz 7](https://math.uchicago.edu/~drinfeld/Deligne%27s_conjecture_Manin_conf/Faltings_argument/Faltings.pdf#page=17)
now gives finiteness of the exceptional rational \(u\).

This proof concerns the function field before specializing
\(t\). The existence question in integers still requires
finding an actual specialization.
