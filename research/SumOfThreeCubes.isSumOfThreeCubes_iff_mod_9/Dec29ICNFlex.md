# Simultaneous restrictions at two and three on rational sections

Let \(F(x,y,z)=x^3+y^3+z^3\). Suppose \((a,b,c)\) is an integer triple at
level \(n=F(a,b,c)\) and is the value at \(t=n\) of a triple of rational
functions over \(\mathbf Q\), regular there, with \(F=t\) identically.
Then there is a single cyclic permutation \((x,y,z)\) of \((a,b,c)\)
satisfying both implications
\[
 \begin{aligned}
 3\parallel n &\quad\Longrightarrow\quad x\equiv z\bmod 9,\\
 n=d^3\,2^k m,\quad d,m\in\mathbf Z,\quad 2\nmid m,\quad k\in\{1,2\}
 &\quad\Longrightarrow\quad 2\mid y.
 \end{aligned}
\]
In the second implication every nonzero \(n\) with \(v_2(n)\) prime to
three qualifies, by taking \(d=2^{\lfloor v_2(n)/3\rfloor}\).
This statement allows arbitrary degrees and poles away from \(t=n\).
It restricts the particular integer triple obtained. It does not exclude
other integer triples on the same level.

For example the triple \((1,4,-2)\) at 57 fails the first test for all
three choices. The triple \((-4,-1,5)\) at 60 passes each test in
isolation. The first test forces \(y=-1\), whereas the second forces
\(y=-4\), so it too is outside every such section.

## Two relative norms with the same mark

Let \(E=\mathbf Z[\omega]\), with \(\omega^2+\omega+1=0\), and
\(K=\mathbf Q(\omega)\). Use the norm polynomial
\[
 N_q(A,B,C)=A^3+qB^3+q^2C^3-3qABC
\]
of \(A+B\theta+C\theta^2\) with \(\theta^3=q\).
After clearing denominators and cancelling common factors, write the
section as \((X,Y,Z)/D\) with polynomial coordinates. At zero at least
one numerator vanishes by Fermat's theorem for exponent three, and all
three cannot vanish since \(F(X,Y,Z)=tD^3\). Rotate to make \(Y(0)=0\).
This gives \(X(0)=-Z(0)\ne0\).

Both ratios
\[
                 \frac{x+\omega y}{x+y},\qquad
                 \frac{z+\omega y}{z+y}                              \tag{1}
\]
when defined are values of \(N_n\) over \(K\). More precisely each
numerator and denominator is a common scalar times two norm values.
For this use the [polynomial norm extraction](Dec29ICNSection.md)
over \(K\) for the triples \((X,Y,Z)\) and \((X,\omega Y,Z)\).
Their corresponding sums \(X+Y,X+\omega Y\) are each a constant times a
polynomial norm \(N_t\). Indeed if clearing the denominators over \(K\)
requires a further common cancellation, first perform that cancellation,
using the same factor on both triples. Its value at zero is nonzero.
For either primitive triple the three pair sums have product
\((S^3-tD^3)/3\) for \(S\) the total. A common prime of a pair sum
and \(D\) cannot divide either of the other two pair sums by primitivity.
It then occurs to multiplicity at least three in the first pair sum, so
a cube can be removed and \(S,D\) divided by that prime. When the pair
sum is coprime to \(D\), the residue of \(t\) modulo it has a cube root
\(S/D\), and the polynomial norm extraction applies. Since the two pair
sums agree at zero and \(N_0(A,B,C)=A^3\), the scalar can be made the
same. Evaluation at \(n\) and division by \(D(n)\) give the first
claim, and swapping \(X,Z\) gives the second.

## Integral norm arithmetic

If \(A,B\in E\), \(B\ne0\), are a common scalar times two norm values
over \(K\), multiplicativity and the adjugate formula give
\[
                    A s^3=B N_n(a,b,c)
\]
for \(a,b,c,s\in E,\ s\ne0\). Indeed the adjugate triple of
\((u,v,w)\) is \((u^2-nvw,nw^2-uv,v^2-uw)\) with norm \(N_n(u,v,w)^2\).
Divide by \(N_n(u,v,w)\) to invert a nonzero norm and then clear
denominators. Such norm equations for two pairs can be multiplied,
and the pairs with both entries nonzero can also be reversed.

Cube factors of the parameter can be removed by
\(N_{d^3q}(a,b,c)=N_q(a,db,d^2c)\). For a prime element \(p\) of \(E\)
and \(p\nmid u\), a square factor can be handled by
\[
              u^3 N_{p^2u}(a,b,c)=N_{p u^2}(ua,pu c,b).
\]
Thus for either parameter \(p u\) or \(p^2u\) we can use a parameter
\(p v\) with \(p\nmid v\). When \(p\nmid B\), we may also take \(p\nmid s\).
Otherwise \(p^3\mid N_{p v}(a,b,c)\) implies successively \(p\mid a,b,c\)
by reducing, dividing by \(p\), and repeating. Cancel the cube from
both sides, decreasing the positive absolute norm of \(s\).

## The wild unit calculation

Take \(\rho=1+2\omega\), with \(\rho^2=-3\) and \(E/(\rho)=\mathbf F_3\).
Suppose \(\rho\nmid Bv\) and
\[
       A s^3=B N_{\rho v}(a,b,c),\qquad \rho\nmid s .
\]
Then
\[
                  \rho^3\mid A-B\quad\Longrightarrow\quad
                  \rho^4\mid A-B.                                 \tag{2}
\]
Indeed the hypothesis gives \(N_{\rho v}(a,b,c)\equiv s^3\bmod\rho^3\),
hence \(a\equiv s\bmod\rho\). Write \(a=s+\rho h\). Then
\[
             a^3-s^3=\rho^3(h^3-s^2h-\rho s h^2)
\]
is divisible by \(\rho^4\), since \(s^2\equiv1\) and \(h^3\equiv h\)
modulo \(\rho\). The mixed term of the norm is divisible by \(\rho^3\).
Consequently \(\rho^3\mid N_{\rho v}(0,b,c)\), implying \(\rho\mid b,c\).
Now every term in \(N_{\rho v}(a,b,c)-a^3\) is divisible by \(\rho^4\),
which proves (2).

At \(3\parallel n\), the three coordinates are all congruent to the
same nonzero residue modulo three, by reduction of the cubes modulo
nine. Apply (2) to the quotient of the two ratios in (1), taking
\[
          A=(x+\omega y)(z+y),\qquad B=(z+\omega y)(x+y).
\]
Here \(\rho\nmid B\), and \(n=\rho^2(-n/3)\) allows the square-factor
change above. Since \(1-\omega=\rho\omega^2\), the difference
\[
                  A-B=(1-\omega)(x-z)y
\]
is divisible by \(\rho^3\). Thus \(9=\rho^4\) divides it. The coefficient
of \(\omega\) gives \(9\mid(x-z)y\), proving \(9\mid x-z\).

## The inert calculation

The ring \(E/(2)\) is the field of four elements, so all its nonzero
cubes are one. Suppose \(n=d^3\,2^k m\) as above and \(x+y\) is odd.
Apply the integral norm arithmetic to the first ratio in (1) at
\(p=2\). Modulo two its denominator and \(s^3\) are one, whereas the
norm reduces to \(a^3\), hence \(x+\omega y\) lies in \(\mathbf F_2\).
This forces \(2\mid y\). The same argument works if \(z+y\) is odd.
If both sums are even, \(x+y+z\equiv n\equiv0\bmod2\) implies \(2\mid y\)
as well.

## Lean verification

All steps of the simultaneous theorem and the two examples are checked
in namespace ThreeCubesResearch.ICN.Section.Flex. The formal statement
uses the explicit second hypothesis \(n=d^3\,2^k m\).
[Base](Dec29ICNFlexBase.lean), [Pair](Dec29ICNFlexPair.lean)
and [Mark](Dec29ICNFlexMark.lean) establish the two ratios.
[Clear](Dec29ICNFlexClear.lean) and [Unit](Dec29ICNFlexUnit.lean)
perform the denominator reduction. [Wild](Dec29ICNFlexWild.lean)
and [Ratio](Dec29ICNFlexRatio.lean) prove the implication at three.
[Two](Dec29ICNFlexTwo.lean) and [Level](Dec29ICNFlexLevel.lean)
complete the proof. The final theorems local_marks, missed57 and
missed60 use only propext, Classical.choice and Quot.sound.
