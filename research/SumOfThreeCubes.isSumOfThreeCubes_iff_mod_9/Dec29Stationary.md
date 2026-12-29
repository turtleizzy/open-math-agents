# Short representatives in every translated box at powers of three

Put \(F(x,y,z)=x^3+y^3+z^3\). The [Lean criterion](Dec29StationaryCriterion.lean)
for a signed integer \(n\) is
\[
 n\not\equiv\pm4\bmod 9
 \quad\Longleftrightarrow\quad
 \forall j\ge 1,\ \forall A\in\mathbb Z^3,\ \exists X\in\mathbb Z^3,\quad
 F(X)\equiv n\bmod 3^{7j+1},\quad
 \|X-A\|_\infty<310001\cdot3^{4j}.
\]
In particular there are representatives in every translated box of
radius \(O(q^{4/7})\) for every power \(q\) of three. Round the exponent
up to the next \(7j+1\) and reduce the congruence. The constant is absolute.

There are sharper versions.

* For \(n\equiv\pm3\bmod9\) the [radius](Dec29StationaryHard.lean)
  can be taken to be \(177\cdot 3^{4j}\), with non-strict inequality.
  One can even arrange \(v_3(n-F(X))=7j+1\).
* For \(n\equiv0,\pm1,\pm2\bmod9\), the
  [uniform bound](Dec29StationaryUniform.lean) is
  \(\|X-A\|_\infty<310001\cdot3^k\) modulo \(3^{2k}\) for every \(k\ge0\).
  This gives exponent \(1/2\), even for levels divisible by high powers
  of three.

These bounds concern existence. The construction gives no asymptotic
count of representatives in a box.

## Two tangent directions

Take \(n=3m\) with \(m\equiv1\bmod3\), using negation for the other sign.
Choose \(c=1,4,7\) so that \(U=(2+c^3)/3\equiv m\bmod9\).
Put \(P=3^j\). Use the three columns
\[
 (1,1,c),\qquad (1,-1,0),\qquad (c^2,c^2,-2)
\]
with coefficients \(r,P^2t,P^3v\), respectively. The last two columns
are tangent to the cubic level through the first and are orthogonal
for its Hessian. Hence the expansion starts with three separate terms,
\[
 F(X)=3Ur^3+6rt^2P^4+18cUrv^2P^6+
                 6c^2t^2vP^7+(2c^6-8)v^3P^9.                     \tag{1}
\]

For a center \(A=(A_1,A_2,A_3)\), the centers in this basis are
\[
 r_0=\frac{A_1+A_2+c^2 A_3}{3U},\qquad
 t_0=\frac{A_1-A_2}{2},\qquad
 v_0=\frac{c(A_1+A_2)-2A_3}{6U}.
\]
The [successive choices](Dec29StationaryThree.lean) give
\[
 \begin{aligned}
 m-2P^4&=Ur^3+9P^4 w,\\
 2+9w-6cUP^2&=2rt^2+9P^2 a,\\
 2cU+3a&=2cUrv^2+3P q.
 \end{aligned}
\]
Here \(r,t,v\equiv1\bmod3\). For the first equation the initial
condition is modulo nine, for each of the others it is modulo three.
The subtractions on the left ensure the next initial condition.

For clarity the [scalar lifting argument](Dec29StationaryLift.lean)
restricts the variable to \(1+3u\), and divides the change from \(u=0\)
by nine for a unit cube term or three for a unit square term. The
resulting integer polynomial has unit derivative constant modulo three,
and is linear modulo three. A root lifts by one digit at each step.
Working modulo \(3^k\) after division, an interval of length \(3^{k+1}\)
in the original variable always contains a representative.
It follows that the errors in \(r,P^2t,P^3v\) are at most \(3P^4,9P^4,3P^4\).
This gives the stated bound by the triangle inequality.

Substitution into (1) yields the [exact last digit](Dec29StationaryFrame.lean)
\[
 \frac{n-F(X)}{3P^7}
   =9q-2c^2t^2v-3(2c^6-8)v^3(P/3)^2\equiv1\bmod3.
\]

## A vanishing third coordinate at the initial point

Use the columns \((1,b,0),(b^2,-1,0),(0,0,1)\). Write
\[
 n=E m,\quad 1+b^3=EU,\quad m\equiv U\bmod9,\quad
 b=g d,\quad E(3g)L=729.
\]
Here \(g=1,3\), \(3\nmid Ud\), and \(L\) is a positive power of three.
The [finite choices](Dec29StationaryShape.lean), up to negating \(n\), are

| \(E\) | \(b\) |
|---|---|
| 1 | 3, 1 |
| 9 | 2, 23, 11 |
| 27 | 8, 17, 35 |
| 81 | 26, 53, 107 |

These cover the stated five residues except for \(243\mid n\).
At the arguments \(r+b^2P^2t,br-P^2t,9P^2v\) we get
\[
 F(X)=EU(r^3+3brP^4t^2+(b^3-1)P^6t^3)+729P^6v^3 .
\]
With \(j\ge2\), put \(i=3/g\), \(f=P^2/(9g)\). The
[three lifts](Dec29StationaryBinary.lean) are
\[
 \begin{aligned}
 m-3gP^4dU&=Ur^3+27P^4w,\\
 dU+3iw-LP^2&=dUrt^2+3(b^3-1)Uf t^3+9LP^2a,\\
 1+9a-9P^2&=v^3+27P^2q.
 \end{aligned}
\]
The middle polynomial has the same lifting property as the square.
Now \(n-F(X)=6561P^8(1+3q)\). The errors in the three coefficients
of the basis are at most \(9P^4,9LP^4,81P^4\). Since \(b^2 L\le34347\),
the [output radius](Dec29StationaryBox.lean) is at most \(310000 P^4\).

For precision \(3^{2k}\) use \(j=\max(2,\lfloor k/4\rfloor)\).
When \(k<8\) just reduce each coordinate into an interval of length
\(3^{2k}\) at its center. Finally if \(243\mid n\) and \(k>0\),
apply induction at \(n/27\equiv0\bmod9\) and \(k-1\) using the floors
of the centers divided by three. Multiply the outputs by three.
The strict radius inequality absorbs the rounding of the centers.

## Remaining gap

The converse of the criterion follows at once by reduction modulo nine.
The small representatives do not give \(F(X)=n\). Even at the origin
a direct size argument for equality would need radius smaller than
\(((q-|n|)/3)^{1/3}\) when \(q>|n|\). In fact the exact last digit in
the first construction forces a nonzero residual at every step.
