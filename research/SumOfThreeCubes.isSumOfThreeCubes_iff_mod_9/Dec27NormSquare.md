# A fixed parameter and a restriction on its image

Set \(U=S-z\). For integers \(a,b,c,d\) put
\[
\begin{aligned}
 j&=bc-ad,& m&=(a-c)S+3cz,\\
 f(a,c)&=a^3-6a^2c-4c^3,&
 g(a,c)&=(5S+3z)a^3+3Sac^2+(S-3z)c^3,\\
 D&=n(2b^2+d^2)-am.
\end{aligned}
\]
Suppose that
\[
 f(a,c)+nf(b,d)=3jm,\qquad g(a,c)+ng(b,d)=-3n(b+2d)j.
\]
If \(jD(c^3+nd^3)\ne0\), \(3DU\) is a square and \(U\mid n-z^3\), then \(n\) is a sum of three signed integer cubes. [Lean theorem](Dec27NormSquareFrame.lean)

For instance take \(n=69,\ S=3,\ z=-4,\ (a,b,c,d)=(9,1,-6,4)\). This gives \(U=7,\ j=-42,\ D=189,\ 3DU=63^2\), and the pair is \(5,2\).

The proof uses a [cubic identity](Dec27NormSquare.lean) in the coefficients of a pure cubic algebra element and its adjugate. Write \(\theta^3=n\) and use \((a+b\theta)/(c+d\theta)\). The [coefficient formulas](Dec27NormSquareMob.lean) and the [extraction theorem](Dec27NormSquareTest.lean) recover \(U,z\) and prove integrality.

## Failure for a prescribed triple

Consider \(50681=1^3+3^3+37^3=59\cdot859\), with \(S=41\). For each \(z\in\{1,3,37\}\), \(g\) has no nontrivial zero over \(\mathbb F_{59}\). In the second equation this forces \(59\mid a,c\). Since 59 divides the level just once and now divides \(j\), it follows that \(59\mid g(b,d)\), and hence \(59\mid b,d\). Dividing through by \(59^3\) gives the same equation again. The [formal descent](Dec27NormSquareLimit.lean) uses induction on \(|j|\) to conclude \(j=0\).

This excludes all orders of the displayed triple from this particular construction. It gives no exclusion of a level from the three-cubes problem.

## Relation to the variable family

In the [binary identity](Dec27Binary.md) before its row change, set \(t=2\) and
\[
   x=a-c,\quad y=a+2c,\quad p=b-d,\quad q=b+2d.
\]
Then \(\delta=3j,\ F=3(f(a,c)+nf(b,d))\). The expression \(GU+Hz+n\delta B\) becomes \(144(g(a,c)+ng(b,d)+3n(b+2d)j)\) and the bracket in the formula for the denominator becomes \(144D\). This comparison is by direct expansion. Varying \(t\) gives the [local lifts for all powers of 59](Dec27Binary59.lean).
