# Odd products of discriminants at a variable level

Let \(R\) be an integrally closed domain of characteristic zero, with \(R/3R=\mathbb F_3\). Let \(t\in R[T]\) satisfy \(t(0)\equiv t'(0)\equiv 1\bmod3\). At the level \(n=3t\), consider polynomial rows
\[
 4x^3+d^3+3dv=12t,\qquad x,d,v\in R[T].
\]
For an actual triple, \(d=y+z\) and \(v=(y-z)^2\). Even if we relax this last requirement, **the product of any odd number of such \(v\)'s cannot be a square in the fraction field of \(R[T]\)**. This includes \(R=\mathbb Z,\ t=1+T\).

Reduce the equation modulo 3. Then \(x+d=0\) in \(\mathbb F_3[T]\), so \(x=-d+3w\) over \(R\). After substituting, dividing by 3 and reducing again we get
\[
 -d^3+dv=t.
\]
For constant and linear coefficients this reads
\[
 d_0(v_0-d_0^2)=1,\qquad d_1v_0+d_0v_1=1.
\]
If \(d_0=1\) then \(v_0=-1\). If \(d_0=-1\) then \(v_0=0,\ v_1=-1\). The [first nonzero coefficient](Dec26QuadChar.lean) of the reduced polynomial is always \(-1\), and it is multiplicative. An odd product therefore has this same coefficient. A square root in the fraction field would be polynomial by integral closure. Its reduction cannot square to a polynomial whose first nonzero coefficient is \(-1\). See [the Lean proof](Dec26QuadProduct.lean).

This restriction concerns uniform polynomial formulas. Specializing the level at an integer loses the linear coefficient condition. In particular the theorem poses no obstruction to the triple \((1,1,1)\) at \(n=3\).
