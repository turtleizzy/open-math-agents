# An exact integer coefficient test for three cubes

[The target theorem](Dec30FormTarget.lean) refers by type to
the signed conjecture in Formal Conjectures. It gives an equivalent
existence problem. The equivalence and all the steps below are proved
in Lean. Solving the existence problem for arbitrary admissible
integers is still open.

## The two polynomials

Fix an integer \(m\). Take seven integer variables \(a,b,c,p,q,r,s\).
Write
\[
 A=\begin{pmatrix}m&1&0\\1&a&b\\0&b&c\end{pmatrix},\quad
 B=\begin{pmatrix}1&a&b\\a&p&q\\b&q&r\end{pmatrix},\quad
 C=\begin{pmatrix}0&b&c\\b&q&r\\c&r&s\end{pmatrix}.
\]
Put \(t=\det A=m(ac-b^2)-c\), and form
\[
 K=(BA^\# C-CA^\# B)_{23},
\]
using one-based indices and the adjugate. With \(N=A^\# B\),
\(P=A^\# C\), the binary cubic
\[
 J(y,z)=N_{32}y^3+(2N_{33}-N_{22})y^2z
             +(P_{33}-2N_{23})yz^2-P_{23}z^3
\]
has discriminant \(D\). For \(A_0y^3+B_0y^2z+C_0yz^2+D_0z^3\)
our discriminant is
\(B_0^2C_0^2-4A_0C_0^3-4B_0^3D_0-27A_0^2D_0^2+
18A_0B_0C_0D_0\).

[The explicit polynomials](Dec30FormSextic.lean) include an integral
sextic \(S\) and a cofactor satisfying
\[
                 D=t^2 S + K\cdot\mathrm{cofactor}.
\]
The identity is polynomial, so it remains true when \(t=0\).
The quartic \(K\) has degree at most one in each of \(m,p,s\)
separately, and \(S\) has degree at most two in each of them.

Call \(m\) good if these seven integers can be chosen to satisfy
\[
                       t\ne0,\qquad K=0,\qquad S=1.             \tag{1}
\]
Equivalently one can require \(K=0\) and \(0<D<2t^2\), by integrality
of \(S\). [Either test](Dec30FormChart.lean) produces three cubes.

**Pointwise theorem.** An integer \(n\) is a sum of three integer
cubes if and only if it is a sum of two integer cubes or
\(n=d^3m\) with \(d>0\) an integer and \(m\) good.
In particular if \(n\) is cube-free and fails the two-cube test then
the coefficient test is exact with \(m=n\).

## From coefficients to a triple

We use the [integral Hessian descent](Dec29ICNHessian.md).
The following calculation completes its binary discriminant test
in Lean. It applies to any symmetric integral tensor \(T=(A,B,C)\)
of order three in dimension three, without a prescribed first row.

[Symmetry](Dec30FormTest.lean) implies that \(BA^\# C\) and
\(CA^\# B\) are transposes and have the same first row and column.
Consequently \(K=0\) makes \(N,P\) commute.
[Their shape](Dec30FormBlocks.lean), using fresh names for the
entries, is
\[
 N=\begin{pmatrix}0&u&v\\ t&i&d\\0&e&f\end{pmatrix},
 \qquad P=\begin{pmatrix}0&v&w\\0&d&h\\t&f&j\end{pmatrix}.
\]
Put \(b'=2f-i,\ c'=j-2d\). Three entries of the commutator determine
\(tu,tv,tw\). [Substitution](Dec30FormNorm.lean) gives
\[
 t^2 \det(xA+yB+zC)=\det(txI+yN+zP)=
 R(tx+fy+dz,y,z),
\]
where \(R\) is the monic cubic in the first variable defined as
`prodForm` in [the splitting calculation](Dec30FormSplit.lean),
with parameters \(e,b',c',h\).

When \(D=t^2>0\) and \(e\ne0\), the polynomial
\(eX^3+b'X^2+c'X-h\) has [three real roots](Dec30FormRoots.lean).
For roots \(\alpha,\beta,\gamma\), the cyclic product of
\[
                   X+e\alpha y+e\beta\gamma z
\]
is \(R(X,y,z)\), with squared determinant \(D\).
When \(e=0\) one factor is \(X-b'y\), and the other two factors
come from the quadratic with sum \(c'\) and product \(-b'h\).
After substitution and division of one row by \(t^2\), the determinant
of the three real linear forms has [absolute value one](Dec30FormReal.lean).
[Descent](Dec29ICNHessian.lean) now gives an integral unimodular
diagonalization. Its first column supplies the desired triple.

## From a triple to coefficients

For a nonzero triple first remove its positive common divisor and
call the primitive column \(X\). If any coordinate vanishes, the
original integer already passes the two-cube test. Otherwise we
complete \(X\) to a determinant-one basis \((X,U,W)\) with
\[
          J_X U=1,\qquad J_X W=0,\qquad
          J_X=(X_1^2,X_2^2,X_3^2).
\]
Here \(J_X\) is a row. [Primitivity](Dec30FormPrimitive.lean)
of this row follows by taking the fourth power of a Bézout identity
for \(X\). [First change the last two columns](Dec30FormAdapt.lean)
by a determinant-one matrix to obtain their pairings \((g,0)\).
Adding \(X\) to the last column gives \((g,m)\), where
\(m=\sum X_i^3\). These are coprime since the row is primitive and
the basis is unimodular. A second change gives the required pairings.

Write \(L=(X,U,W)\), and take
\(T_i=L^t\operatorname{diag}(L_{\cdot i})L\).
The first row of \(T_1\) is now \((m,1,0)\).
The pivot determinant is \(t=X_1X_2X_3\ne0\).
Put \(E=\operatorname{diag}(X)^\#L\).
[Direct multiplication](Dec30FormBasis.lean) gives \(K=0\), and
\(M_i=T_1^\# T_i=L^{-1}\operatorname{diag}(E_{\cdot i})L\).
Thus [the trace pairing](Dec30FormNecessary.lean)
\((\operatorname{tr}M_iM_j)_{ij}\) is \(E^tE\) and has
determinant \(t^4\).
[The block calculation](Dec30FormTrace.lean) for a commuting pair
gives the same determinant as \(t^2D\).
Cancelling \(t^2\) twice [proves (1)](Dec30FormBuild.lean).
This establishes the converse including all signs.
