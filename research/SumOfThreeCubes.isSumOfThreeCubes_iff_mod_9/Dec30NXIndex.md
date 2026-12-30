# The exact integral lattice at a primitive flag

Use the [flag formulas](Dec30NXFlag.md), with \(T(p)=(X,Y,Z)\),
and assume \(v=(A,B,C)\) isotropic and \(D=3kG\ne0\).
The statements below hold for all primes, including the ones dividing
both quadratic factors and those dividing \(QB\).

* In the ordered lift one can insist that \(v\) be primitive over \(E\),
  at the cost of replacing the finite menu by
  \[
        Qp\le 2239488\,n^2 Q(NV)
  \]
  for some \(V\) on the same finite grid.
* Write \(c_v=\gcd(\ell_1,\ell_2,\ell_3)\) with
  \[
   \ell=\left(3(QA+k),\ QB+\mathrm{Tr}(A\bar C),\
                       QB+\mathrm{Tr}(\omega A\bar C)\right).
  \]
  For a primitive flag this normal is nonzero, \(c_v\mid D\),
  and the multipliers \(p\in E\) with \(D\mid T(p)\) form a rank-two
  sublattice of \(E\) of index \(|D|/c_v\).
  The corresponding triples \(T(p)/D\) run over the entire integral plane
  \(\ell\cdot x=0\), exactly once.
* The area identity
  \[
                  T(1)\times T(\omega)=-D\ell
  \]
  holds without primitivity, even when \(D=0\).

These are reductions. The requirement that a bounded multiplier in this
lattice produce the prescribed level \(n\) is open in general.

## Proof

Write \(v^*=(\bar A,\bar C,\bar B)\) and choose \(l\in E^3\) with
\(l\cdot v^*=1\) by primitivity. Define the integral linear form
\[
 \beta(x)=l\cdot(v\times M(x)v)=R\cdot x+\omega I\cdot x,
 \qquad R,I\in\mathbb Z^3
\]
with the matrix from the preceding note.
Directly \(v^*\cdot M(x)v=\ell\cdot x\) on the isotropic cone.
Hence for \(\ell\cdot x=0\),
\[
 v^*\times(v\times M(x)v)=0,\qquad
 v\times M(x)v=\beta(x)\,v^*.
\]
The second equality follows by applying the linear form \(l\) to the
cross relations. The original inversion gives \(T(\beta(x))=D x\).
Conversely the chart identity gives \(\beta(T(p))=Dp\) for every \(p\).

The area identity follows by expansion with the quadratic isotropy
relation. Pairing it with \(R\times I\) gives
\[
             \ell\cdot(R\times I)=-D.
\]
Indeed the pairing on the left of the area identity is \(D^2\), by
\(\beta(T(1))=D\) and \(\beta(T(\omega))=D\omega\).
Taking its cross product with \(I\) and with \(R\) gives the cofactor
formula
\[
              T(p)=\ell\times(p_0 I-p_1 R),\qquad p=p_0+\omega p_1.
\]
This proves the assertions about the plane and uniqueness.

Choose \(u,w\in\mathbb Z^3\) with \(u\times w=\ell/c_v\).
For instance write \(\ell/c_v=(a,b,c)\). If
\(d=\gcd(a,b)>0\), choose \(a r+b s=d\), then use
\(u=(b/d,-a/d,0),\ w=(cr,cs,-d)\).
For \(a=b=0\) use \(u=(1,0,0),\ w=(0,c,0)\).
As the cross product is primitive, the two vectors extend to a unimodular
basis, hence span the integral plane. The lattice has basis
\(\beta(u),\beta(w)\), with signed determinant
\[
       (u\times w)\cdot(R\times I)=-D/c_v .
\]
This proves the index and is also a membership test.

Finally, suppose the original lift gives a nonprimitive vector \(d v\),
where \(v\) is now primitive, and multiplier \(p_0\in E\).
The cross relation gives \(d^2\beta(x)=\bar d p_0\).
Set \(p=\beta(x)\), so \(Qd\,Qp=Qp_0\).
Isotropy and nonvanishing descend since the quadratic forms scale by \(Qd\).
Thus the weaker finite menu stated at the start works for the primitive lift.
This also preserves all the comparisons in the paper scale argument,
since \(Qd\le Qp_0\) for a noncube represented by a nonzero triple.

## Lean

The Lean files have the prefix Dec30NX and namespace ThreeCubesResearch.NX.

* Quotient proves the level cancellation and the linear formula for its
  auxiliary parameter from the preceding note.
* Area and Normal prove the area identity over a general ring and in the
  integral coordinates. Plane proves the extraction of the coefficient
  on the integral plane.
* Det and Cofactor prove the determinant, the cofactor formula and
  the integral image assertion.
* Primitive and Compress prove the primitive lift with the explicit bound.
* Basis and Lattice construct the two generators and compute their
  determinant. Index proves the index as the cardinality of the quotient
  of the integer lattice in two coordinates.

The arithmetic claims above have been checked with the printed axioms
among propext, Classical.choice and Quot.sound. The discussion of scale
in the preceding note remains a paper argument.
