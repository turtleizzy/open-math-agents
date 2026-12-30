# Why a shift by three is forced on a plane

Put \(s=y+z\) and use the [deformation](Dec30QCPiv.md)
\[
 F_j(x,y,z)=x^3+y^3+z^3-3j(y+z)(x^2-xz+z^2).
\]
Say that \((x,y,z)\) has a companion at integer shift \(h\) if some
\(u\in\mathbb Z\) gives
\[
           F_1(x+hs,u,s-u)=F_0(x,y,z).
\]
This is the move along which the first norm factor \(A\) can stay
fixed in [a passing frame](Dec30QCSft.md).

**Classification.** Let \(P,Q\in\mathbb Z^3\), with the linear
forms \(x,s\) independent on their span. If every integer combination
of \(P,Q\) has a companion for a fixed \(h\), then **\(h=3\)**.
No assumption about linear dependence of the companion on the inputs
is needed. At \(h=3\), after possibly swapping \(y,z\), every such
plane is a substitution in an explicit family of rational slopes.
If the determinant in \(x,s\) is squarefree, the slope is integral
and the three-cube form is exactly a substitution in the
[locally complete family](Dec30QCSft.md).

Even a single primitive parameter pair with a sufficiently large
shifted coordinate and \(s\ne0\) forces \(h=3\) and the proportionality
of linear forms below. These statements concern the existence of
companions on a plane. The three-cube problem at an arbitrary fixed
level remains open.

## A quadratic and a fixed divisor

Write \(l=h-1,\ T_l=x+ls,\ H_l=(l^3-2)s^2+3yz\). Then
\[
 F_0(x,y,z)-F_1(x+hs,u,s-u)=s(3T_l(u-lx)-H_l).
\]
The [test](Dec30QCSplGap.lean) is \(s=0\) or \(3T_l\mid H_l\).
For a single point at a level divisible by 6 and divisible by neither
8 nor 9, [reduction at two and three](Dec30QCSplRam.lean) already
forces \(h\equiv3\bmod6\).

Take \(W=T_l(Q)P-T_l(P)Q\) and
\(D=s(P)x(Q)-s(Q)x(P)\ne0\). Thus \(s(W)=D\) and \(T_l(W)=0\).
A companion at \(W\) gives \(H_l(W)=0\). Equivalently
\[
             (4l^3-5)s(W)^2=3(y(W)-z(W))^2.                    \tag{1}
\]
Reducing the fraction on the right shows that the squared denominator
divides 3. The integer equation
\[
                         4l^3-3q^2=5                           \tag{2}
\]
has only \(l=2,\ q=\pm3\), as proved below. It follows that
\(x(W)+y(W)=0\) or \(x(W)+z(W)=0\). In other words one of these
linear forms is proportional to \(T_2\).

More generally suppose \(R=pP+wQ\) has a companion, \(s(R)\ne0\).
For any integers \(a,b\) one has
\[
 (ap+bw)W\equiv(aT_l(Q)-bT_l(P))R \pmod{T_l(R)}.
\]
Since \(T_l(R)\mid H_l(R)\), this proves the
[fixed divisor bound](Dec30QCSplResultant.lean)
\[
             T_l(R)\mid\gcd(p,w)^2 H_l(W).
\]
In particular, for coprime parameters and \(H_l(W)\ne0\) the
allowed points lie on the finitely many parallel lines where
\(T_l(R)\) is a signed divisor of \(H_l(W)\). A primitive point with
\(|T_l(R)|>|H_l(W)|\) forces (1) even if no condition was imposed at
the kernel vector.

## The rational slope and its exact lattice

At \(l=2\) put \(T=T_2,\ A=x+y,\ B=x+z\). Here \(A,B\) denote
ordinary integers. The single test is \(s=0\) or \(T\mid AB\).
After swapping the last two coordinates if needed,
\(A\) is proportional to \(T\). Write \(A=(i/j)T\) with
\(j\ne0,\ (i,j)=1\).

The [exact coefficient test](Dec30QCSplIndex.lean) on each of \(P,Q\)
is that \(T=jm,\ A=im,\ j\mid B\) for some integer \(m\).
To see why the last condition is necessary, one can test just four
vectors. Test \(W\), then each \(V=P,Q,P+Q\), replacing \(V\)
by \(V+T(V)W\) if \(s(V)=0\). Whenever \(T(V)\ne0\) this gives
\(T(V)\mid A(V)B(V)\), including when a replacement was made.
Thus \(j\mid B(V)\) at every such \(V\). At most one of the first
two columns has \(T(V)=0\), and then the sum supplies its missing
divisibility. Conversely the coefficient test gives the integral
quotient on every combination, including a witness when \(T=0\).
See [the four tests](Dec30QCSplPanel.lean) and
[reduced slopes](Dec30QCSplRate.lean).

Since \(A+B=2T-3s\), the lattice of possible projected pairs is
\[
           T=jm,\qquad im+3s\equiv0\bmod j.
\]
Choose \(d\) with \(id+3\equiv0\bmod j\). The full lattice has
\[
 \begin{aligned}
 m&=ds+jr,\\
 (x,y,z)&=(jm-2s,\ (i-j)m+2s,\ (j-i)m-s).
 \end{aligned}                                                   \tag{3}
\]
The [two columns](Dec30QCSplSharp.lean) from \((s,r)=(1,0),(0,1)\)
have determinant \(j^2\) in the above convention. Every chart at
slope \(i/j\) lies inside this lattice. In particular \(j^2\mid D\),
and this bound is attained for every reduced slope. At
[squarefree determinant](Dec30QCSplIntegral.lean) take \(j=1\).
Then \(x^3+y^3+z^3=G_i(T,s)\).

## Elementary descent for (2)

Use \(\delta^2=\delta-4\), so
\(N(a+b\delta)=a^2+ab+4b^2\). From (2), \(l>0\), \(q\) is odd
and \((q,l)=1\) since the square of a common divisor divides 5.
Set
\[
       \alpha=c+q\delta,\quad c=(5-q)/2,\qquad N\alpha=5l^3.
\]
Choose \(r\) with \(qr\equiv c\bmod l^3\). Then
\(r^2+r+4\equiv0\bmod l^3\). The lattice \(a=lx+ry,\ b=y\)
has norm divided by \(l\) equal to
\[
       lx^2+(2r+1)xy+\frac{r^2+r+4}{l}y^2 .
\]
Its discriminant is \(-15\). Every positive integral form
\([A,B,C]\) of that discriminant represents 1 or 5. Indeed reduce
\(B\) by a shear so \(-A\le B<A\). If \(A\ge3\), then
\(C\le(A^2+15)/(4A)<A\), so swap and continue. At \(A=1\)
take the first column. At \(A=2\), the form is \([2,\pm1,2]\)
and represents 5. In our case norm \(l\) would give
\(4l=(2a+b)^2+15b^2\), impossible modulo 5 by (2) and coprimality.
Thus there is \(\gamma=a+b\delta\) in the lattice of norm \(5l\).
See [reduction](Dec30QCSplReduce.lean),
[the initial norm](Dec30QCSplSeed.lean) and
[the lattice](Dec30QCSplLattice.lean).

Write \(\gamma^3=X+Y\delta\). Substitution of \(-r\) for \(\delta\)
works modulo \(l^3\), so \(X-rY\equiv(a-rb)^3\equiv0\bmod l^3\).
Both coefficients of
\[
       \gamma^3\bar\alpha=((c+q)X+4qY)+(cY-qX)\delta
\]
are divisible by \(l^3\). The quotient has norm \(625\).
For \(N(u+v\delta)=625\), write
\((2u+v)^2+15v^2=2500\). Reduction modulo 5 and then 25 forces
\(5\mid 2u+v,v\). Divide by 25 and repeat. It follows that \(v=0\)
and \(u=\pm25\). Hence the trace of \(\gamma^3\) is \(\pm25\).

Finally \(5\mid2a+b\) by the norm of \(\gamma\). Write \(2a+b=5m\).
Taking the trace gives
\[
        \pm25=(2a+b)((2a+b)^2-15l)=25m(5m^2-3l).
\]
Therefore \(m=\pm1\) and \(l=2\). See
[cubic division](Dec30QCSplCube.lean),
[the quotient norm](Dec30QCSplSmall.lean) and
[the trace](Dec30QCSplTrace.lean).

## Verification

Lean 4.33.1 checks the seventeen modules under
[Dec30QCSplFinal](Dec30QCSplFinal.lean). Outside this family the
direct imports are Dec30QCSftShift, Dec30QCSftBase and
Mathlib.Algebra.Squarefree.Basic. In ThreeCubesResearch.QC.Spl the
printed axioms of intercept, need_six, Row.unique_shift,
Row.four_iff, Row.slopes_iff, Row.whole_iff, Row.sharp, Row.contains,
Row.primitive and Row.large are among propext, Classical.choice and
Quot.sound.
