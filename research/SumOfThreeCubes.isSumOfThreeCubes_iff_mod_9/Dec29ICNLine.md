# A split point gives a diagonal plane of rank at least two

Fix a noncube integer \(n\not\equiv4,5\bmod9\). A primitive pair
\(u,v\in\mathbf Z\) defines a plane on the level \(n\) by
\((x,y,z)=(bu,bv,a)\). Write \(m=u^3+v^3\). Its projective curve is
\[
                  D:\quad a^3+m b^3=n d^3.                         \tag{1}
\]
For a rational point on \(D\) the exact denominator of the triple
is \(|d|\) in primitive integral coordinates.

**Theorem on paper.** There are infinitely many primes \(\ell\) with
distinct such planes, each having three distinct collinear rational
points \(P_1,P_2,P_3\). Their Jacobian has rational rank at least
two. In fact for any \(i\ne j\) the two classes
\[
                 {\cal H}-3[P_i],\qquad [P_j]-[P_i]                 \tag{2}
\]
are independent, where \({\cal H}\) is the hyperplane class.
The exact denominators \(d_i>0\) of the three triples satisfy
\[
 \begin{gathered}
       d_i\asymp\ell^4,\qquad |u|,|v|\asymp\ell^3,\qquad
       \ell\parallel d_i,\qquad (d_i,d_j)\in\{\ell,3\ell\},\\
 (d_1,d_2,d_3)=
       \begin{cases}
          3\ell & v_3(n)=2,\\
          \ell & v_3(n)\ne2 .
       \end{cases}
 \end{gathered}                                                   \tag{3}
\]
At least \(\gg_{n,\epsilon} B^{2/3-\epsilon}\) distinct such
primes and planes occur for \(\ell\le B\), for any \(\epsilon>0\)
and sufficiently large \(B\).

For \(v_3(n)\ne2\), equation (1) with \(d=1\) is soluble in
every \(\mathbf Z_p\). In the case \(v_3(n)=2\) there are still
integral points at every prime except three, where these particular
planes fail. In all cases the points generated from the three marks
by rational chords and tangents have denominator divisible by
\(\ell\). Thus the two independent classes do not suffice to obtain
global integrality by that operation. An integral pair \((a,b)\) on
any one plane would give a solution in integers to the original
problem.

The [primitive diagonal construction](Dec29ICNDiagonal.md) gives
a local unit condition on \(b\) for all levels, with one guaranteed
independent class. The move below uses the
[split model](Dec29AGISplitChart.md), the
[conic identity for two equal values](inert_cube_class_coordinate_change.md)
and the deformation and prime-values method of
[the prime pair-sum construction](Dec29AGIPfaff.md).

## The line

Write \(n=s^3 n_0\), with \(s\) a signed power of three and
\(v_3(n_0)\in\{0,1,2\}\). Choose the sign so \(n_0\) is congruent
to \(1,-2,3,4\) or \(0\bmod9\). For the moment work at \(n_0\).
Take a point \((A,B,C,H)\) on the smooth cubic surface
\[
       S:\quad AB(A+B)=C^3+n_0H^3 .
\]
For use throughout set
\[
 \begin{aligned}
 R&=-A-B,& Q&=A^2+AB+B^2,&\Delta&=(A-B)(2A+B)(A+2B),\\
 N&=n_0H^3,& E&=N+C^3,& W&=N-C^3,\qquad Y=Q^3-27NC^3,\\
 U&=A^3-3A^2B-6AB^2-B^3+9C^3,\\
 V&=-A^3-6A^2B-3AB^2+B^3+9C^3.
 \end{aligned}
\]
Then \(U+V=-9W,\ U-V=\Delta,\ \Delta^2=4Q^3-27E^2\), and
\[
             \Delta^2+27W^2=4Y,\qquad M=U^3+V^3=-27WY .
\]
For \(J=A,B,R\) put
\[
 Z_J=-3C(QJ-3N),\qquad D_J=-3H(QJ-3C^3).
\]
The identity
\[
 Z_J^3+M J^3-n_0D_J^3
       =729NC^3W(J-A)(J-B)(J-R)                                  \tag{4}
\]
holds as an identity in \(J\), as does
\(CN D_J-HC^3 Z_J=-3CHQW J\).
Thus the three tuples \((JU,JV,Z_J,D_J)\) give collinear
points at level \(n_0\). Another useful identity is
\[
               Z_i D_j-Z_j D_i=27CHQW(i-j).                      \tag{5}
\]
The notation in (5) uses the values of \(J\) themselves as indices.
The [Lean verification](Dec29ICNLine.lean) includes the three
substitutions in (4).

For integral inputs set \(g=(U,V)>0\) and \(u=U/g,\ v=V/g\).
The final three points in (1) are
\[
                     [sZ_J:s g J:D_J].                           \tag{6}
\]
All inputs used below avoid zeros of \(CHQW\Delta\).

## A witness to independence

It will suffice to arrange a single prime \(p\) with
\[
           p\parallel Y,\qquad p\nmid 6nCHQW.                     \tag{7}
\]
Indeed \(p\parallel M,\ p\nmid g,\ p\parallel m\), and
\(\Delta^2\equiv-27W^2\ne0\bmod p\). The three values of \(J\)
are distinct modulo \(p\). Each \(D_J\) is a unit at \(p\).
Otherwise (4) implies \(Z_J=0\bmod p\), contradicting (5).
Consequently \(sZ_J/D_J\) gives three different cube roots of \(n\)
modulo \(p\), again by (5).
[Finite-field calculation](Dec29ICNLineLabel.lean)

For any rational point on (1) in primitive coordinates, both \(a,d\)
are units at \(p\). If either vanished modulo \(p\), so would the
other, contradicting \(p\parallel m\) and primitivity. Hence
\(\lambda(P)=a/d\bmod p\) is always defined. For any three collinear
rational points counted with multiplicity, their three labels multiply
to \(n\bmod p\). If all labels agree this is immediate. Otherwise the
line can be written \(b=\alpha a+\beta d\) with \(\alpha,\beta\)
integral at \(p\), by solving with two different labels. After
substitution in (1) the leading coefficient in \(a/d\) is a unit
and the polynomial reduces to \(T^3-n\), proving the product formula.

Using \(P_i\) as origin, the quotient
\(\lambda(P)/\lambda(P_i)\) gives a homomorphism from the rational
Jacobian to \(\mu_3(\mathbf F_p)\). Indeed the residual point of the
line through two points, followed by the residual point of the line
through it and \(P_i\), gives the sum. The character is nontrivial
on \([P_j]-[P_i]\), and kills \({\cal H}-3[P_i]\) since the three
marks are collinear. The latter class is not three times a rational
class. Otherwise the degree-one class obtained by adding \([P_i]\)
to that rational third would give a rational flex by Riemann–Roch
and the complete plane linear series. The flexes on (1) have a zero
coordinate by the Hessian determinant, and none is rational, by the
noncube hypothesis and (7).

There is also no nontrivial rational three-torsion on the Jacobian.
Translation by such an element preserves \({\cal H}\), so induces
a projective linear automorphism of order three over \(\mathbf Q\).
It preserves the Hessian triangle, hence is monomial. A diagonal
one would be scalar since the only rational cube root of unity is 1.
A three-cycle would make the three successive ratios of coefficients
in \((1,m,-n)\) equal modulo cubes. Their valuations at \(p\)
modulo three are different.

These facts prove the independence claim. In any integral relation
between the classes in (2), the character forces the second
coefficient to be a multiple of three. The first then is too by
nondivisibility. Divide the relation by three, possible by the
absence of three-torsion, and descend.
[Lean group lemma](Dec29ICNLineRank.lean)

## Geometry of the prime witness

Let \(P\) be a rational center on \(S\) with \(CH\Delta\ne0\).
Then \(E\ne0,\ Y\ne0\), since \(n_0\) is a noncube. For a tangent
direction \(L\) define
\[
 \begin{aligned}
 G(A,B,C,H)&=AB(A+B)-n_0 H^3-C^3,\\
 G(tP+rL)&=t^3G(P)+t^2r\,G_1(P,L)+tr^2\,G_1(L,P)+r^3 G(L),\\
 \Psi_P(L)&=G(L)P-G_1(L,P)L,\qquad G_1(P,L)=0.
 \end{aligned}
\]
This map is invariant under adding a multiple of \(P\) to \(L\).
Work on the projective line of tangent directions modulo \(P\).
[Lean tangent formulas](Dec29ICNLineTangent.lean)

Take a primitive cube root of unity \(\omega\), put \(j=1+2\omega\)
and \(\theta^3=n_0\), and use coordinates
\[
     x=A-\omega B,\quad y=-A+\omega^2 B,\quad
     z=-jC,\quad w=-j\theta H .
\]
Then \(S\) becomes \(x^3+y^3+z^3+w^3=0\), with
\[
                 Y=-(x^3+z^3)(y^3+z^3).
\]
[Lean factorization](Dec29ICNLineFactor.lean)
The three pairings of coordinates and the nine choices of cube
roots of unity in each pairing give the 27 lines on a smooth cubic
surface. The nine lines of the pairing \(xy,zw\) are \(E=0\).
The two other sets of nine lines constitute \(Y=0\).
In particular \(P\) is on none of these lines. Its plane tangent
section is irreducible, since a reducible section singular at \(P\)
would have a line through \(P\). The tangent cubic map is base-point-free
over the algebraic closure, since a base point requires \(G(L)=
G_1(L,P)=0\), giving a line through \(P\). It is birational to the
section by projection from \(P\), with an inverse at all points of
the section away from \(P\).

All 18 lines of \(Y=0\) meet the tangent plane transversely in
distinct points outside \(CHQW=0\). To see this, use a line
\(x=-\eta z,\ y=-\xi w\) with \(\eta^3=\xi^3=1\). The tangent
plane at the center cuts out
\[
       (z_P^2-\eta x_P^2)z+(w_P^2-\xi y_P^2)w=0 .
\]
The first coefficient lies in \(\mathbf Q(\omega)\) and is nonzero.
Otherwise \(x_P\) is a root of unity times \(jC_P\), forcing
\(x_P^3=\pm j^3 C_P^3\). In that case \(x_P^3\) is purely imaginary,
so \(y_P^3=-\overline{x_P}^3=x_P^3\), contrary to
\(x_P^3-y_P^3=\Delta_P\ne0\).
The second coefficient is outside \(\mathbf Q(\omega)\), by
noncubicity of \(n_0\) and \(H_P\ne0\). Hence the intersection has
nonzero \(z,w\) and \(z/w\notin\mathbf Q(\omega)\).
In particular all four coordinates there are nonzero. Such a
point is not on another line, and \(CHQW\ne0\) there. The same
proof with \(x,y\) interchanged applies to the other pairing.
This proves that \(Y\) on the direction line has 18 distinct
geometric zeros.

## A simultaneous center

We describe the local and global choices carefully because local control
of \(H\) alone would leave a possible common denominator away from
\(\ell\). We want one primitive integral center \(P\) with
\(CH\Delta\ne0\), avoiding the following finite geometric set at
every prime outside \(6n\):
\[
             \{H=C=0\}\ \cup\ \{H=Q=0\}\ \cup\ \{C=Q=0\}.        \tag{8}
\]
We first specify one rational endpoint \(P_1\) for the other primes.
Use the [split chart](Dec29AGISplitChart.md) with \(r=1\), with
integer parameter \(t\):
\[
 \begin{aligned}
 h&=n_0-t^3-2,& M_0&=h^2+9n_0,\\
 A+B&=-27n_0t^3,& A-B&=2h^3-27n_0(t^3+2),\\
 C&=-9n_0t(h+3),& H&=3tM_0 .
 \end{aligned}                                                     \tag{9}
\]
The identity \(G(P_1)=0\) is the first transfer there.

At \(p\ge5\) dividing \(n\), take \(t\) a unit with
\(t^3+2\ne0\bmod p\). This gives opposite unit \(A,B\), zero \(C\)
and unit \(H\) modulo \(p\). At two take \(t\) odd. Then \(H\) is odd.
If \(n\) is even then \(C\) is even and \(A,B\) are odd. If \(n\)
is odd then \(A+B\) is odd and \(C\) is odd.

At three the following table gives the desired projective residues,
in order \((A,B,C,H)\), after the indicated common division in (9).
Take \(t\) sufficiently close to the tabulated value at three.
\[
\begin{array}{c|r|c|r}
 n_0\bmod9 & t & \text{divide by} & (A,B,C,H)\bmod3\\ \hline
 1   & -1 &27 &(0,1,1,-1)\\
 -2  & -1 &27 &(-1,-1,0,1)\\
 3   & 1  &81 &(1,1,-1,1)\\
 4   & -1 &27 &(1,0,-1,1)\\
 0   & 1  &27 &(-1,1,0,1)
\end{array}
\]
Indeed at \(t=-1\), writing \(k=(n_0-1)/3\), the four
quantities \(A+B,A-B,C,H\) divided by 27 are
\(n_0,2k^3-n_0,n_0(k+1),-(k^2+n_0)\).
At \(t=1\) use \(M_0=n_0^2+3n_0+9,\ C=-9n_0^2\).
When \(n_0=3k,\ k\equiv1\bmod3\), we have
\((k^2+k+1)/3\equiv1\bmod3\).

Choose the integer \(t_1\) by CRT, avoiding finitely many values
so \(C H\Delta\ne0\). Only finitely many primes outside \(6n\)
can then give reduction in (8). Choose \(t_2\) for a second endpoint
avoiding (8) at all these primes. In fact for each such prime
choose \(t\) a unit with \(M_0\) a unit. There are more than two
nonzero cube residues except possibly at seven, and at seven the
two opposite values cannot both be roots unless \(n_0=2\bmod7\).
In that case \(M_0=1+9\cdot2\ne0\bmod7\) at either. If \(H\) is
a unit and \(C=0\), then \(h=-3\), so \(t^3=n_0+1\).
The original formula gives
\[
       A+B=-27n_0(n_0+1),\quad A-B=-27(n_0+1)(n_0+2).
\]
This can have \(Q=0\bmod p\) only if
\(3n_0^2+(n_0+2)^2=0\bmod p\).
To avoid this case take \(t^3\ne n_0+1\bmod p\) as well if
necessary. For \(p\ge11\) there are at least four choices of
nonzero cube. At five \(Q=0\) implies \(A=B=0\), which is impossible
here. At seven, \(t^3=n_0+1\) would force \(n_0=5\bmod7\), which
does not satisfy that quadratic condition.

The two endpoints can be joined by a rational curve avoiding (8)
over the algebraic closure at every finite parameter. Here are the
details, following the [two-chord argument](Dec29AGIPfaff.md).
Start with the path \(P(t)\) given by (9), linearly interpolating
between the chosen parameters at 0 and 1. There is a dominant
rational map \(f:\mathbf A^2\dashrightarrow S\), obtained by varying
(9) in its parameter and then a tangent direction as above.
Indeed a general point of (9) has \(CH\Delta\ne0\), so the tangent
section is an irreducible cubic. The tangent planes vary, because
the gradient map of a smooth cubic surface has finite fibers,
its pullback of the hyperplane bundle being ample. This proves
dominance.

For the chord involution \(\star\) on \(S\), deform the path to
\[
             f(V)\star(P(t)\star f(W_0))
\]
with the two pairs of parameters \(V,W_0\) independent. After
clearing denominators and removing a common polynomial factor,
the base locus and the inverse image of each individual point
have codimension at least two. To recall the latter argument,
the two independent input maps \(f(V)\) and \(P(t)\star f(W_0)\)
are smooth and dominant on dense opens in characteristic zero.
Pairs of points whose chord has prescribed output have dimension
at most two. Indeed lines through a fixed point have two parameters,
intersection on each noncontained line is finite, and pairs on one
of the finitely many contained lines or on the diagonal contribute
dimension at most two. A divisorial exception outside the product
of the smooth opens must be vertical in one input. At the generic
point of such a divisor that input specializes on \(S\) by properness,
and the other remains dominant and independent. Taking a chord with
a fixed point of the smooth cubic surface is birational by the
involution on a general line through it. Thus the output cannot be
constant on that divisor.

Take \(V=W_0=L\) at the endpoints, with \(L\) a general rational
pair, so both chords are defined and cancel there. Substitute
\(V=L+t(1-t)V'\), \(W_0=L+t(1-t)W'\). Off \(t=0,1\) this
substitution is invertible with \(t\) retained. The bad locus of
dimension at most three projects into a proper closed subset after
taking closure in the four variables \(V',W'\). The two endpoints
avoid (8) in characteristic zero. Fix a rational specialization
outside this closed subset. Univariate Bézout on the resulting
polynomial tuple now leaves only finitely many primes to check,
including those giving a simultaneous zero. At each prime in this
list approximate the first endpoint, except where the second was
needed, and also approximate the first at the primes of \(6n\).
Use CRT in the path parameter to retain the stated projective
reductions. Since \(CH\Delta\ne0\) at the first endpoint, one
may also retain this open condition by excluding finitely many
values. This supplies the required primitive center.

## Directions at all primes

Use the full integral kernel of \(G_1(P,-)\), with the normal row
first made primitive. Modulo \(\mathbf Z P\) it is free of rank two.
It realizes all local directions by extension to \(\mathbf Z_p\).
Write
\[
        \alpha=B(2A+B),\qquad\beta=A(A+2B)
\]
at the center. We first produce directions whose output has \(H\)
a unit at the given prime, after one possible common division by
three. For \(p\ne3\) we also want \(C,Q\) not both zero in the
output modulo \(p\).

At \(p\ge5\) dividing \(n\), lift the \(C\)-axis direction by a
unit coefficient of the normal row. Its output is proportional to
the center modulo \(p\) since \(C=0\bmod p\) there. This works at
two also when \(n\) is even. For odd \(n\), take \(L_H=0,\ L_C=1\)
at two and solve for the first two entries, since \(A+B\) is odd.
Then \(G(L)\) is odd, so the last coordinate is a unit. At two
\(Q=0\) requires \(A=B=0\), so in this case \(C=1\) if \(Q=0\)
in the output.

At a prime \(p\nmid6n\), if \(H\ne0\) at the center modulo \(p\),
the last coordinate of the tangent map is a nonzero cubic.
Indeed \(L_H=0\) cuts a line on the boundary plane and
\(AB(A+B)=C^3\) is a smooth plane cubic containing no line.
If \(H=0\), then \(CQ\ne0\) by (8). The tangent vector
\((\beta,-\alpha,0,1)\) gives \(G_1(L,P)=-3EQ\ne0\), so the
same conclusion holds. The \(C\) coordinate is either a nonzero
cubic or the map is constant equal to the center projectively.
In fact, if \(G_1(L,P)\) is nonzero generically, projection from
the center recovers the direction. The image cannot be contained
in \(C=0\), since its intersection with the tangent plane is
finite. The section by \(C=0\) is smooth and the tangent plane
is not \(C=0\). If \(G_1(L,P)\) vanishes identically the conclusion
follows directly from the formula. Thus for \(p\ge7\) we can
avoid at most six zeros, or use the constant image and (8).
At five the only requirement is \(H\ne0\), since \(Q=C=0\)
is then impossible with \(H\ne0\). These directions all lift by
a unit coefficient of the normal row.

At three, in rows \(1,4,0\) of the table the \(C\)-axis direction
lifts to give the same projective residues as the center.
In the other two rows \(A=B\ne0\bmod3\). Then the normal row
has content of valuation one, since
\[
        \alpha+\beta=(A-B)^2+6AB\equiv6\bmod9 .
\]
In row \(-2\), \(C=0\bmod3\), so the \(C\)-axis direction
again lifts using the divided row, with the same result. In row
3 use \(L=(1,1,z,0)\) with
\(z=(\alpha+\beta)/(3C^2)\equiv-1\bmod3\). Here
\[
 G(L)=2-z^3\equiv3\bmod9,\qquad
 G_1(L,P)=3(A+B-Cz^2)\equiv0\bmod9 .
\]
Divide the output by three. Its projective reduction again agrees
with the table. The computations are invariant under scaling the
center by a local unit.

## A prime denominator on the split surface

Take a basis \(T,V_0\) of the tangent lattice modulo the center
and set
\[
         \Phi(x,y)=\Psi_P(xT+e\,yV_0)/e ,
\]
where \(e=3\) in row 3 of the table and \(e=1\) otherwise.
When \(e=3\), choose \(T\) agreeing modulo 9 with the specified
direction at three in the quotient. That direction is primitive,
since its raw fourth coordinate has valuation one and the map is
homogeneous cubic. A primitive class modulo 9 extends to an integral
basis by lifting a determinant-one matrix, or by lifting one entry
and choosing the other coprime to it in the given class by CRT.
The pure \(x^3\) coefficient is integral after division, as are the
other coefficients by the factor in the input. All directions away
from three are still available.

From now on \(A,B,C,H\) denote the binary cubics of \(\Phi\).
The last coordinate \(H\) is irreducible over \(\mathbf Q\).
Indeed the only rational points on the boundary
\(AB(A+B)=C^3\) have \(C=0\). For a quick proof put \(E=AB(A+B)\)
and use
\[
     (9E+\Delta)^3+(9E-\Delta)^3=E(6Q)^3 .
\]
If \(C\ne0\), Fermat's last theorem in degree three forces
\(\Delta=\pm9E\), hence \(Q^3=27E^2\). But \(Q=3C^2\)
would give a rational root \(A/C\) of \(T^3-3T+1\), impossible.
The tangent plane misses the three boundary points with \(C=0\)
since \(\alpha\beta(\beta-\alpha)=E_P\Delta_P\ne0\).
This proves irreducibility. The tangent restriction of \(Y\)
has only simple geometric roots outside \(CHQW=0\) as proved
above, including after the invertible rational change of parameters.

Some useful resultant consequences follow. The pairs
\((C,Q),(H,C),(H,Q),(U,V)\) have no common geometric root
within each pair. For \((H,C)\) this was just proved, and the
other cases would give a zero of \(Y\) on \(CHQW=0\), by the
identities for \(\Delta\). The last two entries \(QJ-3C^3,H\)
are also coprime for each \(J\). At a common zero we would have
\(J^3=2C^3\ne0\) by (4)'s root polynomial and \(H=0\).
For another of the three cyclic entries \(J'\), this implies
\((J'/J)(1+J'/J)=1/2\), impossible in a field of degree three,
since the discriminant is 3. The field has degree three by
irreducibility of \(H\).

Use Schur's theorem on prime divisors of a nonconstant specialization
\(Y(t,1)\). Outside finitely many primes a root modulo \(p\) is
simple and avoids \(CHQW=0\) by the preceding calculations.
Choose one such \(p\nmid6n\), and lift the input modulo \(p^2\)
so that \(p\parallel Y\), giving (7). At the primes of \(6n\)
and all primes of the resultant of \(C,Q\), impose one of the
available local classes above. In row 3 take \((x,y)=(1,0)\)
modulo 3 at three. Thus \(H\) is a unit at each imposed prime.
The conditions can be combined into a single translated lattice
by CRT. At all other primes the local choices above still show
that \(H\) can be a unit. In particular the translated polynomial
and the original form have no fixed prime divisor.

Apply [Heath-Brown and Moroz, Theorems 1 and 2](https://ora.ox.ac.uk/objects/uuid%3Af9bbed32-c170-427e-b683-8fd72a426827/files/m98f5c889f0f41496bdbd5f3cfca2b711#page=1)
as in [the fixed-box argument](Dec29ICNDiagonal.md).
Choose a real direction with \(H>0\), avoiding the zeros of
\(C,Q,U,V,\Delta,W\) and the three \(D_J\). All these
polynomials are nonzero by the resultant and simple-root properties,
or because the tangent cubic spans its plane and has degree three.
The direction can be taken primitive integral and used as the
image of \((1,1)\) by a unimodular change before the box estimate.
In boxes of scale \(T_0\) and shrinking relative side this gives
\(\gg T_0^{2-\epsilon}\) distinct primes
\(\ell=H(x,y)\asymp T_0^3\) with
\[
         |U|,|V|\asymp\ell^3,\qquad |D_J|\asymp\ell^4 .
\]
Every input pair is primitive by homogeneity. The nonzero
resultants show that \(\ell\nmid C Q\prod_J(QJ-3C^3)\)
once \(\ell\) is large. Moreover \(C,Q\) are not both zero
modulo any prime except possibly three, by the imposed classes.
The gcd \(g=(U,V)\) is bounded independently of the input.
For each \(J\) the four entries \(JU,JV,Z_J,D_J\) have bounded
common gcd as well. They have no common geometric zero on the
parameter line, since \(J=0\) and \(Z_J=D_J=0\) force \(C=H=0\),
and \(U=V=0\) was excluded above. These gcd bounds follow by
homogeneous Bézout at primitive pairs. Scaling the first three
entries by \(s\) changes the common gcd by a bounded factor.
This proves the size assertions after passing to the primitive
pairs and denominators. The ratio \((U:V)\) is a nonconstant
map of degree nine since its coordinates are coprime binary
forms of that degree. Each plane occurs at most nine times,
so taking \(T_0\) a sufficiently small constant times \(B^{1/3}\)
gives the stated count after retaining distinct planes.

## Cancellation at the marks

At \(\ell\) we have \(H=0,\ CQ\ne0\) in the residue field.
Then \(E=C^3\), so all \(J\) are nonzero, and \(U+V=9 C^3\).
Thus (6) has a numerator unit and \(\ell\parallel D_J\) for
each mark. The common reduction in (6) is the flex
\([-3CQ:g:0]\), since the first two coordinates both have
the factor \(s\).
Indeed \(M\equiv(3 C Q)^3\bmod\ell\), so the curve has good
reduction. The group law with \(P_1\) as origin commutes with
good reduction, and \({\cal H}-3[P_1]\) reduces to zero since
the reduction is a flex. All rational points obtained by chords
and tangents of the three marks therefore reduce to this same
flex. This proves the claimed persistence of the prime.

Now let \(p\ne3,\ell\). Take two marks, cyclically indexed by
\(A,B\). The formulas for \(Q,U,V\) are unchanged by cyclic
permutation of \(A,B,R\). If \(p^r\), \(r>0\), is the exact
common \(p\)-part of \(D_A,D_B\), then modulo \(p^r\)
\[
                QA=QB=3C^3 .
\]
Here \(Q\) is a unit by the exclusion of \(C=Q=0\bmod p\).
Hence \(A=B\), \(3A^3=3C^3\) and \(N=C^3\) in this ring.
It follows that \(U=V=Z_A=Z_B=0\) there, so the common
\(p\)-part cancels on both marks. This applies also at two.
[Lean cancellation and shared-prime identities](Dec29ICNLineArithmetic.lean)

At three the last direction choices preserve the table up to
a common unit. In rows \(-2,3\) we have
\(A=B=R\ne0\bmod3\) and \(Q/3=1\bmod3\).
Moreover \(27\mid\Delta\), so \(9\mid U,V\), and
\(9\mid Z_J,D_J\). The quotient
\(D_J/9=H(C^3-(Q/3)J)\) is a unit by the table, so all three
reduced denominators are prime to three.

In the other rows \(Q,\Delta,U,V\) are units. Exactly two
values of \(J\) are units, and for them \(D_J\) has valuation one.
In row 1 the remaining \(J\) is divisible by nine since
\(E=N+C^3\equiv0\bmod9\) and \(E=-ABR\).
Then \(D_J\) has valuation two, which cancels because
\(9\mid Z_J\). In row 4, admissibility requires \(3\mid s\),
so at least the two unit indices have no denominator at three.
In row 0, \(v_3(n_0)=2,\ 3\mid C\), so the remaining \(J\)
has valuation two. Then \(D_J\) has valuation three and
\(Z_J\) has valuation at least three. This leaves exactly one
factor of three in each primitive denominator if \(3\nmid s\)
and none if \(3\mid s\). These cases prove (3).
For \(v_3(n)=2\) we have \(27\mid M,\ 3\nmid g\), so
(1) has no point over \(\mathbf Z_3\) with \(d=1\) by reducing
modulo 27.

At all primes other than the stated exceptions, the gcd shows
that one of the three marks is integral. At the remaining prime
\(\ell\), the plane cubic is smooth with at most three points
at infinity. For large \(\ell\) the Hasse bound ensures an affine
point over the residue field and Hensel's lemma gives an integral
one. This completes the proof.

The six linked Lean modules check the indicated algebraic identities,
the residue-field calculations for the witness, and the abstract
independence criterion. The geometric, local-choice, counting and
global rank arguments are on paper.
