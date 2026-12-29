# A prime numerator for a pair sum and a small vector in a Pfaffian kernel

Fix a noncube integer \(n\not\equiv 4,5\pmod9\) and any finite set of
primes \(S\). Write \(X_n\) for the smooth projective surface
\(X^3+Y^3+Z^3=nD^3\).

**Theorem.** There are infinitely many distinct plane cubic curves on
\(X_n\) over \(\mathbf Q\) with the following properties. On each there
is a positive integer \(C\) such that for arbitrarily large positive
primes \(P\) we have an integer tuple \((X,Y,Z,D)\) on the curve with
\[
\begin{gathered}
 X+Y=P,\quad (P,XYZD)=1,\qquad \ell\nmid D\quad(\ell\in S),\\
 |X|+|Y|+|Z|\ll P,\qquad |D|\asymp P,\\
 H^3+nd^3=-CP,\quad P\mid DH+Zd,\qquad
 |H|+|d|\ll P^{1/3}\qquad (H,d\in\mathbf Z).
\end{gathered}
\]
All constants may depend on the curve and the chosen chart. Thus \(P\)
is the numerator of the reduced rational pair sum with a possibly
signed denominator \(D\). The tuple is primitive, so \(|D|\) is the
exact common denominator. The points are Zariski dense on the surface.

Below we give a family of integral alternating matrices of linear forms
with Pfaffian \(nD^3-X^3-Y^3-Z^3\). For each point in the theorem one
matrix in the family has an integer kernel vector with two entries
\(d,H+ed\), where \(e\equiv n\bmod3\) is fixed, and a three by three
determinant of that vector is exactly \(CD\). The choice of matrix may
depend on the point. The determinant measures the denominator obtained
by solving three of the kernel equations back for the point.
[Dec29AGIPfaff.lean](Dec29AGIPfaff.lean) checks the Pfaffian, kernel lift
over the integers, norm and determinant identities, and two Bézout
calculations. The geometric avoidance argument and the prime-values
application are paper arguments.

## The integral matrix and lifting a pair

Write \(n=e^3+3c\), \(U=X+Y,\ t=Z-eD\). The upper triangular entries
of the alternating matrix, with free parameter \(\gamma\), are
\[
\begin{pmatrix}
 *&U&-t&-D&0&0\\
  &*&m&(1-c)D&-t&-3D\\
  &&*&3X-U&cD&-3X-3\gamma D\\
  &&&*&X+(e^2+\gamma)D&-t-3eD\\
  &&&&*&U\\
  &&&&&*
\end{pmatrix},
\quad
 m=t+3ecD-3\gamma(e^2+\gamma)D-3(e^2+2\gamma)X.
\]
Expansion along the first row gives the claimed Pfaffian
(**pfaffian** in Lean). For a kernel vector \((a,b,d,h,p,q)\), rows
\(1,5,6\) have coefficient matrix in the variables \((U,X,t)\)
\[
 N=\begin{pmatrix} b&0&-d\\ q&-h&b\\ -p&3d&h\end{pmatrix}.
\]
Putting \(\delta=\det N=-3b^2d-bh^2-3d^2q+dhp\), one has
\[
             \delta U=-D\big((h-ed)^3+nd^3\big).
\]
This follows by combining those rows with coefficients
\(-h^2-3bd,-3d^2,-dh\), respectively (**norm**).

Let \(UD\ne0,\ (U,3D)=1\). For every \(H,d\) with
\(U\mid DH+Zd,\ (U,d)=1\), set \(h=H+ed\), \(b=(DH+Zd)/U\).
There exist integers \(\gamma,a,p,q\) giving a kernel vector with the
indicated entries (**lift**). Indeed row 6 requires
\[
 Up=3Db+3(X+\gamma D)d+(t+3eD)h.
\]
Choose \(\gamma\bmod U\) to satisfy this. Row 5 gives
\(Uq=-tb+cDd+(X+(e^2+\gamma)D)h\). Its right side multiplied by
\(3D^2\) reduces modulo \(U\) to \((nD^3-Z^3)d\) by rows 1 and 6,
hence is divisible by \(U\). Over \(\mathbf Q\) one can now solve row
4 for \(a\). The submatrix on \(1,4,5,6\) has determinant
\(D^2U^2\ne0\), and the alternating matrix has rank four since its
Pfaffian vanishes. Rows 2 and 3 follow. Rows 2 and 4 imply that both
\(Ua\) and \(Da\) are integers, so \(a\) is integral. The Lean proof
uses explicit polynomial row identities and coprimality in place of
the rank argument.

For *any* such point with \(|U|\) prime, a collision among
\(DH+Zd\bmod U\) for \(0\le H,d\le\lfloor\sqrt{|U|}\rfloor\) gives
by subtraction a nonzero pair with \(|H|,|d|\le\sqrt{|U|}\). Then
\(d\) is a unit modulo \(U\). Consequently one can always attain
\(0<|\delta/D|\le(1+|n|)\sqrt{|U|}\) by the lift. The nonvanishing
uses that \(n\) is a noncube. The theorem attains a *constant* in
place of the square root, by arranging the point and the pair jointly.

## The tangent chart and its norm

Use \(G(W)=W_1^3+W_2^3+W_3^3-nW_4^3\),
\(M(A,L)=\sum_{i=1}^3 A_i^2L_i-nA_4^2L_4\), and
\(U(W)=W_1+W_2\). For an integral center \(A=(a,b,c,r)\) on \(X_n\)
(the letters here are independent of the matrix entries) and
\(M(A,L)=0\), use
\[
              \Psi_A(L)=G(L)A-3M(L,A)L .
\]
It lies on the surface and is invariant under \(L\mapsto L+\lambda A\).
Set \(s=a+b,\ u=U(L)\). If \(s\ne0\), take
\[
 H=uc-sL_3,\qquad d=sL_4-ur .
\]
Expansion of \(G(sL-uA)\) and a linear identity yield
\[
 H^3+nd^3=-s^2 U(\Psi_A(L)),\qquad
 \Psi_A(L)_4 H+\Psi_A(L)_3 d=U(\Psi_A(L))(cL_4-rL_3).
\]
These are **tangent** and **tangent_lattice**. For a tuple
\(\Phi=\Psi_A(L)/g\) with \(U(\Phi)=P\), this gives \(C=s^2g\).
If \(P\nmid C\) then \(P\nmid d\), since \(P\mid d\) would imply
\(P^3\mid CP\). Thus the kernel lift applies when \(P\nmid3D\), giving
\(\delta=CD\) (**constant**).

Assume all four entries are nonzero and \(a^2\ne b^2\). In the
two-dimensional rational space of tangent directions modulo \(A\), the
map \(L\mapsto (H,d)\) is invertible. Indeed \(H=d=0\) forces
\(sL-uA\) proportional to \((1,-1,0,0)\), and the latter fails the
tangent equation. Thus \(U(\Psi_A(L))\) is an irreducible binary cubic
since \(n\) is a noncube. The ambient diagonal quadratic form
\(M(L,A)\) is nonsingular, so its restriction to a hyperplane has rank
at least two. On the tangent hyperplane it has \(A\) in its radical,
so the induced form on the quotient is nonzero. The map is then
nonconstant by its projection modulo \(A\) to the varying direction of \(L\). A common
geometric base point would force all coordinates to be proportional to
the irreducible cubic \(U(\Psi_A(L))\), which is impossible. The image
is a plane cubic since projection from \(A\) recovers the general
parameter. In particular it spans the tangent plane.

## The local conditions on a center

Enlarge \(S\) to include \(2,3,5\) and every prime of \(n\). We want a
primitive center with a local integral tangent direction at every
prime \(\ell\) such that \(U(\Psi_A(L))/g_\ell\) is a unit and the
whole tuple is integral after the same division. At \(\ell\in S\)
we also require the fourth coordinate after division to be a unit.
Here \(g_\ell=1\) except possibly \(g_3=3\).

For \(\ell\nmid6n\), the following exceptional centers over the residue
field suffice to exclude:
\[
 \text{(i) }a=b=0,\quad
 \text{(ii) }a=-b,\ c=r=0,\quad
 \text{(iii) }a=b,\ a^3=nr^3,\ c^3=-a^3.
\]
These define a finite geometric set. Outside this set,
\(U(\Psi_A(L))\) is nonzero as a binary cubic. If \(a^2\ne b^2\),
take \(L=(v,-v,1,0)\) and solve for \(v\). If \(a=b\ne0\),
choose \(L=(v,-v,j,k)\) with \(c^2j=nr^2k\) and
\(j^3\ne nk^3\). This is possible when \(cr=0\), and otherwise it
fails only for \(c^3=\pm nr^3\). The positive sign contradicts
\(2a^3\ne0\), and the negative gives (iii). If \(a=-b\ne0\),
then \(cr\ne0\) outside (ii). Take \(L_4=0,L_3=1\),
\(U(L)=-c^2/a^2\) and vary \(L_1-L_2\) so that \(M(L,A)\ne0\).
The coefficient of the varying difference is \(aU(L)\ne0\).
Every direction lifts by a unit coefficient of the normal row. For
\(\ell\ge7\) and \(r\ne0\bmod\ell\), both \(U\) and the fourth
coordinate can be made units. The fourth-coordinate polynomial is
nonzero because \(L_4=0\) cuts out a line of tangent directions on the
boundary plane and the smooth Fermat cubic contains no line. At most
six of the \(\ell+1\) projective directions are excluded in total.

We next give one rational center good at every prime except possibly
3, including the additional requirements on \(S\setminus\{3\}\).
Use the Richmond path from
[prime_progressions_uniform.md](prime_progressions_uniform.md), with
\(nd_0^3=9K\), using \(d_0=3\) if \(9\nmid n\) and \(d_0=1\)
otherwise. Its endpoint, with \(v\) an integer prime to \(3K\), has
raw coordinates
\[
 (A_0,B_0,C_0,R_0)=
 ((v^3+K)J,\,3Kv^6-v^9-K^3,\,3Kv^3(v^3-K),\,d_0v^2J),
 \qquad J=v^6-Kv^3+K^2.
\]
Use \(U=B_0+C_0\), so the missing coordinate is \(A_0\).
At a prime of \(K\) away from 3, the numerators are proportional to
\((1,-1,0)\) with unit denominator. At 2 and 5 when \(K\) is a unit,
choose \(v^3=K\) in the residue field. The numerators are proportional
to \((2,1,0)\) with unit denominator. In both cases the direction in
the third raw coordinate lifts and gives \(U\) and denominator units,
since \(C_0=0\) there.

At \(\ell\nmid6n\) dividing \(v\), the point is proportional to
\((1,-1,0,0)\) in raw order, good for the selected \(U\).
At all remaining \(\ell\nmid6n\), put \(u=v^3/K\). Up to a common
unit the raw numerators are \(A=u^3+1,\ B=3u^2-1-u^3,\ C=3u(u-1)\).
The pair \(B,C\) cannot vanish jointly. If \(J=0\) then
\(u^2-u+1=0\), and \(B/C=-u^2\ne-1\). Finally \(B=C,\ A^3+B^3=0\)
can occur only at 19 among these primes. Indeed the ideals
\((B,C)\) and \((B-C,A^3+B^3)\) in \(\mathbf Z[u]\) contain
3 and 513 respectively (**richmond**).
At 19 choose a unit \(v\) avoiding roots of \(B-C\) and of
\(u^2-u+1\). There are six possible \(u\) and at most five roots.
At other primes \(\ell\ge7\) of \(S\) away from \(3K\), choose a unit
\(v\) with \(J\ne0\) modulo \(\ell\). The only case with fewer than
three possible \(u\) is 7, where the two possible values are opposite
and cannot both be roots of a quadratic with root sum 1. All
conditions are simultaneous by CRT. This proves the required local
statements at the Richmond endpoint away from 3.

If \(9\mid n\), choose \(v\) a unit with \(v^3=K\bmod3\) when \(K\)
is a unit. This makes \(J\) a unit and gives opposite unit first two
raw numerators and zero third numerator modulo 3. The third-coordinate
direction works again. In this case the Richmond centers alone suffice.
As \(v\) varies we avoid zeros of individual coordinates and equalities
of squares of the first two selected entries by removing only finitely
many values. This follows also from linear independence of the four
polynomials by their coefficients in degrees \(0,3,6,9,8\).

## Joining the local centers when \(9\nmid n\)

We use one of the rational paths from the section "A second path and
the prime 3" in [prime_progressions_uniform.md](prime_progressions_uniform.md).
It starts at a rational boundary flex \(O_i\), with zero numerator at
position \(i\), and ends at an affine point \(E\) with denominator a
3-adic unit after primitive normalization. At least one numerator is a
unit since \(9\nmid n\). The existence here uses only the five explicit
seed cases and their local transfer
([endpoint rows](ThreeAdicSpliceCertificate.lean),
[transfer](ThreeAdicEndpointTransfer.lean),
[seed](UniformSeedUnit.lean)). In particular no prime-denominator
theorem or weak approximation conjecture is required.

At \(E\) there are at least two choices of the missing numerator for
which the local requirements on \(U\) hold at 3. If a coordinate is
zero modulo 3, lift its direction with fourth coordinate zero, so the
result modulo 3 is \(E\). Here and below a nonzero triple modulo 3
with a zero coordinate has at least two nonzero pair sums. If all
numerators are units, lift the direction \((1,1,1,0)\) preserving
fourth coordinate zero. Its cubic value is 3 modulo 9. Divide the
output by \(g_3=3\). The denominator is a unit and the new numerators
are \(E_i-\sum_{j=1}^3 E_j\bmod3\). They are either three equal
units or have just one nonzero entry. Again at least two choices work.

For points \(P,Q\) write \(P\star Q\) for their residual intersection
with the cubic on their joining line, represented by
\(M(Q,P)P-M(P,Q)Q\). Chording with \(O_i\) interchanges the two other
numerators projectively. Denote that transposition by \(\tau_i\).
It is defined at every affine rational point since no pair sum there
is zero for noncube \(n\). Choose the Richmond path to start at
\(O_j,\ j\ne i\), so \(C_0\) occupies position \(j\). Let \(C(t)\)
be the chord of the seed path at \(t\) and the Richmond path at
\(1-t\). The endpoints are the Richmond point permuted by \(\tau_i\)
and \(E\) permuted by \(\tau_j\). We may place \(A_0\) in either
position \(k\ne j\). The resulting missing coordinate \(\tau_i k\)
at the first endpoint can be chosen good also at the second endpoint,
by the two-choice result for \(E\). Permute globally to make the
selected sum \(X+Y\).

There is a rational curve through these two endpoints avoiding (i),
(ii),(iii) over the algebraic closure at *all finite parameter
values*. We supply the avoidance argument because merely joining two
local centers would leave possible fixed divisors. First take a
dominant rational map \(g:\mathbf A^2\dashrightarrow X_n\) over
\(\mathbf Q\). For example vary the Richmond center with one parameter
and a rational tangent direction modulo the center with the other.
A basis of the quotient is obtained by linear algebra over the first
parameter field. The general centers have all coordinates nonzero and
first two squares unequal, as above. Their tangent images are plane
cubics, in infinitely many distinct planes because the map to the
normal \((a^2,b^2,c^2,-nr^2)\) has finite fibers. This proves
dominance.

Now use
\[
              H(t,v,w)=g(v)\star\big(C(t)\star g(w)\big)
\]
with \(v,w\) independent two-dimensional parameters. Take one rational
\(v_0\) such that \(v=w=v_0\) gives defined chords and value \(C(t)\)
at both \(t=0,1\). This is possible since \(P\star{}\) is an
involutive birational map for each \(P\) on a smooth cubic surface,
by taking a general line through \(P\). Represent \(H\) by polynomials
with their common factor removed. The base locus has codimension at
least two, and so does the preimage of each individual point. Here is
the latter argument, as in
[prescribed_boundary_prime_companions.md](prescribed_boundary_prime_companions.md).
On dense opens the two independent input maps on the \(v\) and
\((t,w)\) spaces are smooth and dominant in characteristic zero.
Pairs with defined residual point equal to a fixed \(R\) have dimension
at most two. A line through \(R\) has two parameters and, unless
contained in the surface, only finitely many intersection points.
The diagonal and pairs on a contained line also have dimension at
most two since the surface has finitely many lines. Outside the
product of smooth opens, any divisorial exception must be vertical
in one of the two factors. At its generic point the corresponding
input has a specialization on the projective surface by properness.
The other input stays independent and dominant over the divisor
function field. Chording with the specialized point is birational in
that other input, so the output is nonconstant on the divisor.
This rules out every divisorial exception.

Substitute \(v=v_0+t(1-t)V,\ w=v_0+t(1-t)W\). Away from \(0,1\)
this change of variables is invertible with \(t\) retained, so the
bad locus of dimension at most three projects into a proper closed
subset after taking closure in the four parameters \(V,W\).
Choose rational constants outside it. The endpoints are affine
rational points and therefore avoid (i),(ii),(iii) for noncube \(n\).
Thus we obtain the claimed curve, with the same prescribed endpoints.

Clear denominators to get a polynomial tuple in \(t\). By univariate
Bézout only finitely many primes can give any bad reduction, including
a simultaneous zero, at an integer \(t\). For instance use the
equations of each of (i),(ii),(iii) separately, whose pullbacks have
no common geometric root in the corresponding list. Include \(S\).
At every prime of this finite set other than 3 require \(t\) sufficiently
close to zero, and at 3 sufficiently close to 1, to preserve the
respective endpoint reductions projectively. These reductions suffice
for the local direction choices above. At 3 in the all-unit case the
formula after division uses only the indicated numerator residues and
the chosen lifted direction with its cubic value 3 modulo 9.
The requirements are simultaneous by CRT. Take the primitive
representatives of the ensuing centers. The first endpoint has all
entries nonzero with first two squares unequal for a generic allowed
Richmond parameter, so exclude at most finitely many \(t\) to retain
this. Choose that endpoint also distinct from the second. Hence there
are infinitely many centers.

## Prime values and size

Fix any one resulting center \(A\). The integral lattice of tangent
directions realizes simultaneous local approximations by CRT after
dividing the normal row by its content. Take an integral \(T\)
approximating those at \(S\) sufficiently closely, and put \(g=g_3\).
Every prime of the nonzero integer \(U(\Psi_A(T))/g\) lies outside
\(S\). At those primes choose a second integral \(V\) giving unit raw
pair sum, again by CRT. Arrange linear independence of \(T,V\) modulo
\(\mathbf Q A\) by avoiding a proper rational subspace in this
full-rank CRT class. Form
\[
         \Phi(x,y)=\Psi_A(xT+3yV)/g,\qquad f(x,y)=U(\Phi(x,y)).
\]
All coefficients are integral since \(g=1\) or 3 and the endpoint
tuple at \(T\) is divisible by \(g\). The irreducible binary cubic
\(f\) has coprime endpoint values. No coordinate of \(\Phi\) is
proportional to \(f\), since the image spans the tangent plane and
the normal has all entries nonzero. Therefore the four projective
resultants of \(f\) with those coordinates are nonzero.

Take \((x,y)\equiv(1,0)\bmod M,\ M=\prod_{\ell\in S}\ell\).
Every prime in \(S\) misses \(f\) and the last coordinate on this
class. At any other prime we can still reach either endpoint modulo
the prime. Thus the translated polynomial has no fixed prime divisor,
and in particular content 1. Apply
[Heath-Brown and Moroz, Theorems 1 and 2, pp. 1–2](https://ora.ox.ac.uk/objects/uuid%3Af9bbed32-c170-427e-b683-8fd72a426827/files/m98f5c889f0f41496bdbd5f3cfca2b711#page=1)
to this **fixed** irreducible primitive form and fixed translated
lattice. For their box estimate first make a unimodular change in
the two free variables of the translation so the leading direction
at \((1,1)\) gives \(f>0\) and nonzero last coordinate. This is
possible by oddness and avoidance of finitely many projective zeros.
Theorem 2 gives positive prime values \(P\asymp B^3\) in boxes of
scale \(B\to\infty\) and relative side tending to zero, with
\(|D|\asymp B^3\) and \(|x|+|y|\ll B\). A pair giving a prime value
is primitive by homogeneity. For primes exceeding all resultant
exceptions we obtain \(P\nmid XYZD\). The two linear forms in the
tangent identities are \(O(B)\), completing the proof of the theorem.
Infinitely many distinct planes give the asserted density.

The choices can be made by terminating searches using polynomial
identities, congruences, and the positive prime count for a fixed
form. No numerical bound for the first suitable prime is claimed.
The determinant relation gives \(D\mid\delta\) whenever \((U,D)=1\).
Thus a small quotient \(\delta/D\) in these formulas still leaves the
entire common denominator. No argument here produces \(D=1\).
