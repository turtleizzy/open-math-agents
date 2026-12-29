# A lower bound for the numerator degree of a rational section at three

Let \(P,Q,R,D\in\mathbf Q[t]\) be relatively prime as a tuple and
\[
                  P^3+Q^3+R^3=tD^3,\qquad D\ne0.
\]
If \(m\in\mathbf Q_3\) has \(v_3(m)=1\), \(D(m)\ne0\) and all three
quotients \(P/D,Q/D,R/D\) at \(m\) are integral at three, then
\[
                  \max(\deg P,\deg Q,\deg R)\ \ge 5 .
\]
The denominator may vanish elsewhere. This extends the pole exclusion
for [cubic numerators and a quadratic denominator](Dec29AGIQuadratic.md).
For polynomial triples the [much stronger degree bound](Dec29WildNine.md)
uses related critical weights. Here reduction of the denominator to a
nonconstant polynomial at the critical weight is allowed. The proof uses
two degree-four norm factors and a comparison modulo nine.

## Alignment for arbitrary degrees

Let \(d\) be the maximum numerator degree. Then \(\deg D<d\). The
leading and constant vectors of the three numerators are nonzero
rational zeros of the sum of three cubes. Indeed a zero constant vector
would imply \(D(0)=0\), violating primitivity. By Fermat's theorem for
exponent three both vectors are permutations of \((a,-a,0)\) for
possibly different nonzero \(a\).

In fact the zero coordinates agree. For any pair, say \(P,Q\), put
\(H=P^2-PQ+Q^2\), of degree \(2d\) with nonzero constant coefficient.
Every irreducible factor \(p\) of \(H\) whose multiplicity is prime to
three has the property that \(t\) is a cube modulo \(p\). To see this,
\(p\nmid P+Q\), since otherwise it divides \(P,Q\), which would imply
that \(t\) is a cube modulo \(p\) already from \(R^3=tD^3\bmod p\)
and primitivity. Thus in the remaining case use
\[
                  (P+Q)H=tD^3-R^3 .
\]
The \(p\)-adic orders of \(D,R\) must agree, since otherwise the right
side has order a multiple of three. After removing the common cube,
reduction gives the claim. Here \(p\ne t\) since \(H(0)\ne0\).

Taking norms of \(t\) modulo each such factor now gives
\(H(0)/\operatorname{lc}(H)\in\mathbf Q^{\times 3}\). Factors with
multiplicity a multiple of three contribute cubes automatically. If
the two endpoint zeros differed, the three pairs would give ratios
proportional to \(1,3,1/3\), a contradiction. This argument works
without restricting the irreducible factors of the denominator.

## The norm factors in low degree

Suppose henceforth that \(d\le4\) and label the coordinates with
\(R(0)=0,\ \deg R<d\). Put
\[
 S=P+Q,\qquad W=P+Q+R,\qquad B=P+R,\qquad C=-Q-R .
\]
Then \(S\ne0\), since \(t\) is not a cube in \(\mathbf Q(t)\). From
the displayed factorization,
\[
 \deg S\le\max(d-3,1+3\deg D-2d)\le2 .
\]
The zero of \(S\) at zero is simple. Indeed \(D(0)=0\) would give
order at least three, and otherwise the right side has order one.
Any other root of \(S\) is a nonzero rational cube, because it is
simple and cannot be a root of \(D\) by the same identity. In this
last check, if \(S,D\) both vanish then \(R\) vanishes, and
primitivity makes \(H\) nonzero.

If there is a second root \(b^3\), replace \(t\) by \(b^3t\) and
divide the affine triple by \(b\). Otherwise use \(b=1\). By common
constant rescaling we now have
\[
 S=t(1-\epsilon t),\quad \epsilon=0\text{ or }1,\qquad
 3SBC=tD^3-W^3,\qquad B-C=2W-S.                               \tag{1}
\]
The input to this section is \(t_0=m/b^3\). The normalized affine
coordinates there all have valuation \(j_0=-v_3(b)\), since before
rescaling all three were units by the cube residues modulo nine.
Also \(v_3(t_0)=1+3j_0\). If \(\epsilon=1\) then \(d=4,\ \deg D=3\)
by the degree bound.

The coefficient of \(t\) in the original identity gives
\(D(0)=3c^2,\ B(0)=C(0)=3c^3\) for some \(c\ne0\), as is seen
by taking \(c=P(0)/D(0)\). Use \(\rho^3=t\), writing \(N\) for the
norm on \(\mathbf Q[\rho]\) over \(\mathbf Q[t]\). There are
polynomials \(g,h\in\mathbf Q[\rho]\) of degree at most four with
\[
\begin{aligned}
 B&=3Ng,& C&=3Nh,&
 3(1-\epsilon\rho)gh&=D-\rho^2W/t,\\
 g_0&=h_0=c,&g_4&=h_4,&g_1+h_1&=\epsilon c .                  \tag{2}
\end{aligned}
\]
Subscripts denote coefficients of \(\rho^i\). For existence, divide
the last right side by \(3(1-\epsilon\rho)\). This gives a polynomial
\(K\), since at \(t=1\) when \(\epsilon=1\) one has \(D=R=W\).
Its norm is \(BC/9\) by (1). For a monic irreducible factor over
\(\mathbf Q[\rho]\) the norm is a power of a monic irreducible
\(p(t)\), with exponent one or three. In fact for a root \(\alpha\)
the exponent is the degree of \(\alpha\) over \(\mathbf Q(\alpha^3)\).
Exponent three occurs only when \(t\) is a noncube modulo \(p\),
and in that case every factor above \(p\) has exponent three.
For such a \(p\), its multiplicity in \(B\) is a multiple of three.
Indeed if \(p\mid B\) then \(p\mid Q,D\) and \(P,R\) remain units,
so \(P^2-PR+R^2\) is a unit. In \(B(P^2-PR+R^2)=tD^3-Q^3\)
there can be no cancellation at equal orders. The same applies to
\(C\). Thus the factors of \(K\) may be allocated between \(g,h\)
in the requested norm multiplicities. The constant terms can be set
to \(c,c\) because \(K(0)=c^2\), giving exactly (2). Norms preserve
degree and cube the leading coefficient, so \(B_4=C_4\) implies
\(g_4=h_4\). The coefficient of \(\rho\) in (2) gives \(g_1+h_1\).

## Forward and reciprocal variables

When \(v_3(t_0)>0\) use the preceding polynomials at \(T=t\) and put
\(\eta=1\). When \(v_3(t_0)<0\) put \(T=1/t,\ \eta=2\). In this
case \(\epsilon=1\). Replace the numerators by \(T^4 P(1/T)\)
and the corresponding expressions for \(Q,R\), and the denominator
by \(T^3D(1/T)\), keeping the same letters. The opposite orientation
of (2), with \(\rho^3=T\) and \(g^*(\rho)=\rho^4g(1/\rho)\) and
similarly \(h^*\), is
\[
 B=3N g^*,\quad C=3N h^*,\qquad
 3(1-\rho)g^*h^*=-D+\rho W/T .                               \tag{3}
\]
The coefficients \(g_i,h_i\) below always refer to the original
polynomials in (2).

Write \(T_0\) for the input in this orientation. Then
\[
 T_0=3^\eta U^3 u,\quad U=3^j,\quad j\ge0,\quad v_3(u)=0,\qquad
 A=\begin{cases}U&\eta=1,\\3U^2&\eta=2.\end{cases}
\]
In particular \(T_0^\eta=3A^3 u^\eta\). The valuation of the new
affine coordinates at \(T_0\) is \(v_3(A)\). For the reciprocal
case this follows from \(j_0=-1-j\) and the additional factor \(T_0\).

Use \(\lambda=T/T_0\) and divide \(P,Q,R\) by \(3A^3\) to obtain
\(x,y,z\), and \(D\) by \(3A^2\) to obtain \(d_0\). Put
\(s=x+y,\ a=(x-y)/2,\ w=x+y+z\). Thus
\[
\begin{aligned}
 s&=u^\eta\lambda^\eta
 \begin{cases}1-\epsilon T&\eta=1,\\ T-1&\eta=2,\end{cases}\\
 x^3+y^3+z^3&=3u^\eta\lambda^\eta d_0^3,\\
 s a^2+w^3/3-w^2s+ws^2-s^3/4&=u^\eta\lambda^\eta d_0^3.       \tag{4}
\end{aligned}
\]
At \(\lambda=1\), \(s\) is a unit. As \(x/d_0,y/d_0,z/d_0\) are
units, their reductions are equal by the cube residues, so their
first pair sum is a unit as well. This proves \(d_0(1)\) is a unit,
and \(a(1),w(1)\) vanish modulo three.

## The first critical weight

Use Gauss weight \(r\) on \(\lambda-1\), namely the minimum of
\(v_3(c_i)+ir\) over coefficients \(c_i\) in that variable. Take
the least \(r\ge0\) giving \(a,d_0\) nonnegative weight and \(w\)
weight at least \(1/3\). At \(r=0\), the weight of \(w\) would
be at least one. Reducing (4) and differentiating at \(\lambda=1\)
then gives zero on the left, but \(\eta u^\eta d_0(1)^3\ne0\)
on the right. Hence \(r>0\).

Write \(r=i/b'\) in lowest terms. Substitute
\(\lambda=1+\pi^i X\) where \(\pi^{b'}=3\). Write
\(s_*,a_*,d_*\) for the reductions of \(s,a,d_0\), and \(w_*\)
for the reduction of \(w/\pi^{b'/3}\) if \(3\mid b'\), or zero
otherwise. Now \(s_*\) is a nonzero constant, and
\[
 s_* a_*^2+w_*^3-s_*^3/4=\bar u^\eta d_*^3 .                   \tag{5}
\]
The exponents possible in \(d_*\) and \(w_*\) are disjoint, since
their index times \(r\) is respectively 0 or \(1/3\) modulo one.
Also \(w_*(0)=a_*(0)=0\). If \(a_*=0\), (5) gives \(d_*\)
constant and \(w_*=0\), leaving no coefficient to attain the critical
weight. Hence \(a_*\ne0\). Its square is a cube, so it is a cube,
and the degree bound gives \(a_*=\alpha X^3,\ \alpha\ne0\). Thus
\(b'=1\) or \(3\).

When \(b'=3\), (5) forces \(d_*\) constant and \(w_*\) a nonzero
multiple of \(X^2\), so \(2r\equiv1/3\bmod1\) and \(r\ge2/3\).
Reading the coefficient of \(\pi\) in (4) modulo \(\pi^2\) gives
\[
                        2s_*a_*a_1+s_*^2w_*=0,
\]
where \(a_1\) is the next digit of \(a\). Indeed \(s,\lambda\)
are constant modulo \(\pi^2\), and both \(d_0^3\) and
\(w^3/3=(w/\pi)^3\) have zero first digit by cubing. This is
impossible by the orders at zero. Consequently \(r\) is a positive
integer.

## The two norm differences

We now have \(\lambda=1+3^rX\). The coefficients in (4) are integral
at three and \(w\equiv0\bmod3\). Set
\[
 N_g=B/(3A^3)=a+w-s/2,\qquad N_h=C/(3A^3)=a-w+s/2 .
\]
In the notation below \(G=g'+r'X,\ H=h'+q'X,\ I=b'+p'X,\ J=d'+p'X\)
are affine functions with \(I,J\) of the same slope. The symbols
\(M,L\) are constants. These entries arise from expanding \(g/A,h/A\)
in (2), or \(g^*/A,h^*/A\) in (3), using \(\rho=U\theta\).

* Forward, \(\theta^3=3u\lambda\), the two elements are
\(G+I\theta+M\theta^2,\ H+J\theta+L\theta^2\). Explicitly
\[
 G=(c+g_3T)/U,\quad I=g_1+g_4T,\quad M=Ug_2,
\]
and likewise for \(h\). Their norms are \(N_g,N_h\). Comparing
the coefficients of \(\theta^2\) in (2) gives, with \(a_0=\epsilon U\),
\[
 w=-3u\lambda\big(GL+HM+IJ-a_0(GJ+HI+3u\lambda ML)\big).        \tag{6}
\]
* Reciprocal, \(\theta^3=9u\lambda\), the elements are
\(G+I\theta+M\theta^2/3,\ H+J\theta+L\theta^2/3\), with
\[
 G=(g_4+g_1T)/A,\quad I=(g_3+cT)/(3U),\quad M=g_2,
\]
and similarly for \(h\). Again the norms are \(N_g,N_h\).
The coefficient of \(\theta\) in (3), now with \(a_0=U\), gives
\[
 w=3u\lambda\big(GJ+HI+u\lambda ML-a_0(GH+3u\lambda(IL+JM))\big). \tag{7}
\]

All these displayed affine entries and constants are integral at
three. For instance the two respective formulas for \(N_g\) are
\[
 G^3+3u\lambda I^3+9u^2\lambda^2M^3-9u\lambda GIM,\quad
 G^3+9u\lambda I^3+3u^2\lambda^2M^3-9u\lambda GIM.
\]
In ordinary coefficient valuation the three pure terms have pairwise
distinct orders modulo three when nonzero. The mixed term lies above
their minimum, since its order is their average plus one when all
are nonzero. Integrality of \(N_g\) forces the assertion, and
similarly for \(N_h\). Reducing the two norms gives
\[
               r'\equiv q'\equiv\alpha\ne0,\qquad
               g'\not\equiv h'\pmod3 .
\]
In the forward case \(2p'\equiv a_0r'\bmod3\). Indeed
\(b'+d'=\epsilon c+2g_4T_0\), and \(Ug'=c+g_3T_0\).
Multiplication by \(3^r\) gives the congruence. In the reciprocal
case \(p'=a_0(r'+q')\) exactly, since \(g_1+h_1=c\).

For any polynomial \(f\) set \(\partial f=f(1)+f(-1)-2f(0)\).
The displayed norm formulas give
\[
       \partial N_g\equiv 6g'(r')^2,\qquad
       \partial N_h\equiv 6h'(q')^2\pmod9 .
\]
The contributions of the terms with coefficient three vanish here
since \(\lambda\equiv1\bmod3\) and cubes of affine functions modulo
three have only constant and cubic terms. On the other hand
\(\partial w\equiv0\bmod9\). Indeed in the brackets of (6) and (7)
the quadratic coefficients modulo three are respectively
\[
 (p')^2-a_0(r'+q')p',\qquad (r'+q')p'-a_0r'q',
\]
both zero in their applicable cases by the slope relations. Also
\(9\mid\partial s\) since \(s\) is a polynomial in \(\lambda\)
with integral coefficients at three. This contradicts
\(N_g-N_h=2w-s\), because \(6(g'-h')\alpha^2\ne0\bmod9\).

## Verification scope

[Dec29AGIQuartic.lean](Dec29AGIQuartic.lean) verifies the total and
pair expansions, the norm multiplication identity, the two norm
differences and the final conflicts under the displayed local
conditions. Its theorems **forward** and **reverse** work in any
integral domain where three is prime. The printed axiom lists contain
only propext and Quot.sound. Alignment, factor allocation, degree and
valuation arguments, and identification of the local entries are on
paper. The restriction applies to rational sections of the indicated
degree. It gives no exclusion of an isolated integral triple.
