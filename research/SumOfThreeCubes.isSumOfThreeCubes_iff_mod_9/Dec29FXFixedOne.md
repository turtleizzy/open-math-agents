# Fixing the coefficient of the Eisenstein norm to one

Write \(I=\mathbf Z[\omega]\), \(E=\mathbf Q(\omega)\),
\(\omega^2+\omega+1=0\). For \(X=x+\omega y\) use
\(F(X)=x+y\), \(Q(X)=X\bar X=x^2-xy+y^2\).
At a rational prime \(p\) write \(I_p=I\otimes\mathbf Z_p\)
and \(E_p=E\otimes\mathbf Q_p\).

**Theorem 1.** The following conditions on an integer \(n\)
are equivalent.

* \(n\not\equiv4,5\bmod9\).
* There is one sign \(h\in\{1,-1\}\) such that for every positive
  integer \(m\) there are \(z,x,y\in\mathbf Z\) with
  \[
                   n=z^3+hQ(X),\qquad F(X)\equiv h\pmod m .           \tag{1}
  \]

One can use \(h=1\) for \(n\equiv0,1,2,6\bmod9\), and
\(h=-1\) otherwise among admissible residues. For nonzero \(n\)
there are infinitely many choices at each modulus. One can
select them with
\[
                 |z|\ll_{n,\epsilon}m^{4+\epsilon}\operatorname{rad}(m)^3,\qquad
            |x|+|y|\ll_{n,\epsilon}m^{6+\epsilon}\operatorname{rad}(m)^{9/2}
                                                                         \tag{2}
\]
for any fixed \(\epsilon>0\). Thus uniform exponents
\(7+\epsilon,21/2+\epsilon\) suffice, respectively.
One can also approximate the same fixed collection of exact
integral local triples with pair sum \(h\) at every requested
finite set of places. For this stronger approximation the
proof gives exponents 10 and 15. For moduli supported on a
given finite set of primes it gives exponents 4 and 6, with
constants allowed to depend on the set.

This gives a fixed coefficient in the approximate row, even
when the requested modulus is unbounded. It gives no small
absolute error in \(F(X)-h\). Its exact vanishing would recover
\(n=z^3+x^3+y^3\). There is no such conclusion here.

The first input is a global approximation theorem on an
affine surface, using the polynomial identity in
[CubeNorm](Dec29CubeNorm.md). In its special case for (1) the
globalization uses only elementary norms and CRT. The general
criterion also uses the global Artin map. For (2) we use
a single fixed algebraic chart for all moduli, with an
irreducibility calculation, estimates for curves over finite
fields, and completion of short sums.

## A finite-place approximation theorem

Take any nonzero integers \(n,h\), set
\[
           K=E(\sqrt[3]n),\qquad I_p^\circ=I_p\cap E_p^\times ,
\]
and use the abelian extension \(K/E\), possibly trivial.
Let \(S\) be a finite set of rational primes containing all
divisors of \(6nh\). Suppose for \(p\in S\) that
\[
        z_p\in\mathbf Z_p,\qquad X_p\in I_p^\circ,\qquad
                         z_p^3+hQ(X_p)=n .                           \tag{3}
\]
For each place of \(E\) over \(p\in S\) take the corresponding
component of \(X_p\). At all other places take the value 1,
obtaining an idele \(\mathcal X\) of \(E\).

**Theorem 2.** The data (3) can be approximated to arbitrary
simultaneous finite precision by integer solutions of
\(z^3+hQ(X)=n\) if and only if the Artin image of \(\mathcal X\)
in \(\operatorname{Gal}(K/E)\) is trivial. If so, at each
precision there are infinitely many solutions.

In particular, if every \(X_p\) is a local relative norm, the
approximation is possible. In this case the proof below may
omit class field theory altogether.

If a local \(z_p\) vanishes, replace it first by a small nonzero
value \(z'_p\) and multiply \(X_p\) by the square root near 1
of \(1-(z'_p)^3/n\). All required precisions may be preserved.
The ratio of the new and old \(X_p\) is near 1 and thus a
local cube, so the criterion is unchanged. If one also wants
to admit \(Q(X_p)=0\) in the statement, such a place has
\(z_p^3=n\), so \(K/E\) splits locally and no Artin condition
is needed there. Perturb \(X_p\) slightly to a point of
\(I_p^\circ\) and solve again for \(z_p\) near its nonzero value.

### Necessity and the local norm reduction

For an integral point with \(Q(X)\ne0\), at any \(p\notin S\)
either \(X\) is a unit or \(n=z^3\bmod p\). In the first case
units are norms in the unramified extension, and in the second
case \(n\) is a cube in \(\mathbf Q_p\) by Hensel's lemma, so
the extension splits over each component. Thus \(X\) is a
relative norm locally outside \(S\). The Artin image of the
principal idele of \(X\) is trivial. This proves necessity
by continuity, since sufficiently close approximations to
the data (3) have \(Q(X)\ne0\).

Conversely, by the [global reciprocity theorem, Sutherland,
Theorem 28.7](https://math.mit.edu/classes/18.785/2021fa/LectureNotes28.pdf#page=5),
trivial Artin image means
\[
                \mathcal X=b\,N_{K/E}(\mathcal Y)
\]
for \(b\in E^\times\) and an idele \(\mathcal Y\) of \(K\).
The local assertions just used follow also from
[local reciprocity](https://math.mit.edu/classes/18.785/2021fa/LectureNotes27.pdf).
In the local-norm case take \(b=1\) directly. For calculations
let the cubic algebra over \(E\) be \(L=E[\theta]\) with
\(\theta^3=n\). This is \(K\) in the noncube case and the
product of three copies of \(E\) in the cube case. Write
\(N\) for its relative norm. Local preimages may always be
taken in this algebra, since the product norm is surjective
in the cube case.

Enlarge \(S\) to contain all rational primes where \(b\) is
not a unit. At each added prime \(p\), \(1/b\) is a local
relative norm. We may choose \(z_p,X_p\) satisfying (3) there
with \(X_p\) a unit. Indeed choose a nonzero integral \(z_p\)
with \(n-z_p^3\) a unit (for instance \(z_p=p\)), and use
surjectivity of the unramified quadratic norm on units, or
the product norm in the split case. A unit is a local relative
norm in \(L/E\) there. Thus on this enlarged set every
\(X_p/b\) is a relative norm, and \(b\) is a unit elsewhere.

### A split-support approximation

Choose \(Y\in L\), integral in the basis \(1,\theta,\theta^2\)
over \(I\) outside \(S\), such that \(bNY\) approximates all
\(X_p\) as closely as required. Impose also that at every
rational prime \(q\notin S\) dividing \(Q(bNY)\), the integer
\(n\) is a cube in \(\mathbf Q_q\).

Here are the details. Choose local preimages of \(X_p/b\)
and clear denominators at \(S\) by a fixed positive integer
\(D\) supported there. Use
\[
            DY=A+B\theta+C\theta^2,\qquad A,B,C\in I.
\]
By CRT choose \(A\ne0\) and \(C\) in their prescribed classes.
When choosing \(B\), additionally take it to be a unit at
every prime outside \(S\) of \(Q(A)\), possible by CRT.
If \(q\equiv2\bmod3\) outside \(S\), cubing is bijective on
\(\mathbf F_q^\times\). Otherwise \(E\) splits at \(q\).
If \(n\) had no cube root modulo this \(q\), then
\(T^3-n\) would be irreducible modulo \(q\). The vanishing
of \(N(DY)\) in either component would force all three
coefficients zero there, excluded by the choice of \(B\).
Thus the required cube root always exists modulo \(q\),
and lifts.

### The rational map and its local values

Set
\[
        e=-hbNY/(1-\omega),\qquad k=Q(e)/h .
\]
Both are nonzero for sufficiently good approximation.
For rational parameters \(d\ne0\), \(v\), put
\[
\begin{aligned}
       u&=v+d,&
       w&=\frac{n-3k-u^3-v^3+3u^2 v}{3d},\\
       T&=uv+\omega w,&P_0&=u+\omega d,\\
       Z&=k(u+v)-Q(T),&
       C_0&=(Z+kP_0)T-k^2(2+\omega).
\end{aligned}                                                       \tag{4}
\]
By the [cube plus norm identity](Dec29CubeNormLift.lean),
valid over the rationals by the same polynomial expansion,
\[
                     nk^3=Z^3+Q(C_0).
\]
Consequently the following row has \(n=z^3+hQ(X)\),
\[
             z=Z/k,\qquad
             X=\frac{C_0}{k\bar e(1+\omega)} .                       \tag{5}
\]

At \(p\in S\) take the exact model values
\[
      e_p=-hX_p/(1-\omega),\qquad
      k_p=Q(e_p)/h,\qquad
      u_p=z_p,\qquad v_p=0 .
\]
Then \(3k_p=n-z_p^3\), \(d_p=z_p,\ w_p=0\), and (5) gives the prescribed row
since \((2+\omega)/(1+\omega)=1-\omega\).
By continuity it suffices first to choose \(e\) as above
sufficiently close, then \(d,v\) close to \(z_p,0\). This
gives integrality and all desired precisions at \(S\).

At every new \(q\notin S\) dividing \(Q(e)\), choose a local
cube root \(a_q\) of \(n\), which is a unit. Take
\(u=a_q,\ v=0,\ w=-k/a_q\). Here \(k\) is integral, \(T\)
is divisible by \(k\), and consequently \(k\mid Z\).
The output (5) is integral, since \(k/\bar e=e/h\) is integral.
In fact it suffices to choose \(d\equiv a_q,\ v\equiv0\)
modulo \(q^{v_q(k)}\). In (4) the denominator \(3d\) is
a unit there, and \(T\) remains divisible by \(k\).

### Clearing the remaining denominator by a second cubic norm

Call the enlarged set including these new \(q\)'s \(S'\).
Write \(D_1=n-3k\). We can and do arrange that \(D_1\ne0\)
is a cube in \(\mathbf Q_p\) for every \(p\in S'\).
At primes of \(S\) this follows by approximating \(z_p^3\)
closely enough, since \(z_p\ne0\). At each new \(q\) it
follows from \(D_1\equiv n\bmod q\). Outside \(S'\) the
number \(D_1\) is integral.

Use the norm
\[
        d=r^3+D_1s^3+D_1^2t^3-3D_1rst
\]
in the rational algebra on \(\lambda^3=D_1\). Locally if
\(\xi^3=D_1\ne0\), a preimage of any desired \(d_p\) is
\[
       (r,s,t)=
       \left(\frac{2+d_p}3,\frac{d_p-1}{3\xi},
                          \frac{d_p-1}{3\xi^2}\right).
\]
This follows by expansion, or by putting \(d_p\) on the
linear component associated to \(\xi\), and 1 on the
remaining quadratic algebra. Take \(d_p=z_p\) on \(S\)
and \(d_q=a_q\) on \(S'\setminus S\). At each new \(q\)
the preimage is integral.

Clear denominators at \(S\) and use CRT to approximate these
preimages with \(r,s,t\) integral outside \(S\). Thus \(d\)
is a nonzero integer arbitrarily close to the targets at
\(S\) and correct modulo \(q^{v_q(k)}\) at the new primes.
When choosing \(r\), also require \(r\ne0\) and \(r\) a unit
at every prime outside \(S'\) dividing \(D_1\). When choosing
\(s\), require \(s\) a unit at every prime outside \(S'\)
dividing \(r\). All these conditions are compatible by CRT.
Consequently every prime \(\ell\notin S'\) dividing \(d\)
has \(D_1\) a unit cube in \(\mathbf Q_\ell\). Indeed,
if \(\ell\mid D_1\) then \(d\equiv r^3\ne0\bmod\ell\).
If \(\lambda^3-D_1\) were irreducible modulo \(\ell\), then
vanishing of the norm would force \(r,s,t\) all zero
modulo \(\ell\), which is impossible. A root lifts because
\(\ell\nmid3D_1\).

Finally take \(v\in\mathbf Z\) arbitrarily small at the
places of \(S\), zero modulo \(q^{v_q(k)}\) at the new
primes, and with
\[
             v^3\equiv-D_1\bmod \ell^{v_\ell(d)}
              \quad(\ell\notin S',\ \ell\mid d).
\]
This is a nonempty arithmetic progression by CRT. Since
\[
      D_1-u^3-v^3+3u^2v=D_1+v^3+d(3v^2-d^2),
\]
the value \(w\) is integral outside \(S'\). All the remaining
denominators in (4) and (5) are units there. The earlier
local checks apply on \(S'\). The row is therefore integral
everywhere and meets the requested precisions. For fixed
\(d,k\), \(w\) has leading term \(v^3/(3d)\) as a polynomial
in \(v\), so \(z\) has degree 6 with leading term
\(-v^6/(9d^2 k)\). This proves infinitude and Theorem 2.

## Exact local pairs for a fixed sign

It suffices to work at a signed level \(N\equiv0,1,2,6\bmod9\)
with coefficient \(h=1\). We exhibit, at every \(p\),
\[
  X_p=x_p+\omega(1-x_p)\in I_p^\circ,\quad
  z_p\in\mathbf Z_p\setminus\{0\},\quad
  z_p^3+Q(X_p)=N,\qquad X_p\in N_{L_p/E_p}(L_p^\times),             \tag{6}
\]
where \(L_p=E_p[\theta]\), \(\theta^3=N\).
Here \(N\ne0\). Almost everywhere both \(z_p\) and \(X_p\)
can be taken units.

* For \(p\mid N,\ p\ne3\), use \(X_p=1\), \(z_p^3=N-1\).
  The simple root \(-1\bmod p\) lifts.
* For \(p=2\) with \(N\) odd, take \(z_p=2\) and lift
  \(x_p=0\bmod2\) in \(3x_p^2-3x_p+1=N-z_p^3\).
  The cubic algebra splits over \(E_p\), since \(N\) is a
  cube in \(\mathbf Q_2\).
* For \(p=3,\ N\equiv0,2\bmod9\), use again \(X_p=1\),
  \(z_p^3=N-1\). Units congruent to \(1\) or \(-1\)
  modulo 9 are cubes in \(\mathbf Q_3\), as follows by
  expanding \((1+3t)^3\) and lifting for \(t\).
* For \(p=3,\ N\equiv1\bmod9\), use \(z_p=9\) and lift
  \(x_p^2-x_p=(N-1-z_p^3)/3\) from \(x_p=0\bmod3\).
  The cubic algebra splits.
* For \(p=3,\ N=3d\equiv6\bmod9\), let
  \[
       J=1+2\omega,\qquad s=\frac{d^2-1}{3+9d^2},\qquad
       X_p=\frac{(1+\omega)(1+3Js)}2 .
  \]
  Here \(s\in\mathbf Z_3\), \(F(X_p)=1\), and
  \(Q(X_p)=(1+27s^2)/4\equiv7\bmod9\).
  Thus \(z_p^3=N-Q(X_p)\equiv-1\bmod9\) is soluble.
  For the norm condition, the choice of \(s\) gives
  \[
      X_p=\frac{1-9s}{4}(1+Jd^2),\qquad
       1+Jd^2=N_{L_p/E_p}(1+\theta^2/J).
  \]
  The second identity uses \(J^2=-3\). Every rational
  3-adic unit is also a norm in this algebra. Indeed
  \(N_{L_p/E_p}(1+r\theta)=1+3dr^3\) for \(r=0,1,-1\)
  supplies all classes \(1\bmod3\) modulo 9. Signs and
  scalar cubes supply the rest. In particular
  \((1-9s)/4\) is a norm.
* Suppose \(p>3\) does not divide \(N\). Look for a smooth
  solution of \(z^3+3x^2-3x+1=N\) over \(\mathbf F_p\).
  If \(4N=1\bmod p\), take \(z=-3,\ x=1/2+3\).
  Otherwise the projective closure is a smooth plane cubic
  with one point at infinity. The
  [Hasse–Weil bound](https://www.mathe2.uni-bayreuth.de/stoll/teaching/ArithHypKurven-SS2019/Skript-ArithHypCurves-pub-screen.pdf#page=15)
  gives at least \(p-2\sqrt p>0\) affine points. For \(p>30\)
  in this smooth case one can exclude all points with \(z=0\)
  or \(Q(X)=0\), at most eight points in total.
  Lift by Hensel's lemma. In the small cases one may perturb
  the free parameter in the local smooth chart to avoid
  the finitely many points with \(zQ(X)=0\). If \(N\)
  is a cube in \(\mathbf Q_p\), the norm condition is automatic.
  Otherwise \(z^3\ne N\bmod p\), so \(X_p\) is a unit.
  The unramified norm on units is surjective. More explicitly
  in this last case \(p\equiv1\bmod3\), and in each split
  component of \(E_p\) the classes modulo cubes of units
  are generated by \(N=N_{L_p/E_p}(\theta)\). Multiplication
  by scalar cubes handles the entire unit group.

For \(N=0\), \(z=-1,\ X=1\) already works. For any nonzero
\(N\) in these classes, use Theorem 2 in the local-norm
case, with \(S\) containing the prime divisors of \(6Nm\).
This gives \(F(X)\equiv1\bmod m\). For other admissible
\(n\), choose \(N=-n\) and negate both \(z\) and \(X\), taking
\(h=-1\). Conversely, (1) for \(m=9\) gives
\(n\equiv z^3+x^3+y^3\bmod9\), since \(F(X)Q(X)=x^3+y^3\).
This proves the equivalence in Theorem 1.

## A fixed polynomial chart for the height bound

Continue to use \(N\equiv0,1,2,6\bmod9\), \(N\ne0\), and \(h=1\).
The large-prime lemma below holds with an absolute threshold.
Take \(S_0\) to contain all primes up to this threshold and
all primes dividing \(6N(4N-1)\). Apply Theorem 2 once at
\(S_0\) using (6), taking the approximation \(a,X_0\) sufficiently
close to these data. In particular \(aQ(X_0)\ne0\). Fix
\[
       e=-X_0/(1-\omega),\qquad k=Q(e),\qquad N-3k=a^3.
\]
The key is that \(N-3k\) is now a global cube. In (4) put
\[
\begin{aligned}
 v&=-a+d b,\qquad u=v+d,\\
 w&=a^2 b-a d b^2+d^2 b^3/3+v^2-d^2/3 .
\end{aligned}                                                       \tag{7}
\]
Thus \(d,b\) are free variables. With fixed denominators, (4),
(5), and (7) define polynomials in \(d,b\) over \(\mathbf Q\).
The identity \(N=z^3+Q(X)\) holds identically. Write
\(H(d,b)=F(X)-1\).

For \(p\in S_0\), the polynomial \(H\) has an integral local
zero with \(d\ne0\), integral outputs, and nonvanishing
gradient over \(\mathbf Q_p\). Indeed, start with
\(a=z_p,\ X_0=X_p,\ d=z_p,\ b=1\), for which (4) is the
exact section used in Theorem 2. In (4) with \(d\) held
fixed, at \(v=0\) the derivative of \(T\) in \(v\) equals
\(d\), since \(w_v=0\). Here \(T=0,\ z=d=z_p\), and therefore
\[
            \partial_v X=z_p^2(1-\omega)/\bar e
                         =-z_p^2 X_p/k.
\]
Consequently \(\partial_b H=-z_p^3/k\ne0\). The simple-root
property persists for all sufficiently close \(a,X_0\)
satisfying the norm equation, by Hensel's lemma over the field.
This is the precision imposed in the one application of
Theorem 2. Closeness also preserves integrality of the output.

### Further primes of the fixed denominator

Include in \(S_1\supseteq S_0\) all primes of \(k\). At each
added prime \(p\), \(e\) is integral and \(a\) a unit. Use (4)
in a neighborhood of \((d,v)=(a,0)\). There \(T=0\), and
the map \((d,v)\mapsto T\) has invertible derivative over
\(\mathbf Z_p\), since \(T_v=a,\ T_d=-a\omega\). Thus one
can solve there uniquely and analytically for \(d,v\) at
every \(T\in p I_p\), by multivariate Hensel lifting. Set
\(T=\bar e R\), with \(R\) integral, requiring \(\bar e R\)
zero modulo \(p\). The output is integral since
\[
             z=u+v-Q(R),\qquad
             X=-\omega(z+P_0)R-(1-\omega)e .                        \tag{8}
\]
We need \(F(X)=1\).

If \(e\) has one unit component and one nonunit component,
then \(E_p\) is split. Vary \(R\) on the coordinate line
annihilated by \(\bar e\bmod p\), setting the other component
identically zero. Modulo \(p\), \(Q(R)=0\) and
\(-\omega(z+P_0)=(1-\omega)a\). Thus \(F(X)-1\) is linear
with nonzero slope on this line. Here \(F\) is nonzero on
each of the two coordinate lines for \(p\ne3\). The simple
root lifts, since the derivatives of \(d,v\) in the chosen
coordinate vanish modulo \(p\).

Otherwise \(e\in p I_p\). Vary \(R\) freely. Modulo \(p\)
the equation is
\[
          F\big((a(1-\omega)+\omega Q(R))R\big)-1=0.
\]
The homogeneous cubic part \(Q(R)F(\omega R)\) has a simple
rational zero in the projective line, at \(F(\omega R)=0\).
Indeed \(F\) is nonzero on each split coordinate line over
the algebraic closure. Hence the projective plane curve has a
smooth rational point at infinity. Its unique geometric
component there is defined over \(\mathbf F_p\) and occurs
with multiplicity one. The Weil bound on this component and
Bézout give a smooth affine rational point for all sufficiently
large \(p\), uniformly as the degree is bounded. This lifts
by Hensel since all derivatives of \(d,v\) in \(R\) vanish
modulo \(p\).

Both cases give an integral local pair \(d,b=(v+a)/d\)
with \(d\) a unit. The gradient of \(H\) is nonzero over
\(\mathbf Q_p\) since the pulled-back equation has nonzero
derivative in some \(R\)-direction.

### Nonconstant projection

We will solve locally in \(d\) while varying \(b\) on an
open set. Here is a useful fact over \(\mathbf Q_p\) for
\(p\in S_1\), and also over \(\overline{\mathbf F}_p\) for
\(p\notin S_1\). No line \(b=\beta\) lies in \(H=0\).

Indeed in (7) the degree-two term of \(T\) as a polynomial
in \(d\) is
\[
        d^2 R(\beta),\qquad
        R(t)=t(t+1)+\omega(t^3+3t^2-1)/3
             =\omega(t-\omega)^3/3.
\]
If \(Q(R(\beta))\ne0\), then \(z\) has degree four.
Otherwise \(\beta=\omega\) or \(\omega^2\) over the algebraic
closure. One component of \(T\) vanishes identically by the
formula
\[
               3dT=\omega\big((v-\omega d)^3+a^3\big).
\]
Then \(z=(2\beta+1)d-2a\) has degree one. If \(H\) vanished
identically on the line, we would have
\[
                   4N-1=4z^3+3(2x-1)^2 .
\]
Since \(4N-1\ne0\), \(2x-1\) and \(z\) are coprime. The
degrees require \(2\deg(2x-1)=3\deg z\), and differentiation
gives \(2x-1\mid z'\), impossible for the indicated degrees
in characteristic zero or any characteristic greater than 6.

In particular, at the finitely many primes of \(S_1\) one
can perturb along the smooth local arc to ensure
\(\partial_d H\ne0\). For instance if \(\partial_b H\ne0\)
and \(\partial_d H\) vanished on the entire arc, then \(b\)
would have identically zero derivative as a convergent power
series in \(d\) in characteristic zero, so would be constant.
After a sufficiently small perturbation integrality persists.
There is therefore a fixed residue class of \(b\) at each
such prime throughout which an integral root \(d\) exists,
depending continuously on \(b\), with integral outputs.


### The large-prime lemma

Over \(\mathbf F_p\), \(p\) sufficiently large, suppose
\(k=Q(e)\ne0,\ a^3=D=N-3k,\ N(4N-1)\ne0\).
We claim that \(H=0\) has a geometrically irreducible
component defined over \(\mathbf F_p\), occurring with
multiplicity one and meeting \(d\ne0\). The degree is
absolutely bounded. In particular the preceding projection
argument applies to this component.

Initially use \(d\ne0,\ t=v/d,\ s=d^3\), and put
\[
  U=\omega D/3,\quad B=s R(t)+U,\quad
  M=3t+2+\omega,\quad L(V)=F(-\omega e V).
\]
Thus \(B=dT\). Over the algebraic closure the two coefficients
of \(L\) in split coordinates are nonzero. Since
\(F(X)=L(C_0)/k^2\), the equation \(H=0\) becomes
\[
   P(t,s)= Q(B)L(B)-k s L(MB)+k^2s(L(2+\omega)+1)=0.              \tag{9}
\]
In the reciprocal coordinate \(y=1/s\), write
\(P^*(t,y)=y^3P(t,1/y)\). At \(y=0\) its value is
\[
       A(t)=Q(R(t))L(R(t)),\qquad
        Q(R(t))=(t^2+t+1)^3/9 .
\]
The roots of \(L(R(t))\) are simple and different from
\(\omega,\omega^2\). In fact over the algebraic closure
this polynomial is a sum, with both coefficients nonzero,
of \((t-\omega)^3\) and \((t-\omega^2)^3\). This gives three
distinct projective roots, at most one at infinity.

If \(L(\omega)=0\), the factor \(L(R(t))\) is a nonzero
multiple of \(t(t+1)\). Already
\(P^*(t,x^3)=0\) has a smooth rational point at \(t=x=0\),
by its \(t\)-derivative. Its unique geometric component
through the point is defined over \(\mathbf F_p\), occurs
simply and meets \(x\ne0\). The change \(x=1/d,\ b=t+a x\)
is invertible there, proving the claim.

Assume now \(L(\omega)\ne0\). We first treat \(D\ne0\).
Over \(K_0=\overline{\mathbf F}_p(t)\), the polynomial \(P^*\)
is cubic in \(y\), with leading coefficient
\(Q(U)L(U)\) a nonzero constant. If reducible, it has a root
\(g\in K_0\), necessarily a polynomial in \(t\) dividing
\(A(t)\). The degrees of the coefficients of \(y^j\) are
at most \(9-3j\), with equality for \(j=0,3\). Comparing
degrees gives \(\deg g=3\). The highest terms in
\(P^*(t,g(t))\) come from
\[
              Q(R(t)+g(t)U)L(R(t)+g(t)U).
\]
In the other terms the degree is at most 7. Thus, if the
leading coefficient of \(g\) is \(c\), one must have
\((1+cD)^3=0\), giving \(c=-1/D\).

At \(t=\omega\), with the first component corresponding to
the indicated root \(\omega\), put \(J=\omega-\omega^2\).
Then \(R=(0,-\omega^2J)\). The coefficient of \(y\) in
\(P^*\) there is
\[
    L(R)\big(-DJ/3-kJ\big)=-L(R)NJ/3\ne0 .
\]
Indeed \(R\bar U+\bar R U=-DJ/3\), and the second component
of \(M\) is \(J\). At \(t=\omega^2\) the interchanged
calculation has the same nonvanishing. If \(g\) vanishes
at either of these points, its order there is exactly three,
by comparing the constant and linear terms of \(P^*(t,g)\).
For example at the first point
\(g=-(t-\omega)^3/D\). With \(s=1/g\), the first component
of \(B\) is identically zero and the second has a pole of
order three at \(t=\omega\). Thus \(Q(B)=0\) but \(L(MB)\)
has a pole, contradicting (9). The other point is identical
after interchanging the components.

It follows that \(g=-L(R)/L(U)\), by the degree, roots and
leading coefficient. Then \(L(B)=0\), so (9) would make
\(L(\omega B)=L(MB)\) constant. The two forms \(L,L(\omega\,\cdot)\)
are independent, so \(B\) would be constant. This is impossible
since the two components of \(R\) are not proportional.
Thus \(P^*\) is irreducible over \(K_0\), and also absolutely
irreducible as a bivariate polynomial by its constant leading
coefficient in \(y\).

If \(D=0\) and \(L(\omega)\ne0\), the reciprocal equation is
\[
      A(t)-k L(MR)y+k^2(L(2+\omega)+1)y^2=0.
\]
For nonzero quadratic coefficient its discriminant has degree
nine, since \(\deg L(MR)\le4\), and is not a square over
\(K_0\). In the linear case \(L(MR)\) is nonzero at each
finite root of \(L(R)\), by independence of \(L,L(\omega\,\cdot)\).
Thus in either case the unique component dominating \(t\)
is geometrically irreducible, occurs simply, is defined over
\(\mathbf F_p\), and contains the points \(y=0\) at the
finite roots of \(L(R)\). For the linear case these points
are away from any factor depending on \(t\) alone.

To finish in both \(D\)-cases, at any one of these simple
geometric roots of \(L(R)\), the \(t\)-derivative at \(y=0\)
is nonzero. Thus \(y\) has order one on the component there.
It cannot be a cube in the geometric function field, so the
base change \(y=x^3\) remains geometrically irreducible on
this component. It is generically separable and the component
still occurs simply. Returning by \(x=1/d,\ b=t+a x\) on
\(x\ne0\) proves the claim.

### Choosing a short parameter and lifting

For \(p\notin S_1\), use one component from the large-prime
lemma. By the nonconstant projection to \(b\) and the
absolute degree bound, this projection is separable for
sufficiently large \(p\). Denote by \(w_p(b)\) the number
of points over that \(b\) on the component defined over
\(\mathbf F_p\), counting only rational points with
\(d\ne0,\ \partial_d H\ne0\). The multiplicity-one conclusion
and separability justify deleting only a bounded number
of points by Bézout. In particular \(w_p\) is bounded by an
absolute constant. The Weil bound and the Bombieri estimate
for a linear coordinate on an absolutely irreducible plane
curve give
\[
   \frac1p\sum_b w_p(b)=1+O(p^{-1/2}),\qquad
   \left|\frac1p\sum_b w_p(b)\exp(2\pi i jb/p)\right|
                       \ll p^{-1/2}\quad(p\nmid j).                \tag{10}
\]
See [von zur Gathen, Karpinski and Shparlinski, Sections 1–2,
especially the proof of Lemma 2.1](https://theory.cs.uni-bonn.de/marek/publications/paper_cc.pdf#page=5).
The projection is nonconstant with degree less than \(p\).
If the component is a line, the same assertions follow by
a complete linear sum with a bounded number of deletions.
All constants are uniform. The fixed initial threshold in
\(S_0\) is chosen large enough for all these assertions and
positive mean.

Let \(M_0=\prod_{p\mid m,\ p\notin S_1}p\) and let
\(w(b)=\prod_{p\mid M_0} w_p(b)\). On the fixed progression
of \(b\) from \(S_1\), the sum of \(w\) over \(J_0\)
consecutive indices is
\[
           J_0\mu+O(\sqrt{M_0}\,m^{o(1)}),\qquad \mu\gg m^{-o(1)} .
\]
Indeed the mean is the product of the local means. A normalized
Fourier coefficient of conductor \(c\mid M_0\) is bounded by
\(C^{\omega_0(M_0)}/\sqrt c\) by CRT and (10), where
\(\omega_0\) counts distinct primes and \(C\) is absolute.
The sum of the absolute geometric sums at frequencies of
conductor \(c>1\) is \(O(c\log(2c))\), since the step is
coprime to \(M_0\). Summing over divisors gives the error
by the divisor bound.

Hence for every \(\delta>0\) one can choose
\[
              1+|b|\ll_{N,\delta} \sqrt{M_0}\,m^\delta
\]
with positive weight. Keep \(b\) fixed. At each
\(p\mid M_0\) lift a counted point by Hensel in \(d\)
to the requested precision. At \(S_1\) use the integral
local roots already obtained, allowing a fixed increase
in precision for the denominators of the output polynomials.
CRT gives \(d\ne0,\ |d|\ll_N m\). The output is integral
at every place and satisfies (1). From (7) and (4),
\[
       |z|\ll_N(1+|d|)^4(1+|b|)^6,\qquad
       |x|+|y|\ll_N(1+|d|)^6(1+|b|)^9 .
\]
Taking \(9\delta\le\epsilon\) gives (2).

For the assertion on fixed local triples choose one local
zero \((d_p,b_p)\) as constructed at each prime, including
simple lifts of points from (10) at all primes outside
\(S_1\). Take both \(d,b\) by CRT to the desired precision
at every prime dividing \(m\), including again fixed precision
offsets on \(S_1\). Both are then \(O_N(m)\). This proves
the asserted bounds with exponents 10 and 15. For a given
finite set of prime factors one can instead fix a single
integer \(b\) satisfying all the required open conditions
at once, and take fixed local roots for this \(b\) at these
places and at \(S_1\). Then \(d=O_N(m)\) suffices and gives
exponents 4 and 6. The latter fixed local triples may depend
on the permitted prime support.


## Degree of formal coverage

[FixedOne](Dec29FXFixedOne.lean) checks the polynomial identity
over a commutative ring, extraction of \(n=z^3+hQ(X)\) in a
domain, cleared seed identities, the quotient formulas for
a face divisible by \(k\), the second norm section, and the
remainder formula for \(w\).
[FixedOneChart](Dec29FXFixedOneChart.lean) checks the linear
test for \(F\), (7), the reciprocal polynomial identity (9)
in coordinates, the leading norm, scalar identities at the
poles, the model in (8) and a cleared first-order seed calculation.
[FixedOneWild](Dec29FXFixedOneWild.lean) checks the cleared
wild local identities, some elementary curve identities,
and the sign and residue calculations. The three modules
were replayed with the printed axioms restricted to
\(\mathrm{propext}\), \(\mathrm{Classical.choice}\) and
\(\mathrm{Quot.sound}\). The global theorems, local fields,
reciprocity, irreducibility and analytic estimates are
paper proofs. There is no claim that these have been
formalized.
