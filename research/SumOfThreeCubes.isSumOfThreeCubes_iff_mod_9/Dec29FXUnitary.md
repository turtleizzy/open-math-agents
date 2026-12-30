# A prescribed integral unitary orbit with one linear mark left

Put \(\mathcal O=\mathbb Z[\omega]\), \(\omega^2+\omega+1=0\),
\(k=\mathbb Q(\omega)\), and use \(N_2(b)=b\bar b\).
Write \(\ell(y+z\omega)=y+z\). Our Hermitian form is
\[
    J=\begin{pmatrix}1&0&0\\0&0&1\\0&1&0\end{pmatrix},\qquad
    \mathcal U=\{A\in {\rm GL}_3(\mathcal O):\bar A^t J A=J\}.
\]
Consider
\[
 X_0=\begin{pmatrix}0&0&1\\1&0&0\\0&n&0\end{pmatrix},\qquad
 M(x,b,e)=
 \begin{pmatrix}x&0&\bar b\\ b&\omega x&0\\0&e&\omega^2 x\end{pmatrix}.
\]
For integers \(x,e\) and \(b\in\mathcal O\), these matrices are
\(J\)-self-adjoint. The second has characteristic polynomial
\(s^3-x^3-eN_2(b)\). When \(e=\ell(b)\) this is
\(s^3-x^3-y^3-z^3\).

**Theorem.** Let \(n\ne0\) be any integer. The following are equivalent.

1. \(n\not\equiv4,5\bmod9\).
2. For every positive integer \(m\) there are
   \(x,e\in\mathbb Z,\ b\in\mathcal O,\ A\in\mathcal U\), with
   \[
       A X_0 A^{-1}=M(x,b,e),\qquad e\equiv\ell(b)\pmod m .
   \]

In the construction for 2 one can have all the following simultaneously.

* \((b,\bar b)=\mathcal O\), \(\gcd(N_2(b),3mn)=1\).
* One may prescribe any determinant in the following table.

  | \(n\bmod9\) | \(\det A\) |
  |---|---|
  | \(0\) | \(\pm1,\pm\omega^2\) |
  | \(\pm1,\pm2\) | all six units |
  | \(\pm3\) | \(\pm\omega\) |
* For fixed \(n\), as \(m\to\infty\), using entrywise maximum norms,
  \[
   |b|\ll_n m^{3+o(1)},\quad |x|\ll_n m^{7+o(1)},\quad
   |e|\ll_n m^{15+o(1)},\quad \|A\|\ll_n m^{11+o(1)}.
  \]
* For each fixed \(m\), one can alternatively let \(|b|\) be
  arbitrarily large and retain the first two bullets and the
  congruence.

There is an **orientation restriction**. Even
\[
      A X_0 A^{-1}\equiv M(x,b,\ell(b))\pmod{9\mathcal O},
      \qquad A\in\mathcal U
\]
forces the indicated table. In particular at \(n\equiv\pm3\bmod9\)
the special unitary orbit of \(X_0\) misses the target already modulo nine. The construction
uses a single allowed determinant at every modulus. Equivalently
it uses one special unitary orbit after changing the initial matrix
by \(\operatorname{diag}(\omega,1,1)\) in the determinant-\(\omega\)
case.

A criterion at the end describes membership of an **individual**
marked row in the integral orbit, in terms of an ideal class up to
conjugation-stable ideals. These results are separate from those
for [ordinary integer matrix conjugacy](Dec26GCMatrix.md). In the
present theorem all the entries of the displayed matrix have the
specified shape exactly, with only the last linear condition imposed
by congruence. The construction has no small absolute error in
this last condition. For small relative error without the unitary
orbit condition, see [integral quotients](Dec28Fraction.md). There
is no conclusion here that \(e=\ell(b)\) can be attained.

## A parabolic conjugator

For \(b\ne0\) set
\[
 P=D_b U_x,\quad D_b=\operatorname{diag}(1,b,1/\bar b),\qquad
 U_x=\begin{pmatrix}1&-\omega x&0\\
                 0&1&0\\\omega^2 x&\omega x^2&1\end{pmatrix}.
\]
Both factors are \(J\)-unitary over \(k\). Whenever \(x^3+eN_2(b)=n\),
\[
                  P X_0=M(x,b,e)P.                              \tag{1}
\]
The same equation holds over a quotient of \(\mathcal O\) when
\(b,\bar b\) are invertible there.

Write \(R=\mathcal O[\theta]=\mathcal O[s]/(s^3-n)\) and
\(K=k\otimes_{\mathcal O}R\). We use the algebra notation even if
\(n\) is a cube. Extend the bar by \(\bar\theta=\theta\), and put
\(\sigma(\theta)=\omega\theta,\ \sigma|_k=1\). Write
\(N(h)=h\,\sigma h\,\sigma^2 h\). Use the vector convention
\[
               (u,v,w)^t\ \longleftrightarrow\ w+u\theta+v\theta^2 .
\]
Then \(X_0\) is multiplication by \(\theta\), and the Hermitian
pairing of \(r,s\in K\) is the coefficient of \(\theta^2\) in
\(\bar r s\). The centralizer of \(X_0\) in the matrix algebra
consists precisely of the matrices \(C(a)\) of multiplication
by \(a\in K\), since a commuting map is determined by the image
of 1. In particular
\[
        \det C(a)=N(a),\qquad
        C(a)\text{ is }J\text{-unitary}\ \Longleftrightarrow\
                           a\bar a=1.                            \tag{2}
\]
The determinant formula and the centralizer description for
endomorphisms work over quotients too.

To prove the orientation restriction, first let \(n\equiv\pm3\bmod9\).
Taking determinants
in the congruence gives \(x^3+y^3+z^3\equiv\pm3\bmod9\). The three
entries are therefore all \(1\bmod3\) or all \(-1\bmod3\), since
each cube is \(0,1,-1\bmod9\). Thus \(b\equiv\mp\omega^2\bmod3\),
a unit, and \(b/\bar b\equiv\omega\bmod3\).
By (1) the matrix \(P^{-1}A\) centralizes \(X_0\bmod3\). For
\(a=w+u\theta+v\theta^2\),
\[
            N(a)=w^3+nu^3+n^2v^3-3nwuv .
\]
Modulo \(3\mathcal O\) this is \(w^3\), and every unit cube in
\(\mathcal O/3\mathcal O\) is \(\pm1\), by cubing the two coefficients.
Hence \(\det A\equiv\pm\omega\bmod3\mathcal O\). The six units of
\(\mathcal O\) have distinct reductions, as required.

If \(9\mid n\), the cube table gives either all three entries
divisible by three or a permutation of \(0,1,-1\bmod3\).
If \(3\mid x\), the target matrix modulo \(1-\omega\) would vanish,
impossible since \(X_0\) has entries equal to one. Thus
\(b\equiv\pm1\) or \(\pm\omega\bmod3\), and the same centralizer
argument gives \(\det A=\pm1\) or \(\pm\omega^2\).
There is no further restriction to check at the other admissible
residues.

## An integral conjugator from one generator

Suppose \(h\in R\), \(\epsilon\in\{1,\omega,\omega^2\}\) and
\[
      b=\epsilon\overline{N(h)}\ne0,\quad
      (b,\bar b)=\mathcal O,\quad
      h,\sigma h,\sigma^2h\ \text{pairwise coprime in }R.
                                                                    \tag{3}
\]
Then
\[
                 \mathbb Z/N_2(b)\ \simeq\
                 \mathcal O/(\bar b)\ \simeq\ R/(h)                \tag{4}
\]
by inclusion of constants. Indeed an element of \(\mathcal O\)
divisible by \(h\) is divisible by its three conjugates, hence by
\(N(h)\). The quotient after division by \(N(h)\) belongs to
\(R\cap k=\mathcal O\). Likewise a rational integer divisible by
\(\bar b\) is divisible by \(b\bar b\). These injections are
bijections since all three orders are \(N_2(b)\), by the
determinant of multiplication.

Take \(x\) satisfying \(\theta\equiv\omega^2x\bmod h\), possible
by (4). Then \(N_2(b)\mid n-x^3\). With \(e=(n-x^3)/N_2(b)\) put
\[
                        A=P C(h/\bar h).
\]
It conjugates by (1) and is unitary by (2), with determinant
\((b/\bar b)N(h)/\overline{N(h)}=\epsilon^2\).
It remains to check integrality.

For \(l\in R\), let
\[
            r=b(h/\bar h)l=w+u\theta+v\theta^2\in hR .
\]
This is integral by (3), since \(\bar h\mid b\) in \(R\).
It satisfies
\(w+\omega^2xu+\omega x^2v\equiv0\bmod\bar b\) by (4).
Also \(\theta-\omega x\in\bar hR\), so \((\theta-\omega x)r\in bR\).
Its coefficients yield \(u\equiv\omega xv,\ w\equiv\omega x u\bmod b\).
These imply \(w+\omega^2xu+\omega x^2 v\equiv0\bmod b\) as well.
Consequently
\[
          A l=\left((u-\omega xv)/b,\ v,\
             (w+\omega^2xu+\omega x^2v)/(b\bar b)\right)^t
\]
is integral. The determinant being a unit, \(A\in\mathcal U\).

## Compatible local choices

Take \(\epsilon\in\{1,\omega,\omega^2\}\) with
\(\pm\epsilon^2\) in the table. Replacing the final conjugator by
its negative gives the other sign if desired. For a prime \(p\) let \(\mathcal O_p=\mathcal O\otimes\mathbb Z_p\)
and \(R_p=R\otimes\mathbb Z_p\), allowing products. We show that
there exist \(h_p\in R_p,\ x_p\in\mathbb Z_p\), with
\[
  b_p=\epsilon\overline{N(h_p)}\in\mathcal O_p^\times,\qquad
                x_p^3+\ell(b_p)N_2(b_p)=n.                       \tag{5}
\]

At three we use that the cubes of units in \(\mathbb Z_3\) are
the two classes \(\pm1\bmod9\). For example, for a sign \(s\) the
polynomial \(((s+3t)^3-s)/9\) reduces to \(t\bmod3\), with
unit derivative. For \(\epsilon=1,\omega\) we can use \(b_3=\epsilon u\), with
\(u\) rational over \(\mathbb Q_3\), and hence \(\ell(b_3)N_2(b_3)=u^3\).
Take \(u=1,\ x_3^3=n-1\) if \(9\mid n\), and take
\(u=s,\ x_3^3=n-s\) if \(n\equiv2s\bmod9\) for \(s=\pm1\).
In both cases \(h_3=u\) works. For \(n\equiv s\bmod9\) take
\(x_3=0,\ u^3=n\). Here \(u\) is a norm because \(N(1+s\theta)=
1+sn\equiv2\bmod9\), which generates the unit classes modulo
unit cubes, and all scalar cubes are norms.

For \(\epsilon=\omega^2\), if \(n\equiv s\) or \(3s\bmod9\)
for \(s=\pm1\), take \(h_3=-s,\ b_3=s(1+\omega)\), and
\(x_3^3=n-2s\).
If \(n\equiv\pm2\bmod9\), take \(x_3=0\) and
\(b_3=u(1+\omega)\) for \(u^3=n/2\). In that case \(-u\) is a norm
from \(R_3\). Indeed \(1,n,n^2\) represent the three unit classes
modulo unit cubes, as is seen modulo nine. For
\(-u=n^i v^3\) use \(h_3=\theta^i v\).

At \(p\mid n,\ p\ne3\), if \(\epsilon=1,\omega\) take \(h_p=-1,\ b_p=-\epsilon\)
and solve \(x_p^3=n+1\) at \(1\bmod p\). If
\(\epsilon=\omega^2\), put \(x_p=0\) and start with
\[
      b_p\equiv -3(1-\omega)=\omega^2(1+2\omega)^3\bmod p.
\]
The sum of cubes of its coefficients is zero modulo \(p\).
Lift the first coefficient to solve the sum-of-cubes equation
with right side \(n\), by the unit derivative there. The result
divided by \(\omega^2\) is a unit cube in \(\mathcal O_p\) by
lifting at \(1+2\omega\), whose norm is 3. The conjugate cube
root gives \(h_p\) in the constant subring of \(R_p\).

For \(p\nmid3n\) first take a solution in \(\mathbb F_p\). Indeed
the cube set has cardinality at least \((p+2)/3\), so three copies
sum to the field by Cauchy–Davenport. At odd \(p\), permute so
that \(x^3\ne n\bmod p\), since otherwise \(3n=n\bmod p\).
At two take \(x=0,\ y=1,\ z=0\). In either case \(N_2(y+\omega z)\)
is a unit because \(y^3+z^3\ne0\bmod p\). Lift a nonzero coordinate
by Hensel. In these cases the norm \(R_p^\times\to\mathcal O_p^\times\)
is onto. Modulo \(p\) this follows from the finite-field norm in
each factor of the separable algebra, since \(p\nmid3n\).
After any such lift one can adjust the norm by a unit \(1\bmod p\)
using a scalar cube, by Hensel. Thus we obtain (5) also at these primes.

## Global construction and size

Set \(Q=30|n|m\) and choose \(h_0\in R\) agreeing with \(h_p\bmod
p^{v_p(Q)}\) at each \(p\mid Q\) by CRT, with all six integer
coefficients \(O(Q)\). The polynomial
\[
                         f(t)=N(h_0+Qt)\in\mathcal O[t]
\]
may be made separable and coprime to its conjugate, keeping these
conditions on \(h_0\). To see this, use the three complex evaluations
at the three cube roots of \(n\). Adding \(Qr\theta\) excludes at
most three values of the integer \(r\) to make the three resulting
values distinct, since \(n\ne0\). Adding \(Qs\omega\) next excludes
at most nine integers \(s\) for the three values to be disjoint
from their complex conjugates. Use bounded \(r,s\).

Take the nonzero integer
\[
             D=N_2(\operatorname{disc}(f)
                       \operatorname{Res}(f,\bar f)).
\]
It has absolute value \(Q^{O_n(1)}\) as \(m\to\infty\). At each
prime \(p\mid D,\ p\nmid Q\), avoid \(N_2(f(t))\equiv0\bmod p\).
These exclusions each remove at most six classes modulo \(p\),
since the leading coefficient is \(Q^6\), and \(p\ge7\).
For any interval of \(T\) consecutive integers, inclusion-exclusion
gives at least
\[
                      T7^{-\nu}-7^\nu
\]
survivors if there are \(\nu\) such primes. The product of \(\nu\)
distinct primes is at least \(\nu!\), so \(\nu=o(\log Q)\).
Thus one may take \(t\) above any sufficiently large fixed lower
bound with \(t\le Q^{o(1)}\), or arbitrarily large if no upper
bound is required.

Put \(h=h_0+Qt,\ b=\epsilon\overline{f(t)}\).
At \(p\mid Q\) the norm \(N_2(b)\) is a unit by (5). A common
prime ideal of \(b,\bar b\) would lie over a prime of \(D\)
by the resultant. A common maximal ideal of two of
\(h,\sigma h,\sigma^2 h\) would also lie over a prime of \(D\).
Indeed the factorization of \(f\) into its three linear factors
over \(R\) would have a multiple zero at \(t\) in the residue
field, where \(Q\) is invertible. In both cases \(p\mid N_2(b)\)
would violate the exclusions. This proves (3).

Choose \(x\) satisfying (4) in the form \(\theta\equiv\omega^2x\bmod h\)
and \(x\equiv x_p\bmod p^{v_p(m)}\) simultaneously for \(p\mid m\).
These congruences are compatible by the norm coprimality.
The resulting \(e\) agrees with \(\ell(b)\bmod m\) by (5).
The integral conjugator construction now proves 2. Conversely
2 implies 1 by taking \(m=9\) and using the cube table.

To see the bounds, take \(t\) large enough in terms of \(n\)
that the three complex components of \(h\) all have magnitudes
comparable to \(Qt\). Then \(|b|\asymp_n (Qt)^3\), and all
complex components of \(h/\bar h\) are bounded. Consequently
\(C(h/\bar h)\) is bounded, by interpolation at the three fixed
distinct cube roots. Choose \(x\) between \(mN_2(b)\) and
\(2mN_2(b)\) by CRT. We obtain
\[
         |e|\ll_n m^3 |b|^4,\qquad
         \|A\|\ll_n 1+|x|+|b|+x^2/|b|\ll_n m^2 |b|^3.
\]
These imply the advertised estimates. In this choice of interval
\(|e|\) is much larger than \(|\ell(b)|\) as \(m\) grows.

## A criterion for the full integral orbit

Suppose \(n\) is a noncube, \(x^3+eN_2(b)=n,\ b\ne0\), and
\[
                       (b,3x^2,e\bar b)=\mathcal O.                \tag{6}
\]
In the cubic order over \(\mathcal O\) put
\(\mathfrak b=(\bar b,\theta-\omega^2 x)\).
Then \(\mathfrak b\) is invertible and the following are equivalent.

* \(M(x,b,e)\) is conjugate to \(X_0\) by \(\mathcal U\).
* \(\mathfrak b/\bar{\mathfrak b}=aR\) for some
  \(a\in K^\times\) with \(a\bar a=1\).
* The class of \(\mathfrak b\) in the group of invertible ideal
  classes of \(R\) has a representative fixed by conjugation.

Indeed let
\(G=(\theta-x)(\theta-\omega^2x)=\theta^2+\omega x\theta+\omega^2x^2\).
Then
\[
     (b,\theta-\omega x)(1,G/b)=(b,\theta-\omega x,G,e\bar b)=R
\]
since \(G(\omega x)=3\omega^2x^2\) and (6) holds. By conjugation
both ideals in the ratio are invertible. Direct inversion of \(P\)
and the vector convention give
\[
             P^{-1}R=\mathcal O\bar b+\mathcal O(\theta-\omega^2 x)
                          +\mathcal O G/b
                      =\mathfrak b/\bar{\mathfrak b}.              \tag{7}
\]
For the second equality note that the left side is \(R\)-stable
by (1). The product
\((\bar b,\theta-\omega^2 x)(1,G/b)\) is contained in it.
The product contains \(\bar b,\theta-\omega^2 x\) and also
the multiples of \(G/b\) by \(b,\bar b,(\omega-\omega^2)x\),
using \((\theta-\omega x)G/b=e\bar b\). These three multipliers
are coprime by (6), proving the reverse inclusion.

Now (1) and (2) show that a unitary integral conjugator exists
exactly when \(C(a)R=P^{-1}R\) with \(a\bar a=1\).
Every such \(a\) equals \(h/\bar h\). One can take \(h=1+a\)
if \(a\ne-1\) and \(h=1+2\omega\) otherwise, since \(K\) is
a field. Hence \(h^{-1}\mathfrak b\) is a conjugation-stable
representative. The converse follows by reversing this calculation.

For a **squarefree noncube** level, every integral triple gives
a row satisfying (6) after some permutation of coordinates. Indeed
at least one pair has nonzero sum modulo three, since otherwise
all entries would be divisible by three. Use that pair for \(y,z\).
Then \(b\) is a unit above three, as \(N_2(b)\equiv(y+z)^2\bmod3\).
At any other prime ideal dividing all three entries in (6), the
equation for \(n\) gives valuation at least two, impossible because
only three ramifies in \(\mathcal O\). The criterion concerns the
chosen orbit. A failure of this class condition for a particular
row does not rule out a representation at its level.

## Verification scope

[UnitaryBase](Dec29FXUnitaryBase.lean),
[UnitaryIntegral](Dec29FXUnitaryIntegral.lean),
[UnitaryNorm](Dec29FXUnitaryNorm.lean), and
[UnitaryOrbit](Dec29FXUnitaryOrbit.lean) check the cleared matrices
and construct the integral conjugator in a general commutative
domain with involution. The theorem `principal` assumes the
norm formula for \(b\), coprimality, \(x^3+eN_2(b)=n\) and
\(\bar b\mid h(\omega^2x)\), the last following from (4) and the
choice of \(x\). It proves existence of a matrix, the intertwining
equation, unitarity and the determinant identity.
[UnitaryCyclic](Dec29FXUnitaryCyclic.lean),
[UnitaryEis](Dec29FXUnitaryEis.lean), and
[UnitaryOrientation](Dec29FXUnitaryOrientation.lean) prove the
orientation obstruction for \(n\equiv\pm3\bmod9\), starting with
a unitary matrix over \(\mathcal O\) and the intertwining equation
up to nine times another integral matrix. The axiom lists checked
in this order are contained in `propext`, `Classical.choice`, `Quot.sound`.
The \(9\mid n\) restriction, local norm choices, production of the
generator and congruence, estimates and ideal-class criterion are
paper arguments. The full existence theorem is not a Lean assertion
in these files.
