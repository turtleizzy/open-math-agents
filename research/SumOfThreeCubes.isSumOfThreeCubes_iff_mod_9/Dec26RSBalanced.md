# Primitive division on the tangent family with all three heights comparable

Write \(E=\mathbb Z[\omega]\), with \(\omega^2+\omega+1=0\),
\(J=1+2\omega\), \(N\) the quadratic norm and \(\ell(x+\omega y)=x+y\).
Call an element primitive when its two coefficients are coprime and
its norm is prime to three. We use the
[exact norm divisor test](Dec26Divide.md).

**Theorem on paper.** Let \(n\not\equiv4,5\bmod9\) be a fixed
integer noncube. For every \(M>0\), every fixed finite list of
real pairs with \(r\ge1\)
\[
               a_i^3+b_i^3=1,\qquad 1\le i\le r,
\]
and every \(\epsilon>0\), there are infinitely many integers \(Z\)
with \(H=|Z|\) unbounded and simultaneous integer solutions
\[
 \begin{aligned}
          Z^3+s_i(x_i^2-x_i y_i+y_i^2)&=n,\qquad s_i\ne0,\\
                 x_i+y_i&\equiv s_i\bmod M,\\
       |x_i+a_i Z|+|y_i+b_i Z|+|s_i+(a_i+b_i) Z|
           &\ll H^{\,1-1/(72r)+\epsilon}.                       \tag{1}
 \end{aligned}
\]
In particular all three coordinates and the proposed pair sum
are of comparable size when the real pairs have no zero component.
All the \(s_i\) are distinct. The constant can depend on all the
fixed data. Arbitrarily small fixed positive \(\epsilon\) suffices.

Assume first \(e=v_2(n)\le2\), removing powers of 8 as needed.
We can also remove powers of 27 if the new level is still
admissible. We allow changing the sign throughout. For the resulting
level, in the chosen sign, more holds. Take
\[
       \alpha=2^e,\quad \beta=2^{[e>0]},\quad
       \eta=\alpha/\beta,\qquad m=\beta^2/\alpha\in\{1,2\}.
\]
Then \(Z\) is negative, \(s_i=mN(L_i)\) for integral \(L_i\),
and \(C_i=x_i+\omega y_i\), \(L_i\) satisfy
\[
    L_i,\ C_i,\ L_i C_i\text{ primitive},\qquad
    \gcd(N(L_i),N(C_i))=1.
\]
Thus \(m\) is the canonical multiplier, fixed independently of the
modulus and of the directions. To undo a sign change or a cube
factor, multiply \(x_i,y_i,Z,s_i\) by the same signed integer.
This preserves (1) with a change of constant, without any primitivity
claim after rescaling.

The exact three-cube question requires the **integer equality**
\(x_i+y_i=s_i\). The size and congruence estimates do not imply
this. The \(s_i\) in (1) grow on the same scale as \(Z\). We also
obtain a specific oriented factorization \(L_i C_i\) of the norm.
A cubic substitution in the [integral tangent](Dec26UnitTangent.md)
makes both factors available as polynomials. The
[Lean file](Dec26RSBalanced.lean) verifies the underlying algebra
of the two norm factors and the sieve identities. The local choices,
prime existence and estimates are on paper.

## 1. A factorization in degrees three and six

For \(\theta^3=n\) write \(N_3\) for the cubic norm fixing \(J\).
For a parameter \(u\), put
\[
 \begin{gathered}
   P=n-u^3,\quad a=P/n,\quad c=(u^4+8nu)/(4n^2),\\
   v=1-\frac{u^2}{2n}\theta+\frac un\theta^2,\qquad
   v^2=a+c\theta^2,\qquad -2v\theta^2=u^2-2u\theta-2\theta^2.
 \end{gathered}
\]
Make the following substitution in the conic, using a variable \(t\).
\[
 \begin{aligned}
       T&=-2t(a+3c^2 t^2),&
       Z&=-\frac{u^4+8nu+3T^2}{4P},\\
       F&=N_3(v+Jct),&
       G&=N_3(3ct^2+Jvt-\theta^2).
 \end{aligned}                                                     \tag{2}
\]
Multiplying inside the two norms gives
\((u^2-2u\theta-2\theta^2-JT)/2\).
Taking norms gives
\[
   FG=P W,\qquad
   W=-P-(u-Z)(3u^2-JT)/2,\qquad N(W)=P(n-Z^3).                    \tag{3}
\]
In particular \(N(F)N(G)=P^3(n-Z^3)\). The second identity
in (3) is the tangent norm identity.

A square relation associated to this factorization is
\[
     n\left(Z+\frac{N(F)}{Pc^2}\right)
           =(a+3c^2 t^2)^2/c^2 \quad(c\ne0).                   \tag{4}
\]
One can verify it from \(N(F)=N_3(a+c\theta^2+3c^2t^2)\).
Keeping the specific multiplier in (4) introduces
denominators at the primes of \(c\). We will vary the scale of
the two factors inversely, while retaining (3).

## 2. Preparing the integral polynomials

Use the normalized level in the theorem. Let \(S\) be a finite
set of rational primes containing those through 19 and those of
\(6nM\). Write \(d=\alpha\bmod3\) using the representative \(1\)
or \(-1\). Choose the following sign and a set \(\mathcal T\)
of odd split primes of \(n\).

* For \(3\nmid n\), if \(e=1\), choose \(n\equiv-d\) or
  \(-2d\bmod9\) and let \(\mathcal T\) consist of every prime
  \(p\mid n,\ p\equiv1\bmod3\). For \(e=0,2\), choose
  \(n\equiv d\) or \(2d\bmod9\) and take \(\mathcal T\) empty.
* For \(3\mid n\), take \(\mathcal T\) empty. If \(v_3(n)=1\),
  choose \(n\equiv-3d\bmod9\). If \(v_3(n)\ge2\), either sign
  works. By removing cubes of three beforehand we need consider
  the case \(3\mid v_3(n)\) here only if
  \(n/3^{v_3(n)}\equiv\pm4\bmod9\).

We use [the primitive residual theorem](Dec26Primitive.md)
with scale \(\alpha\). Choose an integer \(u\) of large absolute
value, with \(P>0\) supported outside two on split primes, arbitrarily
close to the following local data.

* At two take \(u=0\). At three take \(u\equiv n-\alpha\bmod3\).
* At odd \(p\ne3\) dividing \(n\), take \(u=0\) on
  \(\mathcal T\), and \(u=-\alpha\) elsewhere.
* At the other primes of \(S\) take \(u=0\), except at seven
  for \(n\equiv3,-3\bmod7\), where take \(u=-1,1\) respectively.

Indeed \(\alpha(\theta-u)\) is a relative quadratic norm locally.
At odd split primes this is immediate. At three and at odd inert
primes of \(n\), the argument reduces to the unit square
\(\alpha^2\) in the residue field of the local cubic order.
Take a square root there by Hensel lifting. At all other odd
inert primes the unramified norm is surjective on units.
At two and \(e=1,2\) the cubic field is totally ramified since
the valuation of \(\theta\) is \(e/3\). The normalized valuation
of \(\alpha\theta\) there is \(4e\), even, so this is a norm
from the unramified quadratic extension. For \(e=0\) the cubic
algebra at two is the product of \(\mathbb Q_2\) and its unramified
quadratic extension, and we need only a unit norm. This verifies
the local hypotheses, including that \(P\) is a unit at the odd
inert primes of \(S\). The sign \(P>0\) follows from the real norm
condition and positive scale. We take \(u\ne0,\ c\ne0\).

We now have \(v_2(P)=e\), \(3\nmid P\), and \(P\) is a unit at
the odd primes of \(S\) except on \(\mathcal T\), where
\(v_p(P)=v_p(n)\). Choose a primitive \(D\in E\) with
\(P=\alpha N(D)\), assigning each split prime power entirely to
one of its two factors. Let \(\zeta\mid D\) be the part above
\(\mathcal T\) and \(D_0=D/\zeta\). Define
\[
         L_0=\frac{n^2 F}{\alpha^2\bar\zeta^2 D},
       \qquad C_0=\frac{\eta G}{n^2\bar D_0^2},
       \qquad s_0=m N(L_0).
\]
By (3),
\[
          L_0 C_0=\frac{W}{\beta\bar D},\qquad
          n=Z^3+s_0 N(C_0).                                    \tag{5}
\]
In particular \(L_0,C_0,Z\) have degrees \(3,6,6\) in \(t\),
respectively. The leading coefficient of \(Z\) is \(-27c^4/P<0\).

At the primes of \(S\) take \(t=0\) locally except at two and
\(e=2\), where take \(t=2\). To check integrality and unit
conditions at zero use
\[
          F(0)=\frac{8n^2+20nu^3-u^6}{8n^2},\qquad
          G(0)=-n^2,\qquad C_0(0)=-\eta/\bar D_0^2.
\]
On \(\mathcal T\), \(L_0\) has valuations \((v_p(n),0)\)
in the order putting the prime of \(D\) first. At all the other
primes of \(S\), \(L_0,C_0\) are units, as is \(C_0\) on
\(\mathcal T\). For this last check away from \(6n\), use
(5) and the fact that \(n-Z^3\) is a unit near \(u=0\).
At seven the two exceptions give \(Z\equiv1,-1\) and
\(n-Z^3\equiv2,-2\), respectively. At two and \(e=2\),
at the limiting values \(u=0,t=2\),
\[
          Z=-12/n,\qquad F=1,\qquad G=-24J-n^2.
\]
Thus \(Z\) is an odd unit, \(v_2(G)=3\), and \(C_0\) is a unit
with \(C_0\bar D_0^2\equiv1\bmod2\). At two for \(e=0,1\),
\(Z\) is close to zero and the unit assertions follow directly.
All these open conditions use only the local choices for \(u\)
and the indicated valuations of \(D,\zeta\).

For each \(p^j\parallel P\) outside \(S\), prescribe
\[
                  t\equiv 2J u^2/9 \pmod{\mathfrak p^j},
                   \qquad\mathfrak p\mid D,\quad\mathfrak p\mid p .
\]
This is one ordinary rational residue modulo \(p^j\).
Here \(u^3\equiv n,\ c\equiv9/(4u^2)\) modulo \(p^j\).
In the cubic algebra put \(\theta=u,\omega u,\omega^2u\)
modulo \(p^j\), in the component corresponding to \(\mathfrak p\).
The three values of \(v\) are \(3/2,-3\omega/2,-3\omega^2/2\).
Since \(Jct=-3/2\), the first makes the factor of \(F\) zero.
For the conjugate of \(G\), the last two make its factors zero.
Thus \(p^j\) divides \(F\) in the first component and \(p^{2j}\)
divides \(G\) in the other. Also \(JT\equiv-3u^2\), giving
integrality of \(Z\) in (2). Changing \(t\) by multiples of
\(p^j\) makes \(Z\) attain all residues modulo \(p\), since \(T\)
and \(T'=-2a-18c^2 t^2\) are units. Choose \(n-Z^3\) a unit.
Now (5) gives that both \(L_0,C_0\) are units there.

Finally \(n-Z^3\) has only simple roots over \(\overline{\mathbb Q}\).
The critical values of \(Z(t)\) are rational, by the factors
\(t,\ a+3c^2t^2,\ a+9c^2t^2\) of its derivative. None is a cube
root of \(n\). Outside a finite set of primes, (5) exhibits
\(L_0,\bar L_0,C_0,\bar C_0\) with integral coefficients and
pairwise disjoint roots over the algebraic closure of the residue
field, with \(n-Z^3\) separable of degree 18. At each further bad
prime outside \(S\) and \(P\), choose \(t\) with \(n-Z^3\)
a unit. This is possible since the prime exceeds 19 and the
constant or another coefficient is a unit. Indeed \(P,n\)
are units, and if \(c\) vanishes in the residue field, (2)
reduces to \(T=-2ta\) with \(a\) a unit.

By CRT there is a single progression of \(t\) satisfying all
these conditions, on which the polynomials \(Z,L_0,C_0\) are
integral. We can take the modulus divisible by all the indicated
primes, and preserve their chosen values at \(S\) to any given
finite precision. Each product \(L_0 C_0\) is primitive, and the
norms of its two factors are coprime. Indeed a rational prime in
a common divisor or in the content would give a common root modulo
a good prime, or contradict the prescribed local values. Inert
primes cannot divide the norm of a primitive element.

## 3. Transferring one prime to attain the trace congruence

We first choose an Eisenstein prime \(B_*\) of rational prime
norm \(q\) outside the fixed progression modulus, such that
\(n\) is a nonzero cube modulo \(q\). The prime will satisfy
\[
          \ell(B_* C_0)\equiv s_0/N(B_*)\bmod M                 \tag{6}
\]
throughout the progression. The right side is interpreted modulo
\(M\), where the denominator is a unit. We will also make
\(B_*\mid L_0\) by a further restriction on \(t\).

At each \(p\in S\) take the local \(t\) prescribed above.
Write \(R=n-Z^3\). Choose a local pair \(x^3+y^3=R\) with
\(C=x+\omega y\) a unit of \(E\otimes\mathbb Z_p\). Then
\[
                B_p=C/C_0,\qquad N(B_p)=s_0/(x+y)
\]
give the desired unit and exact local equality in (6).
We give the choices, keeping track of the residues needed for
[cubic reciprocity](Dec26RationalReciprocity.md). In the following
argument \(D_0\) is the global element chosen above and is a unit
at every prime of \(6n\). For precision, the residue of interest
away from three is that of \(B_p/\bar D_0^2\). At \(t=0\)
this equals \(-C/\eta\).

At primes of \(S\) outside \(6n\), \(R\) is a unit with a local pair by
[the local pair test](Dec26RSIntegralPell.md), including the
choices at seven. At two for \(e=0,2\), \(R\) is odd. Take
\(x^3=R,\ y=0\), giving \(B_2/\bar D_0^2\equiv1\bmod2\).
For \(e=1\), \(v_2(R)=1\). Take \(x=1,\ y^3=R-1\) with \(y\)
odd, giving \(B_2/\bar D_0^2\equiv\omega^2\bmod2\).

At odd \(p\ne3\) dividing \(n\), off \(\mathcal T\) the
residual \(R\) is a nonzero cube modulo \(p\), since
\(Z\equiv u/4\) there. We have the following options for \(C\).

* Use \(y=0,\ x^3=R\), giving a scalar.
* Use \(x=0,\ y^3=R\), giving \(\omega\) times a scalar.
* At inert primes use \(x=y,\ 2x^3=R\), giving
  \(\omega^2\) times a scalar.

At a prime of \(\mathcal T\), \(R\equiv0\bmod p\). Use \(x=1\)
and lift \(y\) from \(-1\). The residue \(1-\omega\) is a unit
and has the same value in the split reciprocity rule \(A_p\)
as \(\omega^2\). Indeed their ratio is \(J\) up to sign,
\(N(J)=3\), and \(3J=-J^3\).

At three \(Z\equiv u\bmod3\) since \(P\) is a unit and \(t=0\).
Thus \(R\) is a unit. When \(3\nmid n\), for \(e=0,2\) we have
\(R\equiv d\bmod9\), and for \(e=1\) we have
\(R\equiv-2d\bmod9\). The latter residue holds also when
\(v_3(n)=1\). If \(v_3(n)\ge2\) we have
\(R\equiv d\bmod9\). In the first residue take \(y=0,x^3=R\),
and in the other take \(x=y,\ 2x^3=R\). This uses that the unit
cubes in \(\mathbb Z_3\) are exactly the classes \(\pm1\bmod9\).

Now prescribe \(B_*\equiv B_p\) to sufficiently high precision
at \(S\), in particular modulo nine at three. By
[Mitsui's prime theorem in Kai, Theorem 1.2.1](https://arxiv.org/pdf/2209.11816#page=2),
there are arbitrarily large prime elements of rational prime norm
in this progression. The residue class is a unit. As in
[the lift](Dec26LiftApplications.md), use expanding disks and
discard the inert rational primes and their associates, which
contribute lower order. We must ensure that \(n\) is a cube at
\(q\). For a primary element here we mean one that is a scalar
unit modulo three. Multiply \(B_*\) by a unit to make it primary.
By the three local rules in the reciprocity note we need
\[
               \prod_{p^f\parallel |n|} A_p(B_*^{\rm prim})^f=1. \tag{7}
\]
The same product for a primary associate of \(\bar D_0^2\)
is already one, since each prime of \(N(D_0)\) is a split
prime with \(u^3\equiv n\ne0\) there. We check (7) in cases.

* If \(3\nmid n,\ e=0,2\), use the scalar choices at all odd
  primes dividing \(n\). The primary normalizations of \(B_*\)
  and \(\bar D_0^2\) can use the same unit. Every factor agrees.
* If \(3\nmid n,\ e=1\), use the third choice at odd inert
  primes of \(n\). Compare \(B_*\) with \(\omega^2\bar D_0^2\).
  They agree up to a scalar modulo three, and every factor
  agrees after the common primary normalization, by the calculation
  on \(\mathcal T\) and the other local choices.
* If \(v_3(n)\) is not a multiple of three, vary the pair at
  three without changing either entry modulo three.
  In the case \(x^3=R,\ y=0\) replace \(y\) by \(3j\) and
  recompute \(x\), unchanged modulo nine. In the case \(x=y=w\)
  replace \(x\) by \(w+3j\) and recompute \(y\), now
  \(w-3j\bmod9\). This follows by cubing modulo 27.
  As \(j\) runs from 0 to 2 the ratio of new to old \(C\)
  modulo nine runs through \(1+3j\gamma\) with the
  \(\omega\)-coefficient of \(\gamma\) a unit at three.
  Indeed in the second case
  \(\gamma=(1-\omega)/(w(1+\omega))\). Thus the supplementary
  rule at three gives all three values of \(A_3\) after the same
  primary normalization. Choose \(j\) to obtain (7) before
  applying the prime theorem.
* Finally suppose \(v_3(n)>0\) is a multiple of three,
  \(n_0=n/3^{v_3(n)}\equiv\pm4\bmod9\).
  The factor at three in (7) is one. For \(e=0,2\) use the
  scalar choices as before. For \(e=1\), use the second
  choice at **all** odd primes of \(n_0\). The extra product
  compared with \(\bar D_0^2\) after normalization is
  \[
         A_2(\omega)^2
            \prod_{\substack{p^f\parallel |n_0|\\p\ne2}}
                     A_p(\omega)^f=1 .
  \]
  Indeed for every \(p\ne3\), both local rules give
  \(A_p(\omega)=\omega^{(p^2-1)/3}\), and the exponent
  is additive modulo three under multiplication of the
  arguments prime to three. Here \(n_0/2\equiv\pm2\bmod9\).
  The common normalization is permitted since \(C\) at three
  is scalar.

This proves (7) in all cases. For any of the possible local targets for \(B_*\),
choose the progression for \(t\) in §2 with enough precision to
preserve (6) by continuity. Only then choose the prime \(B_*\)
outside the resulting finite set.

At \(q\), choose \(B_*\) away from all the exceptional primes in
§2 and away from the numerator and denominator of \(c\).
The cubic algebra splits completely there. Choose one value of
\(\theta\) modulo \(B_*\) and solve \(v+Jct=0\) for \(t\).
It gives an ordinary rational residue modulo \(q\) with
\(B_*\mid L_0\). Since \(n-Z^3\) has a simple zero there,
restrict \(t\) modulo \(q^2\) to make that valuation one.
On the resulting progression, set
\[
                    L=L_0/B_*,\qquad C=B_* C_0 .
\]
These are integral polynomials on the progression, preserve
the primitivity and coprimality of §2, and satisfy
\[
       n=Z^3+mN(L)N(C),\qquad
                   \ell(C)\equiv mN(L)\bmod M .                 \tag{8}
\]
We use the same letters after parametrizing the progression by
a new integer \(t\). They can be taken as polynomials with integral
coefficients after further restriction to a subprogression. To see
this, substitute one allowed value plus a sufficiently divisible
multiple of a new variable and clear the finitely many nonconstant
coefficient denominators. At good primes not dividing the step,
the separability and the linear factor inside \(F\) in (2) persist
away from the fixed primes of the coefficients.
In particular at such primes \(p\) with \(n\) a nonzero cube,
for either prime of \(E\) above a split \(p\), there exists a
residue of \(t\) making \(L\) zero there.


## 4. Controlling the real directions

We give the details providing the power in (1). Let \(K\) be
a fixed positive multiple of \(M\), of the primes through 19 and
of every exceptional prime for the last assertion of §3. Enlarge
\(K\) to include the primes of the leading coefficients and of
the relevant discriminants and resultants. Write
\[
        Z(t)=-z_6t^6+O(|t|^5),\qquad
        C(t)=c_6t^6+O(|t|^5),\qquad z_6>0,\quad c_6\ne0.
\]
Use the usual complex absolute value under a fixed embedding of
\(E\). Define the desired complex ratios
\[
                  \lambda_i=z_6(a_i+\omega b_i)/c_6\ne0 .
\]

For a large integer \(T\), we construct primitive integral
\(A_i,B_i\) with all \(2r\) norms pairwise coprime and prime to
\(K\), satisfying
\[
 \begin{gathered}
     A_i,\ B_i\equiv1\bmod K E,\qquad
     |A_i|,\ |B_i|\asymp T^6,\qquad
     B_i/A_i=\lambda_i+O_\delta(T^{-2+\delta}),\\
     A_i\mid C(t_i)\ \text{for some integer }t_i,\qquad
     n\text{ a cube modulo every prime of }N(B_i).
                                                               \tag{9}
 \end{gathered}
\]
Here \(\delta>0\) can be arbitrarily small.

We use the following elementary sieve repeatedly. A list of
primes \(p>19\) with product \(T^{O(1)}\), each forbidding at most
18 residue classes, can be avoided in any interval of length
\(T^\delta\), still imposing a coprime fixed progression.
Indeed the number of primes on the list is
\(O(\log T/\log\log T)\) by the factorial bound. For a forbidden
count \(h_p\), inclusion-exclusion in that progression has main
term at least a constant times
\(T^\delta\prod(1-h_p/p)=T^{\delta-o(1)}\)
and error \(O(\prod(1+h_p))=T^{o(1)}\).

Choose a fixed nonzero \(C(0)\) by translating the parameter
if necessary. For the \(A_i\), take integers \(t_i\in[T,2T]\)
divisible by \(K N(C(0))^2\), and put
\[
                        A_i=C(t_i)/C(0).
\]
Then \(A_i\equiv1\bmod K N(C(0)) E\) and \(A_i\) is primitive
since \(C(t_i)\) is primitive. Avoid every prime of the earlier
\(N(A_j)\) in \(N(C(t_i))\) by the sieve. At such primes the
polynomial \(N(C(t))\) is nonzero of degree at most 12.
This gives all the required \(A_i\).

For \(B_i\), take a complex cube root of \(\lambda_i A_i\) and
approximate it by \(\xi=h+\omega b\in E\) with
\(h\equiv1,\ b\equiv0\bmod K\), to within \(O(T^\delta)\).
We require \(b\ne0\), possible already with bounded error in
that coordinate. Set
\[
                 B_i=\xi^3+n K^3 .
\]
Then \(B_i\equiv1\bmod K E\), and its size and approximation
in (9) follow by cubing, since \(|\xi|\asymp T^2\).
For each \(p\mid N(B_i)\) choose a prime above \(p\) dividing
\(B_i\). Once \(B_i\) is primitive, \(p\) splits and
\(-\xi/K\) in this residue field gives a cube root of \(n\).

Here is the choice of \(h\) proving primitivity and coprimality.
The two components of \(B_i\) are
\[
       h^3-3h b^2+b^3+nK^3,\qquad 3hb(h-b).
\]
A common prime must divide the nonzero integer
\[
                   b(b^3+nK^3)(b^3-nK^3)
\]
by the second component and substitution in the first.
Nonvanishing uses the noncube hypothesis. At the primes of this
integer outside \(K\), forbid zeros of the first component.
At primes of the already chosen norms \(N(A_j),N(B_j)\)
also forbid zeros of \(N(B_i)\), a monic polynomial in \(h\)
of degree six. The union of all prime lists has product
\(T^{O(1)}\) and at most nine forbidden classes per prime.
Apply the sieve within the allowed error for \(h\). This proves
(9).

Now impose the congruences
\[
     A_i\mid C(t),\qquad B_i\mid L(t)\qquad(1\le i\le r).
\]
The first uses \(t\equiv t_i\bmod N(A_i)\). For the second, at
each \(p\mid N(B_i)\), use the final assertion of §3 for the prime
of \(E\) above \(p\) dividing \(B_i\). The linear equation, or
Hensel lifting at a simple root, works modulo the full power
of that prime. Such a residue is an ordinary integer residue
modulo the corresponding power of \(p\). Thus we have one CRT
progression of step
\[
             Q=\prod_i N(A_i)N(B_i)\asymp T^{24r}.
\]
In this progression require that the indicated prime powers
occur exactly, by excluding one class of the new progression
index at each \(p\mid Q\). This uses the simple roots of
\(n-Z^3\) at all these primes. The sieve gives a choice
\(Q\le t\ll Q T^\delta\). Define
\[
                 L_i=A_i L(t)/B_i,\qquad
                 C_i=B_i C(t)/A_i,\qquad s_i=m N(L_i).
\]
Then \(L_i C_i=L(t)C(t)\), and the full transfer of powers
gives the stated coprimality. The residues in (9) and (8) give
the desired congruences. The \(s_i\) are distinct since
\(N(A_i)/N(B_i)\) are distinct reduced fractions.

Finally \(H=-Z(t)\asymp t^6\). Therefore
\[
  C_i/H=a_i+\omega b_i+O(T^{-2+\delta}+t^{-1}).
\]
Both real coefficients satisfy this estimate. By the exact norm
equation and \((a_i+b_i)N(a_i+\omega b_i)=1\), so does
\(s_i/H-(a_i+b_i)\) with main term zero. Since
\(H\ll T^{144r+6\delta}\), taking \(\delta\) small enough in
terms of \(\epsilon,r\) proves (1).

The transfers can also be made with fixed \(T\) followed by
an entire progression of parameters, giving degree-six
polynomials with the specified finite congruences and with
directions in arbitrarily narrow fixed neighborhoods. Estimate
(1) uses varying transfers. In either formulation the final
integer trace equality is unresolved.

## 5. A numerical check of a single transfer

Take \(n=-3,\ M=63,\ u=-4,\ P=61,\ D=9+4\omega,\ \zeta=1\).
Use \(t=1223268\) in (2), then \(B_*=82+37\omega\) of prime norm
5059. This gives
\[
\begin{aligned}
 L&=-165131567286999808781-99857418136377325823\omega,\\
 x&=8227402971980134664648802567921378921110,\\
 y&=12437068012846127922614644857597551622299,\\
 Z&=-13555772444630202383611205447171182126120,\\
 s&=20750326509430977240314246388698133881527.
\end{aligned}
\]
Here \(s=N(L),\ n=Z^3+sN(x+\omega y)\) and
\(0<s-x-y<|Z|/150\), with \(63\mid s-x-y\), as checked in the
Lean file. The integer error illustrates the part still missing
from an exact hit by the construction.
