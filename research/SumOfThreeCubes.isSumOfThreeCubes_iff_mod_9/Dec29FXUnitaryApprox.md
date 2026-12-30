# Small relative error in the same integral unitary orbit

Use the notation of [the unitary construction](Dec29FXUnitary.md).
In particular
\[
 M(x,b,e)=
 \begin{pmatrix}x&0&\bar b\\ b&\omega x&0\\0&e&\omega^2 x\end{pmatrix},
 \quad b=y+\omega z,\qquad \ell(b)=y+z .
\]
The marked condition \(e=\ell(b)\) on a conjugate of \(X_0\) gives
\(x^3+y^3+z^3=n\).

**Theorem.** Let \(n\) be a signed noncube with
\(n\not\equiv4,5\bmod9\), and \(m\ge1\) an integer.
There is a dense set of directions
\((\xi,\zeta)\) on \(\xi^3+\zeta^3=-1\) with the following property.
For each such direction and either choice of sign there is a sequence
of integral unitary matrices \(A\in\mathcal U\) such that
\[
 \begin{aligned}
   A X_0 A^{-1}&=M(x,b,e),\qquad\gcd(N_2(b),3mn)=1,\quad (b,\bar b)=\mathcal O,\\
   |x|&\longrightarrow\infty,\qquad (y/x,z/x)\longrightarrow(\xi,\zeta),\\
   E&=e-\ell(b)\equiv0\bmod m,\qquad
             E=\pm |x|^{167/168+o(1)} .
 \end{aligned}                                                     \tag{1}
\]
One may take the same determinant in every construction at a given
level, equal to \(\omega\) for \(n\equiv\pm2,\pm3\bmod9\)
and 1 otherwise. One can let \(m\) grow and approach any real direction
by diagonal selection.

The earlier [quotient construction](Dec28Fraction.md) and
[double correction](Dec28Double.md) give better exponents for
approximation without the prescribed integral orbit. Here the
new requirements are the orbit and the primitive Eisenstein factor.
In particular these factorizations use one generator of the cubic
order, despite the ideal-class condition in [Unitary](Dec29FXUnitary.md).
The growing nonzero absolute error in (1) is still an obstacle to
an exact solution. The following is a paper proof.

## The balanced polynomials

Allow a change of sign of \(n\), addressed below. Write \(\theta^3=n\),
\(J_*=1+2\omega\), and extend the bar by \(\bar\theta=\theta\).
Letters \(C,D,A_0\) in this section denote rational integers. Take
coprime \(K,L\) away from two, with \(L>0,\ k=K/L\) large positive.
Set \(j=1\) for odd \(K\), and \(j=2\) for even \(K\). Put
\[
 \begin{aligned}
 C&=(K^4+8nKL^3)/j^2,\qquad D=4L(K^3-nL^3)/j^2,\\
 U&=(-K^2+2KL\theta+2L^2\theta^2)/j,\qquad \alpha=C+D\theta,\qquad
 A_0=C^3+nD^3.
 \end{aligned}
\]
Thus \(U^2=C-D\theta\). For an integral parameter \(t\), let
\[
\begin{aligned}
 r&=A_0 t,\qquad B=2C^3-nD^3+3C^2 r^2,\qquad
              x=(C+3t^2 B^2)/D,\\
 G&=3C^2r^2+\alpha^2(C-D\theta),\\
 h&=1+t\alpha(3Cr+J_*\alpha U),\qquad V=N(h).
\end{aligned}                                                       \tag{2}
\]
By the identities in [Balance](Dec28Balance.md) and
[Single](Dec28Single.md), or by expansion, one has
\[
 G h\bar h=\alpha^2 D(x-\theta),\qquad
         N(G)V\bar V=A_0^2 D^3(x^3-n).                             \tag{3}
\]
The first identity follows by multiplying the product formula
for \(G P\bar P\) by \(\alpha^2\), then using \(\alpha P=A_0h\).
These are identities in \(t\) with the indicated substitutions.

Besides \(h\) we use one fixed generator \(h_1\in R=\mathcal O[\theta]\),
\(T=N(h_1)\), with \(H=T\bar T>0\). Put
\[
 \epsilon=
 \begin{cases}
  1,& n\equiv0,\pm1\bmod9,\\
  \omega^2,& n\equiv\pm2,\pm3\bmod9 .
 \end{cases}
 \qquad b=\epsilon\overline{TV},\qquad e=(n-x^3)/(H V\bar V).
                                                                    \tag{4}
\]
Our task is to arrange \(x\in\mathbb Z\) and
\[
 \begin{gathered}
 (T,\bar T)=(V,\bar V)=\mathcal O,\qquad \gcd(H,V\bar V)=1,\\
 \gcd(N_2(b),3mn)=1,\qquad
                 h_1\mid x-\theta,\quad h\mid x-\theta,\\
                    n-x^3\equiv\ell(b)N_2(b)\pmod m .               \tag{5}
 \end{gathered}
\]
Here and below divisibilities by cubic elements are in \(R\).

Indeed the coprimality conditions imply \(h_1 h\mid x-\theta\).
For \(a=\sigma(h_1h)\), where \(\sigma\theta=\omega\theta\),
we then have \(\theta-\omega^2 x\in aR\) and \(N(a)=TV\).
The inclusion of constants \(\mathcal O/(\bar b)\to R/(a)\)
is surjective since \(\theta\) is scalar modulo \(a\).
It is bijective since both sides have cardinality \(N_2(b)\).
It follows that \(\bar b\mid n-x^3\) and
\(\bar b\mid a(\omega^2 x)\) by evaluating the representative of
degree at most two. Conjugation and coprimality give
\(N_2(b)\mid n-x^3\). The calculation of
[the integral conjugator](Dec29FXUnitary.md#an-integral-conjugator-from-one-generator)
now applies to \(a\). Only the stated properties of the quotient
and the evaluation are used there. This gives \(e\in\mathbb Z\),
the mark modulo \(m\), conjugacy and determinant \(\epsilon^2\).

## A rational variation of a wholly split seed

Write \(n=2^d n_0\) with \(n_0\) odd. Fix the sign of the level as
follows, still writing \(n\) for that signed value.

* For \(n\equiv\pm1\bmod9\) make \(n\equiv-1\bmod9\).
* For \(n\equiv\pm2\bmod9\) make \(n_0\equiv-1\bmod3\).
* For \(n\equiv\pm3\bmod9\) make \(n\equiv3(-1)^d\bmod9\).
* For \(9\mid n\) use either sign.

Define \(a=0,\ r_0=0\) except in the case \(\epsilon=\omega^2\)
and \(d>0\). In this last case let \(a=d\) and take \(r_0\ge d+2\)
of the same parity as \(d\). Set
\[
          b_0=n/2^a,\qquad
          \rho=2^{r_0}c^2,\qquad l=2^{(3r_0-a)/2}c^3,
                    \qquad \rho^3=2^a l^2 .                       \tag{6}
\]
Here \(c>0\) is a fixed auxiliary integer chosen by CRT. Start with
the finite set \(S\) of all primes up to 97 and all divisors of \(mn\)
that are prime. Impose all these conditions.

* If \(n\) is odd take \(c\) even. Otherwise take \(c\) odd.
* Take \(3\mid c\) if \(3\nmid n\), and \(c\equiv1\bmod3\) otherwise.
* At odd \(p\mid n,\ p\ne3\), take \(c\equiv4\bmod p\).
* For \(p\in S,\ p\ge5,\ p\nmid n\), take \(c\equiv0\bmod p\)
  except at \(p=7,\ n\equiv\pm3\bmod7\), where \(c\equiv1\bmod7\).

Now add the prime divisors of \(c\) to \(S\). We have
\((l,b_0)=1,\ l^2-b_0\equiv1\bmod3\), and \(l^2-b_0\) is a unit
at every prime of \(S\). In the exceptional choice at seven this
uses \(\rho^3-n\ne0\bmod7\), since \(n\) is not a cube there.

Use [the wholly split construction](Dec27CRWhole.md), with its
parameters \(m,b\) equal to \(l,b_0\). More explicitly take a large
prime
\[
 P_0=l^2-b_0+3l u_0,\qquad u_0>0,\qquad
         b_0(l^2+8b_0)\prod_{p\in S}p\mid u_0 .
\]
The progression is primitive, so this is possible by Dirichlet.
Write
\[
 \begin{aligned}
 K_0&=P_0+3u_0^2,\qquad B_0=l^2K_0^3-b_0 P_0^3,\\
 C_0&=l^2K_0^4+8b_0 K_0 P_0^3,\qquad D_0=4B_0 P_0 .
 \end{aligned}
\]
Take the initial prime large enough for \(B_0,C_0>0\).
Then \(P_0,B_0\) are odd, supported on primes \(1\bmod3\).
These facts and the congruence \(D_0\mid C_0+3s^2\) for a suitable
integer \(s\) follow from the seed and chart in the cited construction.
The extra divisibility in \(u_0\) makes \(D_0\) a unit at every odd
prime of \(S\), since \(K_0\equiv P_0\equiv l^2-b_0\) there.

For a positive power \(v\) of a split prime outside all the fixed
data, take integers \(u\) prime to \(v\) with \(u\equiv sv\bmod D_0\)
and form
\[
 Z=(C_0 v^2+3u^2)/D_0,\qquad K=\rho Z,\qquad L=v^2 .                \tag{7}
\]
At two it suffices initially to choose \(s\equiv lK_0^2\bmod4\)
as in the chart. We will have \(v\equiv1\) modulo any fixed
integer needed in the proof. At odd primes of \(S\) we are free
to prescribe \(u\) to any precision. The identity from the chart
homogenizes to
\[
 \begin{split}
 4 B_0 P_0^3(l^2 Z^3-b_0 v^6)
       ={}&v^2(2B_0 v^2+3l^2 K_0^2(P_0 Z-K_0 v^2))^2\\
          &+3(lu(P_0 Z-K_0 v^2))^2 .                             \tag{8}
 \end{split}
\]
At all odd primes of \(S\) we arrange \(K^3-nL^3\) nonzero modulo
the prime as explained below. If an inert prime \(p\notin S\)
divides \(l^2 Z^3-b_0 v^6\), both terms on the right vanish
modulo \(p\). The first excludes \(P_0 Z-K_0 v^2\equiv0\).
Thus \(p\mid u\) and \(p\mid l^2 C_0^3-b_0 D_0^3\).
This latter integer is nonzero by the noncube assumption and (6).
Avoid the finitely many possibilities by \(u\equiv1\) there.
Hence \(D\) in (2) has only split odd prime factors, with
\(3\nmid D\). We also have \((K,L)=1\) from (7).
## Local controls for the last mark

At every \(p\in S\) first set \(v=1\) locally. We choose \(u,t\)
locally so that \(x\in\mathbb Z_p,\ V\bar V\in\mathbb Z_p^\times\),
and some
\[
  b_p=\epsilon\overline{N(g_p)},\qquad
  g_p\in R_p^\times,\qquad
                    \ell(b_p)N_2(b_p)=n-x^3 .                       \tag{9}
\]
The integer \(x\) in (9) is the local value in (2). The choices
at \(p\) will be kept to sufficient finite precision by CRT.
In particular we can require \(h_1\equiv g_p/h\) to that precision
in \(R_p\), since \(h\) has unit norm there. This imposes the
last congruence in (5) at the primes of \(m\).
If a denominator occurs, it has a fixed finite valuation at the
local choice, so extra precision suffices. The real and size conditions
on \(u,t\) are imposed later.

### At odd primes of \(S\) other than three

At \(p\mid n\) take \(u=0\) locally. Then \(Z\equiv1/4\) and
\(K\equiv\rho/4\ne0\bmod p\). In particular \(D\) is a unit.
If \(\epsilon=1\), take \(t=0\). Then \(V=1\) and
\(x\equiv K/4=\rho/16\equiv1\bmod p\). The quantity \(n-x^3\)
is a ninth power of a unit by simple lifting at \(-1\bmod p\).
If \(n-x^3=w^9\), take \(g_p=w\).

For \(\epsilon=\omega^2\) and \(p\mid n,\ p\equiv2\bmod3\),
again take \(t=0\). As ninth powering permutes the units of
\(\mathbb Z_p\), use \(g_p=w\) with \(-2 w^9=n-x^3\).
For \(\epsilon=\omega^2\) and \(p\mid n,\ p\equiv1\bmod3\),
choose \(t\) with \(1+3 C^5 t^2\equiv0\bmod p\). This is possible
since \(C\equiv K^4/j^2\) and \(-3\) are unit squares.
We have \(B\equiv C^3\bmod p\), hence \(x\equiv0\bmod p\).
In \(R_p\) modulo \(p,\theta\) we have
\[
                 h\equiv J_*t C^2 U,\qquad U^2\equiv C .
\]
This is a unit, so \(h\) is a unit since \(\theta^3\equiv0\bmod p\).
Now start \(b_p\) at \(-3(1-\omega)=\omega^2 J_*^3\bmod p\).
It has unit norm and sum of coefficient cubes zero modulo \(p\).
Lift the first coefficient to solve (9), then lift a cube root
of \(b_p/\epsilon\), exactly as in the local choices of
[Unitary](Dec29FXUnitary.md#compatible-local-choices).

For \(p\nmid n,\ p\ge5\) outside the exception at seven,
\(K\equiv0\bmod p\). Thus \(K^3-n\ne0\bmod p\), and \(t=0\)
gives \(V=1,\ x\equiv0\bmod p\). Here \(n-x^3\) is a sum of
two cubes modulo \(p\). This holds by bijectivity of cubing
if \(p\equiv2\bmod3\), by inspection at seven, and by the Hasse
bound on the smooth projective diagonal cubic at \(p\ge13\),
since \(p+1-2\sqrt p>3\) and there are at most three points at
infinity. Lift a nonzero coordinate to obtain \(b_p\) with unit
norm, and use surjectivity of the norm from \(R_p\) on units.

If \(p=7,\ n\equiv\pm3\bmod7\), take a value of \(u\) with
\(K^3\equiv\mp1\bmod7\), respectively. Such a choice exists.
The four residues of \(K=\rho(C_0+3u^2)/D_0\) have sum
\(4\rho C_0/D_0\ne0\bmod7\). Indeed \(K_0\equiv P_0\) is a unit
and \(l^2+8b_0\not\equiv0\bmod7\), using \(8\equiv1\bmod7\)
and the noncube class of \(n\). The complement of the three
desired residues has sum zero. Take \(t=0\), so \(V=1\).
Directly from \(x=C/D\), now \(x^3\equiv\pm1\bmod7\), respectively,
giving \(n-x^3\equiv\pm2\), a nonzero sum of two cubes. Lift as
above. In particular \(K^3-n\ne0\bmod7\) also here.

### At two

The initial \(u\) can be any value in the indicated chart class.
If \(n\) is odd then \(K\) is even, \(D\) is odd and \(C\) even.
Take \(t=0\). Then \(x\) is even, so \(n-x^3\) is a unit and we
can solve (9) by lifting a unit cube and using norm surjectivity.

If \(n\) is even and \(\epsilon=1\), then \(l\) is odd, \(b_0\)
even, \(C_0\equiv1\bmod8\), and \(u\) odd. Thus \(Z,K\) are odd.
Now \(C\equiv1\bmod8,\ v_2(D)=2\).
Take \(t\) odd. Then \(A_0,B\) are odd, \(C+3t^2B^2\equiv4\bmod8\),
and \(x\) is odd. Also \(h\) modulo two is \(J_* t C^2 U\),
a unit by \(U^2\equiv C\). Since \(n-x^3\) is an odd ninth power
in \(\mathbb Z_2\), (9) follows.

If \(n\) is even and \(\epsilon=\omega^2\), \(2^{r_0}\mid K\)
gives \(v_2(D)=d,\ 2^{d+1}\mid C\).
Take \(t=0\) so \(V=1\) and \(x\) is even. Use the same lifting
at \(-3(1-\omega)\) as for the split divisors of \(n\).

### At three

Here \(D_0\equiv1,\ K_0\equiv P_0\equiv1\bmod3\). For \(3\nmid n\),
\(3\mid K\), hence \(3\nmid D\) and \(3\mid x\) at \(t=0\).
For \(3\mid n\) we have \(Z\equiv1,\ K\equiv\rho\ne0\bmod3\),
hence \(3\nmid D\) and \(x\equiv K/4\equiv\rho\bmod3\).
In all cases \(h\equiv1\bmod1-\omega\).

When \(\epsilon=1,\ 3\nmid n\), use \(t=0\) and
\(y_p^3=n-x^3\equiv-1\bmod9\). When \(\epsilon=\omega^2\), take
\(t=0\). Our sign choice gives \(n-x^3\equiv\pm2\bmod9\), using
\(\rho\equiv(-1)^d\bmod3\) for \(3\mid n\). Take
\(2y_p^3=n-x^3\). Recall that unit cubes in \(\mathbb Z_3\) are
exactly \(\pm1\bmod9\). In both cases all scalar units are norms
in \(R_3\). For \(n\equiv-1\bmod9\), use \(N(1-\theta)=1-n\)
to generate the classes modulo unit cubes. For \(n\equiv\pm2\bmod9\)
use \(N(\theta)=n\), and for \(n\equiv\pm3\bmod9\) use
\(N(1+\theta)=1+n\). Thus (9) holds with \(b_p=y_p\) or
\(b_p=(1+\omega)y_p\), respectively.

Finally, for \(9\mid n\), varying \(u,t\bmod3\) gives every lift
of \(x\equiv1\bmod3\) modulo nine. Indeed \(K=\rho(C_0+3u^2)/D_0\),
\(C/D\equiv K/4\bmod9\) and \(B^2/D\equiv1\bmod3\).
The two contributions to \(x\) modulo nine are therefore
\(3u^2+3t^2\) in addition to the fixed class.
Choose \(x\equiv1+n/3\bmod9\). Then \(n-x^3\equiv-1\bmod27\),
a ninth power of a unit. To see this, \(((-1+3s)^9+1)/27\)
is a polynomial in \(\mathbb Z_3[s]\) reducing to \(s\bmod3\)
with unit derivative. Use the scalar ninth-power solution to (9).


## Choosing the fixed principal factor

Use the local conditions just obtained to require \(h_1\) in
fixed integral residue classes at the primes of \(S\), all of unit
norm there. Also impose unit norm at the finitely many primes
of \(D_0(l^2 C_0^3-b_0 D_0^3)\) outside \(S\).
Apply the one-variable construction of
[Unitary](Dec29FXUnitary.md#global-construction-and-size) so that
\(h_1,\sigma h_1,\sigma^2h_1\) are pairwise coprime,
\((T,\bar T)=\mathcal O\), and
\[
                      \theta\equiv z_0\bmod h_1
\]
for some rational integer \(z_0\), hence \(z_0^3\equiv n\bmod H\).
Every prime of \(H\) is split and exceeds 97. Indeed inert primes
and the prime above three would divide \(T\) together with \(\bar T\).

One can at the same time make \(T\) arbitrarily large in any open
angular interval in \(\mathbb C^\times\). Here is the variation
of that construction. Use the line \(h_1=h_*+Q a_* s\) for \(s\)
a positive integer, where \(a_*\) is an Eisenstein integer with
\(a_*^3\) pointing into the desired interval, and \(Q\) incorporates
all local precisions. Such \(a_*\) exist by density of rational
directions. Include the primes of \(N_2(a_*)\) in \(Q\), with
\(h_*\) of unit norm there. The three complex values of \(h_*/a_*\)
may be made distinct and disjoint from their conjugates by the
same two bounded shifts, now by multiples of \(Q a_*\theta\)
and \(Q a_*\omega\). Avoid the finite set of bad primes for the
discriminant and resultant as before. The leading term of \(T\)
is \(Q^3 a_*^3 s^3\).

Write \(\eta=\epsilon\bar T\) and choose an interval on which
\(\ell(\eta)<0\), extending \(\ell\) real-linearly to \(\mathbb C\).
The number
\[
                       q_*=\sqrt[3]{-H\ell(\eta)}
\]
can now be made arbitrarily large. The directions in the theorem
will have complex coordinates \(\xi+\omega\zeta=\eta/q_*\).
This lies on the required curve by the identity
\(\ell(b)N_2(b)=y^3+z^3\). Every direction on that curve arises
by rescaling a ray in \(\ell<0\), with continuous dependence on
the ray. This proves density once the construction is complete.

## Fitting the slope and transferring the factor

Define
\[
 q(k)=\frac{k^4+8nk}{4(k^3-n)},\qquad
                k(s)=\frac{\rho(C_0+3s^2)}{D_0}.
\]
In our construction \(C/D=q(K/L)=q(k(u/v))\). The composite
tends to infinity with strictly positive derivative for all large
positive \(s\). Therefore take \(q_*\) so large that
\(q(k(s_*))=q_*\) for some \(s_*>0\) with strictly positive
derivative, and with \(k(s_*)\) large enough that all of
\(k^3-n,\ k^4+8nk,\ q(k)^3+n\) are positive there.

Before approximating \(s_*\), make a further fixed choice of \(u\)
modulo each prime \(p\mid H\) at \(v\equiv1\). Require \(C,D,A_0\)
to be units and, writing \(a'=Dz_0\), require
\[
      C^3-nD^3\ne0,\qquad
     -C^3-3C^2a'+3C(a')^2+2(a')^3\ne0\pmod p.                     \tag{10}
\]
These are possible because \(p>97\) and \(\rho,D_0\) are units.
As polynomials in \(K\), \(C,D,A_0\) and the two tests have
degrees \(4,3,12,12,12\), respectively, with nonzero leading
terms. Their product after substituting the quadratic in \(u\)
has degree at most 86. Take \(j=1\) or 2 according to the already
fixed parity.

Combine these choices, all earlier local choices for \(u\), the
chart condition modulo \(D_0\) and the inert exclusions following
(8). They are compatible. At two we may use any sufficiently
precise representative within the chart class. Choose a fixed
split prime \(p_*\) outside all the data, and take arbitrarily
large powers \(v\) of \(p_*\) congruent to one modulo the resulting
fixed common modulus, including the precision required for \(v\)
at the local steps. Impose \(u\equiv1\bmod p_*\) as well. Thus
\(u\) lies in a fixed progression. For each \(v\) choose \(u\) in
that progression so that
\[
                       u-s_* v\asymp 1
       \quad\text{or}\quad s_*v-u\asymp1
\]
as prescribed, staying at least one away from zero in either choice.
It follows that \(q=C/D\) differs from \(q_*\) by order \(1/v\)
with either sign and
\[
              K,L\asymp v^2,\qquad C,D\asymp v^8,\qquad
                              A_0\asymp v^{24}.                     \tag{11}
\]
All implied constants hereafter may depend on the fixed choices.

For the transfer choose \(J_0^2\equiv-3\bmod H\), possible by
splitting and simple lifting. Impose the congruence
\[
              J_0 C A_0 t\equiv(C+Dz_0)U(z_0)\pmod H .            \tag{12}
\]
This specifies a class since the coefficient is a unit. By (2)
and \(U(z_0)^2\equiv C-Dz_0\), it gives \(G(z_0)\equiv0\bmod H\).
Equation (3) and the units in (10) give
\(x\equiv z_0\bmod H\), hence \(h_1\mid x-\theta\) once \(x\)
is integral. Moreover \(V\bar V\) is a unit at all primes of \(H\).
To prove this, reduce (3) modulo such a prime. We already have
\(N(G)=0\) there, by evaluating at \(z_0\). Vanishing of \(V\bar V\)
would force the derivative of \(x^3-n\) in \(t\) to vanish.
But \(x\equiv z_0\) is a unit and
\[
                D x'=6tB(2C^3-nD^3+9C^2 A_0^2 t^2).
\]
By (10) and (12), \(t\) is a unit,
\(B=C(C^2-Ca'+(a')^2)\) is a unit, and the last factor is
\(-C^3-3C^2a'+3C(a')^2+2(a')^3\), again a unit.
This proves the assertion.

## Integrality and primitivity

For every odd prime power dividing \(D\) we have a split prime,
and \(C,A_0\) are units there. Indeed if \(p\mid L\), then
\(C\equiv K^4/j^2\bmod p\), and otherwise
\(C\equiv9K^4/j^2\bmod p\), with \(p\nmid K\) by construction.
In particular \(C\) is a unit square to the required precision.
Choose \(t\) modulo the entire odd part of \(D\) so that
\(C+3A_0^2 t^2\equiv0\) there. Then \(B\equiv A_0\bmod D\)
by the formula in (2), so \(x\) is integral at all these primes.
Also \(h\equiv J_*t C^2 U\bmod p\) in \(R\), a unit as \(U^2\equiv C\).
The prime two has already been treated. Thus \(x\in\mathbb Z\)
and \(\gcd(D,V\bar V)=1\).
The first equation of (3) now gives \(h\mid x-\theta\) since
\((h,\alpha)=R\) by (2) and \(V\in hR\).

The specified classes of \(t\) at \(S\), at \(H\), and at the odd
part of \(D\) have pairwise coprime moduli, and give a progression
of modulus \(O(v^8)\). It remains to ensure \((V,\bar V)=\mathcal O\).
For each fixed \(u,v\) the polynomial \(x(t)^3-n\) is squarefree
over \(\mathbb Q\). Indeed every critical point of \(x(t)\) gives
a rational critical value. If \(tB=0\), the value is \(C/D\).
Otherwise \(x'=0\) forces \(t^2\) rational by the displayed derivative.
Since \(n\) is a noncube and nonzero, no such value is a cube root of \(n\).
By (3), \(V(t),\bar V(t)\) have nonzero resultant. This resultant
has norm at most \(v^{O(1)}\) by (11) and the fixed degrees.

At every prime of this integer norm not already covered by the
unit conditions, forbid \(V(t)\bar V(t)\equiv0\bmod p\).
There are at most twelve forbidden classes on the progression since
this integral polynomial has degree at most twelve and constant
term one. Each prime in question exceeds 97. The same elementary
inclusion-exclusion as in [Unitary](Dec29FXUnitary.md#global-construction-and-size)
gives a choice with
\[
                           v^8\le t\le v^{8+o(1)}.                  \tag{13}
\]
Indeed if there are \(\nu=o(\log v)\) primes, any interval of
\(2\cdot169^\nu\) consecutive progression indices suffices.
Any common prime ideal of \(V(t),\bar V(t)\) would divide the
resultant, so this proves their coprimality. We have obtained (5).

## The final estimates

Equation (2), (11), and (13) give
\[
 \begin{aligned}
        x&=\frac{27 C^4 A_0^4 t^6}{D}(1+O(v^{-28})),\\
        V&=27 C^3 A_0^4 t^6(1+O(v^{-28})).
 \end{aligned}
\]
For example the leading part of \(h\) is \(3C A_0 t^2\alpha\).
Even though one component of \(\alpha\) might in principle be small,
here all three are comparable to \(v^8\) since \(q\to q_*\) is large.
The conjugate values of \(U\) are \(O(v^4)\), so the relative size
of the \(J_*\) term is \(O(v^{-28})\). The norm of \(\alpha\) is
\(A_0\). The same calculation for \(x\) gives an error no larger.
Hence
\[
 \begin{aligned}
    x&=v^{168+o(1)},\qquad b/x=\eta/q+O(v^{-28}),\\
    e/x&=-q^2/H+O(v^{-28}),\\
    E/x&=\frac{q_*^3-q^3}{Hq}+O(v^{-28}) .
 \end{aligned}
\]
This has the requested sign and magnitude since
\(|q_*-q|\asymp v^{-1}\). If a sign change of \(n\) was used,
negate \(x,b,e\). With \(S_*=\operatorname{diag}(-1,1,1)\),
\(S_* X_0(n) S_*^{-1}=-X_0(-n)\). Replacing the conjugator by
\(-A S_*\) therefore restores the level and retains its determinant.
This proves (1).

## Verification scope

[UnitarySeed](Dec29FXUnitarySeed.lean) checks (8), the homogenized
square for \(U\), and the generic polynomial identities giving
the first part of (3), over a domain.
[UnitaryCritical](Dec29FXUnitaryCritical.lean) checks the derivative
via square-zero increments, the critical values, the transfer
factorizations, the nonvanishing derivative and the differentiated
product test.
[UnitaryLocal](Dec29FXUnitaryLocal.lean) checks the finite choices
and calculation at seven, the two-parameter table modulo nine,
the lift to ninth powers at the \(9\mid n\) residue, and the
displayed split-prime identities. It uses the earlier
[prime-power lifting lemma](Dec27TransferPrecision.lean).
These files replayed in order after the modules listed in
[Unitary](Dec29FXUnitary.md#verification-scope), with printed axiom
lists contained in `propext`, `Classical.choice`, `Quot.sound`.
The prime choices, general local and global assembly, coprimality
and resultant argument, and all estimates in (1) are on paper.
The full approximation theorem is not formalized.
