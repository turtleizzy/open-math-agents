# Simultaneous removal of denominator primes on an elliptic family

Let \(n\) be a noncube integer outside \(4,5\bmod9\). Write \(C_b\)
for the elliptic curve \(x^3+y^3=b\) with origin at infinity, and
\(\operatorname{den}(a)\) for the positive reduced denominator of a
rational number.

## Result

There is a choice \(e\in\{1,2\}\) and a set of positive lower density
of positive integers \(u\), coprime to \(42n\), with the following
properties. Put
\[
 t=7\cdot3^e u,\quad s=nt^3,\quad L=s^2+27,\quad
 A=-\frac{s^3+36s^2+675s+6804}{3tL},\quad D=A^3-n .
\]
Let \(L_0\) be the part of \(L\) prime to six and put \(c=\operatorname{den}(A)\).

* We have \(c=3^{e-1}u L_0\), with \((u,L_0)=1\) and \(L_0\asymp_n u^6\).
  Every prime of \(L_0\) splits completely in
  \(\mathbb Q(\omega,\sqrt[3]n)\), where \(\omega\) is a primitive
  cube root of unity. At any prescribed finite list of such split
  primes \(\ge13\) not dividing \(n\), their valuations in \(L_0\)
  can be prescribed as arbitrary positive integers.
* The integer \(c^3D\) is a sum of two cubes over every
  \(\mathbb Z_\ell\). The rational ranks satisfy
  \[
      \operatorname{rk} C_D\ge1,\qquad \operatorname{rk} C_{nD}\ge2 .
  \]
  The second bound can be increased to **three** if
  \(v_3(n)=1\).
* At every prime \(\ell\mid L_0\) write \(h_\ell=v_\ell(L_0)\).
  Choose **any** rational pair \(X,Y\) on \(C_D\) such that
  \[
      v_\ell(X)=v_\ell(Y)=-h_\ell-k_\ell,\qquad k_\ell\ge h_\ell
                       \qquad(\ell\mid L_0).
  \]
  There are infinitely many such pairs with all \(k_\ell\)
  arbitrarily large. A single rational point on the explicit
  auxiliary elliptic curve below then gives a new triple
  \(a^3-b^3-d^3=n\) with all three coordinates **units simultaneously
  at every prime of \(L_0\)**. If the pair is chosen near infinity,
  one also obtains
  \[
         a^3\equiv n,\qquad b+d\equiv0\pmod{\ell^{k_\ell}}
                         \qquad (\ell\mid L_0).
  \]
  The point on the auxiliary curve can be taken from the multiples
  of one explicit rational point, independently of the ranks used
  to obtain \(X,Y\).

The local removal statement is a property of a particular rational
transformation. It controls primes contributing
\((6/7+o(1))\log c\) to the logarithm of the denominator of \(A\).
There is no bound here on the *new* denominator outside these primes.
The method does not establish the existence of an integer triple.

The density and rank assertions use external arithmetic results
specified below, including the reported December 2026 \(abc\) and
rank theorems. The simultaneous removal for a given pair is
independent of these inputs.

## A rational transformation

For parameters \(p,q,v\) put
\[
\begin{aligned}
 U&=p^3-nq^3,& V&=p^3-n^2v^3,& W&=q^3-nv^3,& M&=p^2-nqv,\\
 \beta&=p^2q+npv^2+nq^2v,&
 \gamma&=p^2v+pq^2+nqv^2.
\end{aligned}
\]
Then \(V=U+nW\) and \(\beta^3-n\gamma^3=UVW\).
For the latter identity one can take norms of
\[
   \beta-\theta\gamma=(q-\theta v)(p-\theta q)(p-\theta^2 v),
                              \qquad \theta^3=n .
\]
Use parameters on \(\beta=A\gamma\), and take
\(x=\gamma X,\ y=\gamma Y\) so that \(x^3+y^3=UVW\).
Define
\[
\begin{aligned}
 B&=WM^3+y^3,& J&=\gamma B-3p^2v y^3,\\
 a_0&=\beta B-3p^2q y^3,& b_0&=xB,& d_0&=y(B-3p^2M^2W).
\end{aligned}
\]
For arbitrary \(x,y\), expansion gives
\[
  a_0^3-b_0^3-d_0^3-nJ^3=(UVW-x^3-y^3)B^3.
\]
Thus when \(J\ne0\) we may use
\((a,b,d)=(a_0,b_0,d_0)/J\).
In particular simultaneous local control of the single term
\(3p^2v y^3\) can suffice to remove primes dividing \(\gamma\).

Here is how we vary the parameters. Put \(\delta=1-n/A^3\),
and take the auxiliary curve
\[
          E:\quad \eta^2=4\xi^3+n^2\delta^2 .
\]
Away from \(W=0\), define \(w=\beta/W,\ H=\gamma/W,\ r=U/W\).
Then \(w^3-nH^3=r(r+n)\), \(H=w/A\), and we get a point of \(E\)
by taking \(\xi=\delta w,\ \eta=\delta(2r+n)\).
Conversely solve these last formulas for \(w,r\), take \(H=w/A\),
and set
\[
             p=w^2+rH,\qquad q=wH+r,\qquad v=H^2-w.          \tag{1}
\]
The identities \(U=rW,\ \beta=wW,\ \gamma=HW\) follow by substitution.
For parameters obtained in the forward direction, (1) recovers
their projective ratios when \(v\) and \(H^2-w\) are nonzero.
Indeed
\[
  (\gamma^2-\beta W)q=(\beta\gamma+UW)v,\qquad
  (\gamma^2-\beta W)p=(\beta^2+U\gamma)v .
\]

## A choice with simultaneous contacts

Write
\[
\begin{aligned}
 Q&=s^2+18s+189,& R&=s^3+36s^2+675s+6804,\\
 F&=s^4+54s^3+1512s^2+24786s+250047,& G&=sF+1259712 .
\end{aligned}
\]
At
\[
                (p_0,q_0,v_0)=(-324,tQ,108t^2)
\]
the values of our forms are
\[
\begin{aligned}
 \beta_0&=108tLR,& \gamma_0&=-324t^2L^2,\\
 U_0&=-LG,& V_0&=-1259712L,& W_0&=t^3 LF.
\end{aligned}
\]
In particular \(\beta_0/\gamma_0=A\),
\[
   FG=R^3+27sL^3,\qquad
   D=-FG/(3tL)^3,\qquad \delta=FG/R^3 .
\]
We denote by \(P_0\) the resulting point of \(E\).

At a prime \(\ell\ge5\) dividing \(L\), both \(t\) and \(n\)
are units. The congruence \(s^2=-27\bmod\ell\) gives a square root
of \(-3\) and \(s=(-s/3)^3\bmod\ell\). Thus \(\ell\equiv1\bmod3\)
and \(n\) is a cube modulo \(\ell\), giving complete splitting.
In particular \(\ell\ne5\).
The following remainders modulo \(L\) are useful.
\[
\begin{aligned}
 Q&\equiv18(s+9),& R&\equiv648(s+9),\\
 F&\equiv23328(s+9),& G&\equiv209952(s+3).
\end{aligned}
\]
Neither \(s+9\) nor \(s+3\) can vanish modulo \(\ell\). Also
\[
      G^2-sFG+s^2 F^2=L\,J_1,\qquad
      J_1\equiv 9183300480(s+3)\pmod L ,
\]
where the constant is \(2^7 3^{15}5\). Consequently the valuations
of \(\beta_0,\gamma_0,U_0,V_0,W_0\) are \(h,2h,h,h,h\)
respectively, where \(h=h_\ell\).

## Matching all local depths by one multiple

At \(P_0\) the values \(w_0,r_0\) are units at \(\ell\),
\(v_\ell(H_0)=h\), and \(\delta\equiv1\bmod\ell^{3h}\).
The curve \(E\) has good reduction there.
For \(r_0=-G/(t^3 F)\) the last calculation gives
\[
           v_\ell(r_0^2+nr_0+n^2)=h.
\]
In particular \(\xi_0,\eta_0\) are units and
\(v_\ell(\xi_0^3+n^2\delta^2)=h\). Indeed
\(\xi_0^3=\delta^2r_0(r_0+n)\), and
\(\eta_0^2\equiv-3n^2\delta^2\bmod\ell\).

The tangent formula on \(E\) gives
\[
        \xi(2P_0)-\xi_0
          =-3\xi_0(\xi_0^3+n^2\delta^2)/\eta_0^2 .
\]
This difference has valuation \(h\), while
\(\eta(2P_0)-\eta_0\equiv-2\eta_0\bmod\ell\).
Adding \(2P_0\) and \(P_0\) now gives
\(v_\ell(\xi(3P_0))=-2h,\ v_\ell(\eta(3P_0))=-3h\).
In the formal group at infinity the point \(3P_0\) has exact
depth \(h\).

For \(\ell>3\) the formal logarithm is an isomorphism of each
positive depth subgroup with the corresponding additive ideal of
\(\mathbb Z_\ell\). See [Silverman, IV.6](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=150)
and the application to good reduction in Chapter VII.
Therefore the multiples \((1+3j)P_0\) are dense in the disk
of points congruent to \(P_0\bmod\ell^h\). The same \(j\) can
approximate any specified points of these disks at every
\(\ell\mid L_0\), by CRT on \(j\).

In each such disk \(r\) is an integral local parameter since
\(\delta w^3=r(r+n)\) with \(3\delta w^2\) a unit. In (1),
the three parameters are units since modulo \(\ell\) they are
\(w^2,r,-w\). At the starting point (1) rescales the original
triple by a unit, so the new \(W\) has valuation \(h\) there.
As a function of \(r\), its reduction is
\[
        W=(wH+r)^3-n(H^2-w)^3
                    \equiv r^3+n r(r+n)\pmod{\ell}.
\]
The derivative is a unit at \(r_0\), since \(r_0\) is nonzero
and is a simple root of \(r^2+nr+n^2\bmod\ell\). This reduction
also computes the derivative, by the implicit equation for \(w\)
and \(H=A^{-1}w\). Hensel lifting in the disk therefore attains
every \(W\) of valuation at least \(h\). Choose exact valuation
\(k_\ell\) and approximate modulo \(\ell^{k_\ell+1}\).
The preceding density gives a single rational multiple of \(P_0\)
achieving all these conditions. Now \(\beta=wW,\gamma=HW\)
have valuations \(k_\ell,k_\ell+h\), so \(x,y\) are units.

Modulo \(\ell^{k_\ell}\), \(B=y^3\), \(J=-3p^2 v y^3\),
and the three numerators are \(-3p^2 q y^3,xy^3,y^4\).
These are all units. Also \(a\equiv q/v\bmod\ell^{k_\ell}\) and
\(q^3-nv^3=W\). For pairs sufficiently near infinity we have
\(x/y=X/Y\equiv-1\bmod\ell\), so \(x^2-xy+y^2\) is a unit.
Since \(x^3+y^3=UVW\) and \(W\) has valuation \(k_\ell\), the
claimed congruence on \(b+d\) follows.

## Two independent directions

The curve \(E\) is isogenous to \(C_{nD}\).
Indeed \((4\xi,4\eta)\) gives the model
\(y^2=x^3+16(n\delta)^2\). If \(b=16(n\delta)^2\), the formulas
\[
 x'=(x^3+4b)/x^2,\qquad y'=y(x^3-8b)/x^3
\]
give a nonconstant map to \(y'^2=x'^3-432(n\delta)^2\), the
Weierstrass model of \(C_{n\delta}\).
For instance the two Fermat coordinates are
\((36n\delta\pm y')/(6x')\). Finally \(\delta=D/A^3\).

The second point we use on \(E\) is
\[
              P_1=(n/A,-n(1+n/A^3)).
\]
We impose the additional condition that \(F\) and \(G\) each
have a prime divisor to exponent one, outside \(6n\) and not
dividing the other polynomial. This will only cost a fixed
congruence condition on the parameter.

With \(a=n\delta\) use the map to \(\mathbb Q^\times/\mathbb Q^{\times3}\)
given by \(\kappa(\xi,\eta)=[(\eta-a)/2]\), with values
\([1]\) at infinity and \([1/a]\) at \((0,a)\).
This is a homomorphism. Vertical lines give inverse classes by
\((\eta-a)(\eta+a)=4\xi^3\). On a line \(\eta=m\xi+b\)
with \(b\ne a\), the product of the three values before taking
classes is \(((b-a)/2)^3\), by evaluating the polynomial for
intersection at \(\xi=(a-b)/m\) when \(m\ne0\).
The horizontal case is immediate. When \(b=a,\ m\ne0\) the
two roots other than zero have product \(-ma/2\), giving product
\(-m^3/8\) including the assigned value at \((0,a)\).
For \(b=a,\ m=0\) the intersection is triple.

Writing \(T=(0,-a)\), we obtain
\[
       \kappa(P_0)=[G^2],\qquad
       \kappa(P_1)=[n],\qquad
       \kappa(T)=[nFG].
\]
The first value follows from \((\eta_0-a)/2=\delta r_0\).
These classes are independent. Valuations at the chosen prime
of \(F\) and then the chosen prime of \(G\) eliminate the
third and first classes. The remaining \(n\) is a noncube.
Also \(E(\mathbb Q)[3]\) consists only of infinity and
\((0,\pm a)\). The tangent calculation would otherwise require
\(\xi^3=-a^2\), impossible by the chosen valuation at \(F\).
Thus \(E(\mathbb Q)/3E(\mathbb Q)\) has dimension at least
three, giving rank at least two by Mordell–Weil.
This argument for rank two does not use any conjectural rank
comparison or analytic input.

## Supplying the parameters

First choose \(t=7\cdot3^e u\) with \(e=1\) or 2 and \(u\) coprime
to \(42n\). The following local choices are fixed congruences.

* At 3 we have \(v_3(L)=3,\ v_3(R)=5\).
  Therefore \(v_3(A)=1-e\). At \(e=1\), the residue of \(A\) at 3
  is the negative inverse of \(t/3\bmod3\), so either unit residue
  is possible. Choose it so \(A^3-n\) is \(\pm1\) or \(\pm2\bmod9\).
  This is possible in all seven admissible classes. At \(e=2\)
  the integral unit \(3A\) has cube \(\pm1\bmod9\), as does
  \(27D\) modulo 9.
* At 7, \(R(0)=6804\) has valuation one, \(v_7(s)\ge3\), and
  \(L\) is a unit. Thus \(A\) is a unit whose reduction can be
  chosen arbitrarily by the unit part of \(t\). Choose \(A^3\)
  so that \(A^3-n\) is not \(3,4\bmod7\).
* At 2, \(t\) is odd. When \(s\) is odd,
  \(v_2(L)=2\) and \(R\equiv0\bmod4\). For even \(s\)
  the denominator \(3tL\) is odd.

The remainders at primes dividing \(L_0\) and
\(R(0)=2^2 3^5 7\) give exactly the asserted denominator of \(A\).
At 3 the listed residues of \(c^3D\) are sums of two cubes in
\(\mathbb Z_3\), since every unit congruent to \(\pm1\bmod9\)
is a cube there. At 7 the allowed residues have a two-cube
solution with at least one unit, which lifts. At primes
\(\ell\equiv2\bmod3\) one uses bijectivity of cubing in the residue
field, also using \(1,-1\) at zero. At \(\ell\ge13\) the Hasse
bound ensures an affine point for every nonzero level in the
residue field. It is smooth, as is \(1,-1\) at zero. This proves
the local assertion.

For prescribed split primes \(\ell\ge13\) prime to \(n\), the
polynomial \(L\) has a simple root in \(u\bmod\ell\): take
\(s=J^3\) where \(J^2=-3\), and use a cube root of \(n\).
This allows the indicated exact valuations by CRT.

To impose the prime conditions on \(F,G\), take distinct large
auxiliary primes with simple roots of \(F(nt^3),G(nt^3)\)
respectively in \(t\). Such primes exist by Schur's theorem
on prime divisors of polynomial values. The two polynomials are
coprime since \(G-sF=1259712\). Each is separable, as the
constant terms are nonzero and the polynomial Bezout identities
in [Seven](Dec29AGISeven.lean) verify separability of \(F,G\)
as polynomials in \(s\). Choose valuations exactly one by CRT.

## Root numbers and rational pairs

Here we use the root-number formula
[Kezuka, Proposition 4.1](https://arxiv.org/pdf/2110.05521#page=13).
For the positive cube-free integer \(\mu\) in the rational
cube class of \(b\), the root number of \(C_b\) is
\[
  (-1)^{r(\mu)-\tau(\mu)-1},\qquad
  r(\mu)=\#\{\ell\mid\mu:\ell\equiv2\bmod3\},
\]
where \(\tau(\mu)=1\) for \(\mu\equiv\pm1\bmod9\),
\(-1\) for \(v_3(\mu)=1\), and zero otherwise.
Signs of rational numbers do not affect their cube classes.

At all primes away from \(3n\), the contributions to
\(r\) coincide for \(D,nD\). If \(v_3(n)=1\), we can
choose \(e\) to make the two root numbers equal. Indeed choose
the same open conditions on \(t\) for both choices of \(e\)
at every prime dividing \(n\) other than 3, fixing all the
valuations needed there. This is compatible with the preceding
conditions since \(3\) is a unit there. For \(e=1\) choose the
residue of \(A\) as above, giving \(D\equiv\pm2\bmod9\)
when \(v_3(n)=1\). For \(e=2\), \(27D\equiv\pm1\bmod9\).
Hence \(\tau\) for \(D\) switches between 0 and 1, while
\(\tau\) for \(nD\) stays at \(-1\). This switches the ratio
of root numbers. When \(v_3(n)\ne1\) we can simply take \(e=1\).

It remains to arrange root number \(-1\) for \(C_D\).
The class of \(D\) is that of \(FG\). Select a sufficiently
large auxiliary prime \(p_*\equiv2\bmod3\) outside all specified
primes such that \(G\) has a simple root modulo \(p_*\).
Indeed \(G\) is of odd degree, so complex conjugation fixes
one of its roots. Apply Chebotarev to the compositum of its
splitting field with \(\mathbb Q(\omega)\), using the class
of complex conjugation. Cubing is bijective modulo \(p_*\),
so \(G(nt^3)\) also has a simple root there. We may choose
valuation 0 or 2 for \(FG\) at this prime.

Take a finite set \(S\) containing all the above primes, those
dividing \(6n\), the primes at which \(F G\) as a polynomial in
\(u\) has bad reduction and all primes up through its degree.
At each prime of \(S\) prescribe a sufficiently small residue disk
in the preceding open conditions, fixing the valuation of \(FG\)
and, at 3, the class of its unit part modulo nine. This gives two
progressions differing only in the choice at \(p_*\).
On either progression, \(FG\) is squarefree outside \(S\)
for a positive proportion of the parameters. Here we use
[Granville, Theorem 1](https://dms.umontreal.ca/~andrew/PDF/polysq3.pdf#page=2)
with the external [integer \(abc\) theorem](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L281-L310).
More explicitly substitute the progression and divide the
polynomial by the fixed prime powers at \(S\). Take the step
of the progression divisible by their product, so the resulting
polynomial has integer coefficients. It is a unit at the specified primes and
has no fixed prime divisor outside \(S\) by the degree condition.
Equivalently use the fixed-divisor version of Granville directly
on the substituted integer polynomial.

The parity of the sum of the exponents at inert primes of
\(|FG|\) is fixed from the unit part modulo three and the
eventual real sign. To get the parity of \(r(\mu)\) one replaces
each exponent \(j\) by \(\mathbf1_{3\nmid j}\). Outside \(S\)
there is no change by squarefreeness. Within \(S\), all changes
are fixed except at \(p_*\), where the two choices give opposite
parities. Thus one progression gives the required root numbers.
By the functional equation and the external
[rank theorem](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/386.md)
a negative root number implies odd Mordell–Weil rank.
This proves the rank assertions.

Finally a nontorsion point on \(C_D\) has nonzero multiples
arbitrarily close to infinity simultaneously at the finitely
many primes of \(L_0\). For example take a multiple in sufficiently
small open subgroups at all these primes by compactness of the
local projective groups. Approaching infinity gives precisely
the input denominator condition, with \(X/Y\) tending to \(-1\).
The choices can be made at arbitrarily large additional depths.
This completes the proof.

## Verification

[Mobius](Dec29AGIMobius.lean) verifies the homogeneous transformation,
its residual identity and the inverse equations.
[Seven](Dec29AGISeven.lean) verifies the parameter identities,
remainders, separability certificates, tangent calculation and
some elliptic identities. The local lifting, rank and density
arguments are paper proofs.
