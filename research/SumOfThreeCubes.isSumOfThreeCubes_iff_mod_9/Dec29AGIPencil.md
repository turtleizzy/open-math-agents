# A balanced integral norm equation with simultaneous real and modular approximation

Write \(E=\mathbf Q(\omega)\), \(\omega^2+\omega+1=0\), \(I=\mathbf Z[\omega]\),
\(J=1+2\omega\), \(Q(X)=X\bar X\), \(F(x+\omega y)=x+y\).
Fix a signed noncube integer \(n\) avoiding \(4,5\bmod9\). Put
\(L=E(\theta)\), \(\theta^3=n\), and write \(N=N_{L/E}\).
Fix either embedding of \(E\) into \(\mathbf C\).

**Theorem.** Fix \(\xi\in\mathbf C^\times\). For every positive integer \(m\)
there exist integers \(x,y,z,h\), \(X=x+\omega y\), with
\[
 n=z^3+hQ(X),\qquad h\equiv F(X)\pmod m,\qquad X/(1-\omega)\in N L^\times,
\]
\[
 |z|\asymp m^{294},\qquad
 X/z=-\xi+O(1/m),\qquad h/z=-1/Q(\xi)+O(1/m).
\]
The constants may depend on \(n,\xi\). The real linear extension of \(F\)
and \(Q(\xi)=|\xi|^2\) are understood. On taking \(Q(\xi)F(\xi)=1\)
(for instance \(\xi=1\)), the defect satisfies
\[
                  h-F(X)\in m\mathbf Z,\qquad |h-F(X)|\ll |z|/m.
\]
In particular each fixed modulus allows infinitely many rows with
relative defect tending to zero, by using its positive multiples.

The identity \(F(X)Q(X)=x^3+y^3\) shows what is missing.
The absolute bound above is too large to force \(h=F(X)\).
This theorem does not give a representation by three cubes.

The argument below is a mathematical proof. The Lean files
[Pencil](Dec29AGIPencil.lean) and [Choice](Dec29AGIChoice.lean) check
the indicated algebraic portions only.

## 1. Polynomial construction

For a rational \(t\ne0\) put
\[
 T=nt^3,\qquad P=T(1+T),\qquad \Delta=108t(1-T).
\]
All are nonzero since \(n\) is a noncube. Use a parameter \(l\), and put
\[
\begin{aligned}
 D&=T(1+T)^2l^2,\\
 H&=27+T^2l^2(9+D)^2,\\
 Z&=27(1+8T)+T^2l^2(15+6T+D)^2,\\
 U&=27(8T^2+20T-1)+T^2l^2[27(4T^2+14T+13)+18(T+2)D+D^2],\\
 V&=6Tl[9(T+2)+D],\qquad W=U+JV.
\end{aligned}
\]
Then
\[
        Z^3-HQ(W)=n\Delta^3,\qquad W\in N L^\times
\]
for every rational \(l\). The second assertion follows from
\[
 W=\frac{N(R^2+J\delta R-3\delta^2+b)}{P^2},
\quad a=t\theta,\quad \delta=a+a^2,\quad R=Pl,\quad b=3T(5+2T),
\quad N\delta=P.
\]
These are the lemmas **identity**, **normW**, **normP** in Pencil. To see the source,
take \(f(R)=R^3+bR\) and \(\beta=-3P(1-2a-2a^2)\). Then
\[
 f(J\delta)=J\beta,\qquad f(R)^2+3\beta^2=P^2(Z-\Delta\theta),
\qquad N(R-J\delta)=P[Tl(9+D)+3J].
\]
Taking norms after factoring the difference of the two values of \(f\)
gives the formulas. In particular at every rational prime where
\(L\) splits completely and \(t,T,1+T\) are units, \(H\) has a
\(\mathbf Z_p\)-root, by taking \(R=J\delta\) in a chosen embedding.

The polynomial \(Z^3-n\Delta^3=HQ(W)\) is squarefree. Indeed each of
the three factors \(Z-\Delta\theta_i\), \(\theta_i^3=n\), is a product of
two cubics \(f(R)\pm J\beta_i\) up to a constant. The six constants
\(\pm J\beta_i\) are distinct, and their squares are nonrational
since \(\beta_i^2=9P^2(1+8T+4(T-1)t\theta_i)\).
Every squared critical value of \(f\) is rational.

For \(\eta\in E^\times\), the row
\[
            z=Z/\Delta,\qquad X=-\eta W,\qquad h=-H/(\Delta^3 Q(\eta))       \tag{1}
\]
satisfies \(n=z^3+hQ(X)\), as also checked by **row**.
The leading terms of \(H,Z,W\) all equal \(P^4l^6\).

## 2. Elementary sieve

Use the rank-six order \(\mathcal A=I[\theta]\) in \(L\), with any fixed
integral basis of this order. At every \(p\nmid3n\) the reduction modulo
\(p\) is a product of finite fields. A degree-one factor forces both
\(\omega\) and \(\theta\) to exist modulo \(p\), so all factors have degree
one and \(p\) splits completely in \(L\). At all other such primes
we avoid elements vanishing in even one factor.

Here is the uniform estimate used twice below. Let \(B\) be large,
\(M\ge1\) an integer, and take a box of side \(R\) lying in
\([-cB,cB]^6\) for fixed \(c\). Suppose
\(R/M\ge C\sqrt B\) for a sufficiently large constant, depending only
on \(c,L\) and the chosen basis. Within any prescribed residue class
modulo \(M\) there is a nonzero \(Y\in\mathcal A\) in the box satisfying
the stated avoidance for every \(p\nmid 3nM\).

For a fixed cutoff \(D_0\), CRT at the primes up to \(D_0\) gives
\(\gg (R/M)^6\) points for large \(B\), with a lower-bound constant
independent of the cutoff. This follows by counting each residue class
of the fixed additional modulus separately and using the positive
product \(\prod_p(1-p^{-2})^6\). A kernel of reduction to a residue
field of degree \(j\ge2\) consists of elements with absolute norm
divisible by \(p^j\), by taking the determinant of multiplication
modulo \(p\) (its nullity is at least \(j\)). A nonzero element of
this kernel thus has length \(\gg p^{j/6}\). Distinct points in our
residue class lying in the kernel have distance \(\gg M p^{j/6}\),
by dividing their difference by \(M\). Packing boxes bounds their
number by \(O(1+(R/M)^6p^{-j})\). For nonzero points only
\(p\ll B^3\) need be considered. Summing gives a loss of
\(O(B^3+(R/M)^6/D_0)\), apart from the origin. Choose \(D_0\) and then
\(C\) sufficiently large. This proves the estimate.

## 3. Choosing the rational parameter

We require a single \(t\) admitting local choices of \(l\) in (1).
When \(v_3(n)\ne1\), take
\[
                   t=-3/(n q^2),\qquad q=6^4.
\]
Then at \(l=0\),
\[
                 z_0=(1+8T)/(4t(1-T))
\]
is divisible by \(9\) at 3 and by \(p\) at 2 and at all \(p\mid n\)
other than 3. This follows directly from the negative valuations of
\(T\) there. For \(p>3\) where \(t\) is a unit, \(T\equiv1\bmod p\)
implies that \(-3\) is a square since \(T=-27/(n^2q^6)\).

Suppose now \(n=3a\), \(3\nmid a\). We construct
\[
                     t=1/(aV_0),\qquad V_0=-Z_0/K
\]
with \(V_0\equiv1\bmod3\). Set \(A=a^2\).
First choose a large positive \(K\equiv-1\bmod A\),
\(K\equiv1\bmod3\), prime to \(2,5,7\), with all prime factors
splitting completely in \(L\). Indeed use the sieve with fixed
congruences and an expanding box away from zero, taking the absolute
field norm of the chosen element. For \(p^e\parallel A\) take its
residue in \(I\) with \(Q\equiv-1\bmod p^e\), so its field norm in
\(L\) is \(Q^3\equiv-1\). Such a residue exists by the finite
field norm (or the product in the split case) and lifting in one
coordinate with nonzero derivative. This works at 2 as well.
At \(2,3,5,7\) outside \(A\) use residue one. The real norm form
is nonzero on a sufficiently small closed box around the vector one,
ensuring arbitrarily large norms after dilation.

For \(v\equiv1\bmod3\) define
\[
\begin{aligned}
 w&=(v^3+3v^2-1)/3-(K+1)/A,\qquad r=v(v+1),\\
 Z_0&=K(2v+1)-A(r^2-rw+w^2),\\
 C_0&=A[(Z_0+K(v+1))r-Kw]-2K^2,\\
 C_1&=A[Kr+(Z_0+Kv)w]-K^2 .
\end{aligned}
\]
These integers satisfy
\[
              Q(C_0+\omega C_1)=-A Z_0^3-3K^3=K^3(AV_0^3-3).
\]
This is the specialization **form** in Choice of the earlier
[cube plus norm identity](Dec29CubeNorm.md). For an inert prime
\(p>3\) dividing this norm we must have \(p\nmid AK\) and
\(C_0=C_1=0\bmod p\). With \(s=Z_0/K\bmod p\), this forces
\[
 A s^3=-3,\quad 3(2v+1)=(3-K)s,\quad
 (K^2-18K-27)^3+2187A^2=0\pmod p.
\]
The last two relations follow by **constraint** in Choice. In detail
put \(q'=(s+v)^2+(s+v)+1\). Multiplying out gives
\(Arq'=K(2s+2v+1)\) and \(A(2v+1-s)q'=3K\),
hence \(q'=3s^2\). Substituting back gives the linear relation
and \((K^2-18K-27)s^2=-27\).
There are finitely many possible primes since \(K\) is large,
and at each at most one bad residue of \(v\) since cubing is
bijective. Avoid them by CRT. At \(p\mid K\) and also at 7 when
\(7\nmid A\), avoid \(Z_0=0\bmod p\), possible by its degree six
and leading coefficient \(-A/9\). The two sets of restrictions
are disjoint.

At 3 one has \(w\equiv-1\), \(r\equiv2\), so \(V_0\equiv1\bmod3\).
If \(a\) is odd, then \(r\equiv0\), \(w\equiv1\bmod2\), giving
\(2\mid Z_0\). Thus \(aV_0\) is even in all cases.
Now \(z_0\equiv a\bmod3\). At \(p\ne3\) with \(v_p(t)<0\)
we have \(z_0\equiv0\bmod p\), including at every \(p\mid a\)
and at 2. Indeed with \(e=-v_p(t)\ge\max(1,v_p(a))\) one has
\(v_p(T)\le-2e\). At 2 the denominator 4 is offset by the
factor 8 or the valuation of \(1-T\).
For \(p>3\) where \(t\) is a unit, \(T\equiv1\bmod p\) now implies
\(p\) splits in \(E\), by the avoidance just proved.
Any \(p\) with \(v_p(t)>0\) divides \(K\) and splits completely in \(L\).

## 4. Local input for (1)

For each prime \(p\) we choose \(l_p\in\mathbf Q_p\), making \(z=Z/\Delta\)
integral, together with \(x,y\in\mathbf Z_p\) such that
\[
        x^3+y^3=n-z^3\ne0,\qquad (x+\omega y)/(1-\omega)\in N L_p^\times,
        \qquad L_p=L\otimes\mathbf Q_p.                               \tag{2}
\]
The local norm is to \(E_p=E\otimes\mathbf Q_p\). We may perturb \(l_p\)
before choosing \(x,y\), keeping all specified open conditions and avoiding
the finitely many zeros of \(HQ(W)\).

### Away from 3

Start with \(l_p=0\). When \(v_p(t)<0\) this yields \(p\mid z_0\).
For \(v_p(t)>0\), we know \(p>7\) splits completely in \(L\).
Use \(R=tu\) in the expression
\[
 Z=27(1+8T)+[u^3+3nt(5+2T)u]^2/[n^2(1+T)^2].
\]
The equation \(Z=0\) reduces to \(u^6=-27n^2\), with a simple
root given by the product of a square root of \(-3\) and a cube
root of \(n\). Lift by Hensel.

In the remaining cases \(p>3\) and \(t\) is a unit.
If \(T\equiv1\bmod p\) then \(p\) splits in \(E\). Use the
specialization **split** in Pencil,
\[
             Z(1,l)=(l^2+3)(4l^2+3)(4l^2+27).
\]
The roots are simple for split \(p>3\) since \(p\ge7\) and
the three values of \(l^2\) are distinct. Thus \(Z=0\) lifts again.
If \(T\not\equiv1\bmod p\) then every integral \(l_p\) gives integral \(z\).
At \(p=7\) in this last case use
\[
\begin{array}{c|ccccc}
 T\bmod 7&2&3&4&5&6\\\hline
 l_p\bmod 7 &0&2&0&1&0\\
 t^3(n-z^3)\bmod 7 &1&2&5&6&6
\end{array}
\]
The table covers the needed cases since \(t\) is a unit at 7
when \(7\nmid n\). In the case \(T\equiv1\bmod 7\) we chose \(z\equiv0\).

If \(p\mid n\), then \(p\mid z\) and we take \(x=1\), lifting
\(y\equiv-1\). This gives a ratio in (2) congruent to one modulo
\(p\), hence a cube. Otherwise represent \(n-z^3\) as two cubes
modulo \(p\) using the table at 7 and
[the two-cubes lemma](Dec26MAHallSum.lean) elsewhere. For residue
zero use \(1,-1\). Lift at a nonzero coordinate.
If \(n\) is a cube modulo \(p\), the extension over each component
of \(E_p\) splits and there is no norm restriction. If not, then
\(p\equiv1\bmod3\) and \(n-z^3\) is a unit. Thus \(x+\omega y\)
is a unit in each component, and so is the ratio in (2).
Each unit of \(\mathbf Q_p\) is \(n^i\) times a cube, and
\(n=N\theta\).

Outside a fixed finite set, we can arrange in addition that \(l_p\)
is integral, \(HQ(W)\) is a unit, and all norm preimages needed for
units can be chosen in \((\mathcal A\otimes\mathbf Z_p)^\times\).
Indeed take \(p>18\) with \(3n,t,T,1\pm T\) units and avoid the
at most eighteen roots modulo \(p\). The split case uses the product
decomposition of the integral ring, and in the nonsplit case the
preimages just given are units.

### At 3

Take \(l_3\) close to zero. Write \(O=I\otimes\mathbf Z_3\).
Every element of \(1+9O\) is a cube, since
\((1+3s)^3=1+9(s+3s^2+3s^3)\) and the last parenthesis can be
lifted to any prescribed value. In particular a rational unit
congruent to \(\pm1\bmod9\) is a cube.

All elements of \(\mathbf Q_3^\times\) are local norms here, as is
\(J\) since \(J^2=-3\). To check this, divide \(n\) by a cube so
that the defining radicand has valuation \(0,1,2\).
For valuation 2 we may square it and divide by 27 to get valuation 1
with the same extension. In valuation 1 write \(u^3=3d\), \(d\) a unit.
The norms \(N(1+s u)=1+3ds^3\), \(s=0,\pm1\), together with signs
supply all unit classes modulo 9. Now \(Nu\) has valuation one.
For a unit radicand \(d=u^3\), the cube case splits. Otherwise signs
and powers of \(d\) supply all unit classes, and \(N(u-s)=d-s^3\)
has valuation one for \(s=\pm1\) congruent to \(d\bmod3\).
In this unit-radicand case \(1+3O\) also consists of norms.
Modulo 9 we may first divide out a rational unit, then use
\(N(1+sJu)=1-3ds^3J\) with \(s=0,\pm1\).

* For \(n\equiv\pm1\bmod9\) we have \(9\mid z\). Use \(y=0\)
  and a cube root of \(n-z^3\) for \(x\). The extension splits.
* For \(n\equiv\pm2\bmod9\) we have \(9\mid z\), and when
  \(n=3a\), \(3\nmid a\), we have \(z\equiv a\bmod3\).
  In either case \((n-z^3)/2\equiv\pm1\bmod9\). Take \(x=y\)
  a cube root. The required ratio is \(-x/J\).
* For \(n=9a\), \(3\nmid a\), take \(x=\pm1\) congruent to
  \(a\bmod3\). Choose \(y^3=n-z^3-x^3\), possible as \(9\mid z\).
  Then \(x+y=3x b\) for a unit \(b\) and
  \[
      b(1-3b+3b^2)=(n-z^3)/(9x^3).
  \]
  It follows that \(b\equiv1\bmod3\) and \(b\equiv a/x^3\equiv a^4\bmod9\).
  The ratio in (2) is \(x(1-3b/2+Jb/2)\). After removing the rational
  factor \(x(1-3b/2)\) this is \(1+Jb/(2-3b)\equiv1-Ja^4\bmod9\).
  For \(u=\theta^2/3\), \(u^3=3a^2\), one has
  \(N(1-u^2/J)=1-Ja^4\), as required.
* For \(27\mid n\) take \(x=1\), \(y^3=n-z^3-1\).
  Then \(9\mid x+y\) because \(Q(x+\omega y)\) has 3-adic valuation one.
  Thus the ratio in (2) is in \(1+3O\), sufficient when \(v_3(n)=3\).
  For \(v_3(n)\ge4\) we have \(27\mid x+y\), so the ratio is in \(1+9O\).

This proves (2). In particular for each prime there is a preimage
\(Y_p\in L_p^\times\) satisfying
\[
          -(1-\omega)(NY_p) W(l_p)=x+\omega y .
\]
With \(\eta=(1-\omega)NY_p\), the corresponding \(h\) in (1) equals
\(x+y\).

## 5. Balancing the scale

Fix a finite set \(S\) containing \(2,3\), all primes up to 18, the
prime divisors of \(n\), and all primes where \(t,T,1\pm T\) fail
to be units. Choose \(p_0\notin S\) such that \(Q(W)\) has a simple
root modulo \(p_0\), avoiding the discriminant of \(HQ(W)\).
This is possible by the elementary prime-divisor theorem for a
nonconstant integral polynomial, applied after clearing denominators.
Indeed after shifting to nonzero constant term \(c\), the values
at \(c M j\) divided by \(c\) are integers congruent to 1 modulo
\(M\) and unbounded as \(j\) grows. Taking \(M\) divisible by any
given finite set gives a prime outside it.

The prime \(p_0\) splits in \(E\), since at an inert prime a zero of
\(Q(W)\) forces both coordinates of \(W\) to vanish, giving a repeated
zero. It also splits completely in \(L\) by \(Z^3=n\Delta^3\bmod p_0\).
Choose a generator \(\pi\in I\) of the prime above \(p_0\) where \(W\)
vanishes at the chosen root, using the Euclidean property of \(I\).
Lift the root to \(r_0\in\mathbf Z_{p_0}\) with \(W(r_0)=0\)
in that component. The other component and \(H(r_0)\) are units.

Take \(k\) a positive multiple of six with
\[
      B=|\pi|^{k/3}=p_0^{k/6}\asymp m^4,\qquad B\ge C_0m^4,
\]
for a sufficiently large fixed constant \(C_0\), using the least
such multiple. Set
\[
                   \eta=(1-\omega)NY/\pi^k.
\]
We will choose \(Y\) with denominators supported on \(S\). For each
\(p\in S\) and each \(p\mid m\) other than \(p_0\), target
\(Y=\pi^{k/3}Y_p,\ l=l_p\) from section 4. The resulting \(z,X,h\)
are integral locally and \(h=F(X)\). Writing \(e_p=v_p(m)\), it
suffices to approximate these targets in all coefficients to
precision \(p^{e_p+c_p}\) for fixed nonnegative integers \(c_p\)
to retain integrality and \(h\equiv F(X)\bmod p^{e_p}\).
Indeed the maps in (1) are rational functions with nonvanishing
denominators at the specified inputs. For fixed \(p\) one may clear
fixed denominators and use the difference of two products, taking
\(Y/\pi^{k/3}\) as input so the constants are independent of \(k\).
Outside \(S\) all inputs are integral and the denominators are units,
so \(c_p=0\) suffices there. In particular at \(p\mid m\) outside
\(S\cup\{p_0\}\), \(Y\) is required to be a unit.

At \(p_0\), impose
\[
               l\equiv r_0+p_0^k\pmod {p_0^{k+e_{p_0}+1}} .
\]
Then \(W(l)/\pi^k\) is a unit in both components, and its value
modulo \(p_0^{e_{p_0}+1}\) is fixed. Choose the residue of \(Y\)
to this latter precision to be a unit with
\[
      -(NY)\,W(l)/\pi^k\equiv 1\pmod {p_0^{e_{p_0}+1}}.
\]
The norm is surjective on units in the split algebra.
Consequently \(X\equiv1-\omega\bmod p_0^{e_{p_0}}\)
and \(v_{p_0}(h)=k\ge e_{p_0}\).

To satisfy the real condition choose \(Y_\infty\in L\otimes\mathbf R\)
with \(\Delta(1-\omega)NY_\infty=\xi\). Under the three embeddings
extending the fixed embedding of \(E\) this norm is a product of
three complex numbers. Target \(Y=\pi^{k/3}Y_\infty\) with error
\(O(B/m)\) in each coefficient. Clear a fixed positive denominator
\(d\) supported on \(S\) to make the finite targets for \(dY\) integral.
The congruences on \(dY\) are then one residue class modulo \(M_0m\)
for a fixed \(M_0\) supported on \(S\cup\{p_0\}\). The box for
\(dY\) can be taken of side \(c' B/m\) with small fixed \(c'>0\).
Its coordinates are \(O(B)\). Its side divided by \(M_0m\) is at
least \((c'/M_0)\sqrt{C_0}\sqrt B\). Apply section 2 with \(C_0\)
sufficiently large. This gives a nonzero \(Y\) meeting all targets,
with every prime divisor of the field norm of \(dY\) outside
\(S\cup\{p_0\}\) split completely in \(L\). We also have
\(\Delta\eta=\xi+O(1/m)\), bounded away from zero for small enough
\(c'\).

## 6. Integrality and height

For each remaining prime \(p\notin S\cup\{p_0\}\) where
\(j=v_p(Q(NY))>0\), impose \(l\) congruent to a root of \(H\)
modulo \(p^j\). Such a root exists by section 1 and the sieve.
These primes are disjoint from the primes of \(m\).
This ensures integrality of \(h\) at them. Their combined
modulus divides the nonzero field norm of \(dY\), hence is
\(O(B^6)\).

After clearing a fixed denominator supported on \(S\) for \(l\),
all the restrictions on \(l\) combine by CRT into one progression
of step \(O(mp_0^k B^6)=O(m B^{12})\). Choose a positive member
\(l\asymp m B^{12}\). At every prime not yet considered, (1)
is integral automatically. Thus \(x,y,z,h\) are integers with
the stated congruence. Also \(X/(1-\omega)\) is a global relative
norm by section 1 and \(3\mid k\).

The leading terms in section 1 give
\[
 |z|\asymp l^6\asymp m^6 B^{72}\asymp m^{294},\qquad
 W/Z=1+O(l^{-2}),\qquad H/Z=1+O(l^{-2}).
\]
Substitution in (1) finishes the proof.
