# A cubic approximation family and a single-square test on the conic

This note uses the [prime divisor theorem](Dec26Primitive.md),
the local calculations and the finite exception table of
[the sextic construction](Dec26Sextic.md). It is a paper argument.
Throughout \(P=n-u^3\) and \(F_n(u)=u^6-20nu^3-8n^2\).
The norm form is \(Q(X,Y)=X^2-XY+Y^2\).

## 1. All moduli with degrees three and two for some levels

**Theorem.** Let \(n\) be a noncube integer with \(v_2(n)=1\) or \(2\)
and, after choosing a sign, in one of the following classes.
\[
       n\equiv6,7,8\bmod9,\qquad\text{or}\qquad
       n=27k,\quad k\equiv4\bmod9 .
\]
For each \(M>0\), infinitely many signed integers \(m\) admit
\(X,Y,Z\in\mathbb Z[t]\) such that
\[
 n=Z^3+mQ(X,Y),\qquad X+Y\equiv m\bmod M,\qquad
 \deg X=\deg Y=3,\quad\deg Z=\deg(X+Y)=2 .
\]
Here the congruence holds coefficientwise. Scaling by an integer extends
this result to corresponding levels multiplied by cubes.

Use \(h=0,g=1,a=3T/2\) in the sextic construction. Thus \(m=Pw^2\),
\[
 \begin{split}
 4PZ&=-(3T^2+u^4+8nu),\\
 4P^2w(X+Y)&=F_n(u)-9u^2 T^2,\\
 Pw(X-Y)&=T(u-Z).
 \end{split}                                                       \tag{2}
\]
The identities are valid for arbitrary \(T\). The only denominators
are supported on \(2,P,w\) and the input denominators.
In particular the required sum equality at a local place is
\[
                 9u^2T^2=F_n(u)-4P^3w^3 .                          \tag{3}
\]

### Choosing the scale

Use the sign in the theorem and let \(s=3\) in the last case, \(s=1\)
otherwise. Choose \(w=F_n(c)^r/s\) with \(r>0,\ r\equiv1\bmod4\).
Take \(c\) odd, a unit at primes of \(n\), and zero modulo the odd primes
of \(M\) outside \(n\), except at \(3,5,7\) where we use the following
choices. If \(3\nmid n\), take \(3\mid c\). At 5 and 7 use \(c=1\)
modulo the prime if it divides \(n\). Otherwise choose from this table,
whose vector entries correspond to \(n\bmod p=1,\ldots,p-1\).

| \(p\) | \(s\) | \(c\bmod p\) | \(N=nw^3\bmod p\) |
|---|---|---|---|
| 5 | 1 | 1,0,0,0 | 2,4,1,2 |
| 5 | 3 | 0,0,1,0 | 4,2,1,1 |
| 7 | 1 | 1,3,0,3,0,0 | 1,2,4,4,2,1 |
| 7 | 3 | 0,0,1,0,1,3 | 1,2,4,4,2,1 |

These entries follow by direct substitution. Raising to \(r\) preserves
the cube of each unit modulo 5 and 7. Thus \(sw\) is prime to \(210nM\)
and is \(1\bmod3\). For \(n\equiv7\bmod9\) choose \(r\) also to make
\(N+2\equiv189\bmod243\). This is possible since \(F_n(c)\equiv4\bmod9\)
and its cube generates the order-27 group \(1\bmod9\) modulo 243,
as in §3 of the sextic construction. The desired ratio \(187/n\)
belongs to that group. CRT preserves \(r\equiv1\bmod4\).
Otherwise take \(r=1\).

One may also prescribe the real sign of \(w\). Choose \(c\) large for
positive \(w\). To change sign, multiply \(w\) by \(-q\) for a prime
\(q\equiv-1\bmod (420\cdot243)\) outside \(nMsw\), by Dirichlet's
theorem on arithmetic progressions. This preserves the displayed
local conditions. Modulo \(q\) the discriminant \(432 n^2\) of the
quadratic in \(u^3\) is a nonzero square, since \(q\equiv11\bmod12\).
Cubing is bijective there, so \(F_n\) has a simple unit root.
Consequently every prime of \(sw\) still has a simple unit root.

### Local data and patching

At places away from the numerator of \(w\), use the scaled level
\(N=nw^3\), scaled parameter \(U=uw\), scale one, and the correspondingly
scaled \(T\) (multiply it by \(w^2\)). Write \(P'=N-U^3\).
Use §4 of the sextic construction at two, where the even case is entirely
on this conic, with \(v_2(P')=v_2(n)\).

At three, when \(N\equiv6,8\bmod9\), put \(U=\epsilon+3v\) with
\(\epsilon=-1,1\), respectively. The polynomial
\[
                    (F_N(U)-4(P')^3)/9-U^2
\]
is integral over \(\mathbb Z_3\) with nonzero affine slope modulo 3.
Indeed its numerator before division at \(U=\epsilon\) vanishes modulo
nine, and the term \(U^6\) contributes slope \(2\epsilon^5\)
while \(-20NU^3\) contributes \(-20N\epsilon^2\), with no other slope.
The resulting slopes modulo 3 are \(1,1\), respectively.
Hence (3) holds locally with scaled \(T=1\) after lifting a root.
When \(N+2\equiv189\bmod243\), take \(U=3\).
The identity
\[
 F_N(U)-4(P')^3=-4N^2(N+2)+4N(3N-5)U^3+
                           (1-12N)U^6+4U^9
\]
gives \((F_N(3)-4(P')^3)/81\equiv1\bmod3\). Use a square root
as scaled \(T\). In these three cases \(P'\equiv1\bmod3\).
Finally when \(n=27k,\ k\equiv4\bmod9\), we have \(N\equiv4\bmod9\).
Use \(U=1\) and the conic calculation of §4 of the sextic construction.
The denominator at three is cleared by \(1/w\).

For every prescribed \(p\ge5\) outside \(sw\) use §5 of that construction
with \(U,P'\) units. The table above avoids all exceptions at 5, and
leaves at most \(N=4\bmod7\) at 7. The remaining exceptions have simple
zeros of \(F_N(U)-4(P')^3\) with \(U,P'\) units, as follows.

| \(p\) | \(N\bmod p\) | \(U\bmod p\) | derivative |
|---|---|---|---|
| 7 | 4 | 1 | 6 |
| 13 | 9 | 2 | 9 |
| 13 | 10 | 7 | 11 |

Lift these zeros with scaled \(T=0\).
At each prime dividing \(sw\), take \(u\) a unit with \(F_n(u)\)
arbitrarily small locally and \(T=0\). The residual \(P\) is a unit,
as \(F_n(u)\equiv -27n^2\bmod p\) if \(u^3\equiv n\bmod p\).
This gives integral coordinates in (2) and we may arrange
\((sw)^2\mid F_n(u)\) in the final CRT.

Take the prescribed primes to include those dividing \(210nMsw\).
The norm hypotheses of [the prime divisor theorem](Dec26Primitive.md)
are exactly as in §6 of the sextic construction, with \(L=-2\) for
\(v_2(n)=1\), or \(L=1\) for \(v_2(n)=2\). In the case \(s=3\),
\(u=3/(sw)\) locally at three. Then \(\theta-u=3(\pi+1-1/(sw))\)
where \(\pi=\theta/3-1\) and \(1-1/(sw)\) is divisible by three.
This retains the same square residue after division by \(\pi^4\).
The theorem therefore supplies infinitely many nonzero integer \(u\)
arbitrarily close to the chosen data and with every new prime divisor
of \(P\) split in the Eisenstein field. For each such new prime (3)
has a solution and (2) is integral by §7 of the sextic construction.
There is no condition at other new primes, including those dividing
\(u\), because \(T\) is a free parameter of (2). Approximate \(T\)
by CRT with denominators supported on the prescribed primes and those
of \(P\). Vary this approximation along a sufficiently divisible progression
to get integer coefficients in (2) and the coefficientwise congruence.
This proves the theorem.

For instance \(n=6,\ u=2,\ w=1,\ T=4t\) give
\[
 m=-2,\qquad Z=14+6t^2,\qquad
 X,Y=-37-18t^2\ \pm(6t^3+12t).
\]
Here \(X+Y-m=-36(t^2+2)\), a multiple of 36 with no integer zero.

For \(n\equiv6\bmod9\) one can in addition arrange
\(F_n(u)-4(Pw)^3>0\) at all sufficiently large \(u\) in the progression
of the prime divisor theorem. Indeed its \(u\) has eventual sign
\(-\operatorname{sgn}L\) from the quadratic norm in its first equation.
Choose \(w\) of this same sign. This does not give a rational square.

## 2. A sharp degree restriction at odd levels

The [integral constraint on conics](Dec26Line.md) already rules out
exact output at odd levels when the first conic coordinate is \(X+Y\).
The following version works with the congruence alone.

For \(n\) odd, (2) cannot even have integral \(X,Y,Z,m\)
with \(X+Y\equiv m\bmod2\).
Write \(v=v_2,\ k=v(u),\ j=v(P)\).
If \(k<0\), \(j=3k\) and the first equation in (2) requires
\(3(T/u^2)^2+1+8n/u^3\) divisible by \(2^{2-k}\).
This is impossible since it forces \(T/u^2\) a unit, making the left
side \(4\bmod8\). For \(k\ge0\) use
\[
 9u^2T^2=F_n(u)-4P^3w^3-4P^2w(X+Y-m).
\]
If \(k=0\), \(j\ge1,\ v(w)\ge-\lfloor j/2\rfloor\). The right side
is \(5\bmod8\). If \(k>0\), \(j=0,\ v(w)\ge0,\ v(F_n(u))=3\).
For \(w\) even locally the right side has odd valuation three.
For \(w\) a unit it has valuation two, forcing \(v(T)=1-k\le0\),
incompatible with integral \(Z\) in (2).

Together with [the degree-five exclusion](Dec26RSFive.md), this proves
that for odd \(n\) with \(v_3(n)=1\), degree six is the least possible
degree of \(X+Y\) for nonconstant polynomial lifts \(a,g,h\) with
\(P=n-u^3\) fixed, \(u,w\in\mathbb Q^\times\) fixed, and
\(X+Y\equiv m\bmod18\) at even one integral output. Indeed, if \(h=0\)
identically then \(g\) is constant, either 1 or satisfying
\(u^3=n(g+1)(g^2+1)\). The latter forces \(v_3(u)>0,\ v_3(P)=1\),
contrary to \(m\) a unit at three. The upper bound is the sextic theorem.
No optimality outside these polynomial lifts is claimed.

## 3. An exact test on the conic for even hard levels

Assume from now on that \(n\) is cubefree, \(v_3(n)=1\),
\(d=v_2(n)\in\{1,2\}\) and \(n_0=n/2^d\).
The following is an equivalence for the conic (2). It does not assert
that all integral three-cube triples lie on this chart.

**Proposition.** The conic (2) gives an integral solution
\(X+Y=m\) for some \(u,w\in\mathbb Q^\times,T\in\mathbb Q\)
if and only if there are nonzero integers \(u,t\) such that
\[
 \begin{gathered}
  2\mid u,\qquad v_2(t)=d,\qquad \gcd(ut,n_0)=1,\qquad
  P\mid t^2,\qquad 3u^2P\mid t^3+2P^2,\\
  \left(\frac{t}{\gcd(t,P)}\right)^2\mid F_n(u),
  \qquad F_n(u)-4t^3\ \text{is an integer square}.                 \tag{4}
 \end{gathered}
\]
To obtain the triple, write \(q^2=F_n(u)-4t^3,\ m=t^2/P\) and
\(H=mt+2P\). Then
\[
            Z=u+H/(3u^2),\qquad X-Y=-qH/(9u^3t),\qquad X+Y=m.    \tag{5}
\]

For necessity first set \(t=Pw,\ q=3uT\) in (2).
Use the [monic sextic argument](Dec26Line.md), with the parameter
called \(d\) there equal to our \(u\).
The equations (5) hold with rational parameters. Since
\[
        (3u^2Z-u^3-2n)^2=m^3(n-u^3),
\]
\(u\) solves a monic integer sextic and is integral. Now \(t^2=mP\)
and \(q^2=F_n(u)-4t^3\) force \(t,q\) integral as well.
In particular \(P\mid t^2\) and \(3u^2\mid H\).

We detail the valuation restrictions and their converse.
For a prime \(p\) write \(v=v_p,\ k=v(u),\ j=v(P),\ b=v(t)\).
Then \(2b\ge j\). Use also
\[
                    q^2=9u^6-36n u^3-4PH .                         \tag{6}
\]

* Let \(p\) be an odd prime of \(n\) and put \(N=v(n)\).
  If \(k>0\), \(j=N\). For \(N=1\) one gets \(v(H)=1\), impossible.
  For \(N=2\) and \(b=1\) the same holds. For \(N=2,\ b\ge2\)
  one gets \(v(H)=2\), so \(k=1,\ p\ne3\) and \(Z\) is a unit by (5).
  This contradicts \(p\mid m\) and \(n-Z^3=mQ(X,Y)\).
  Thus \(k=0,\ j=0,\ q^2\equiv u^6\bmod p\) if \(b>0\).
  Then \(H\) is a unit and \(X-Y\) is nonintegral. Therefore \(b=0\).
  Conversely these constraints suffice at \(p\ge5\).
  At \(p=3\), \(3\mid H\) forces \(t^3\equiv1\bmod3\), and
  \(q^2\equiv u^6-4t^3\equiv0\bmod3\). Hence \(9\mid qH\), as needed.
* For \(p\nmid 6n\), if \(j>0\), then \(k=0\) and
  \(q^2\equiv-27n^2\bmod p\). In particular \(p\equiv1\bmod3\).
  By (5), \(b>j\) would make \(X-Y\) nonintegral since \(v(H)=j\).
  Now \(b\le j\) suffices since \(v(H)\ge\min(3b-j,j)\ge b\).
  This is exactly the condition at \(p\) on \(t/\gcd(t,P)\)
  in (4), as \(F_n(u)\) is a unit.
  If \(j=0,\ b>0\), then \(H\) is a unit. Then \(3u^2\mid H\) gives \(k=0\).
  Thus \(v(q)\ge b\) is required and suffices, equivalently
  \(v(F_n(u))\ge2b\).
  If \(j=b=0\), then \(v(H)\ge2k\) suffices because (6) gives \(v(q)\ge k\).
* At two, if \(k=0\) then \(j=0\), \(F_n(u)\equiv1\bmod8\).
  For \(b=0\) this makes \(q^2\equiv5\bmod8\), impossible.
  For \(b>0\), \(q\) is odd and \(v(H)=1\), so \(X-Y\) has valuation
  \(1-b\), impossible as \(m\) is even. Thus \(k\ge1,\ j=d\).
  For \(d=1\) we have \(v(F_n(u))=5\) and consequently \(b=1\).
  Indeed \(b\ge2\) would give \(q^2\) odd valuation.
  Conversely for \(b=d=1\), (6) gives \(v(q)\ge k+2\) from
  \(v(H)\ge2k\), so \(X-Y\) is even like \(m\).
  For \(d=2\), \(b=1\) would give \(v(H)=1\).
  For \(b\ge2\), \(v(H)=3\), forcing \(k=1\). Then
  \(v(F_n(u))=6,\ v(q)=3\). The valuation of \(X-Y\) is \(3-b\),
  large enough for equal parity exactly when \(b=2\).
  This completes all conditions at two.

Thus (4) is necessary. Conversely taking \(w=t/P,\ T=q/(3u)\)
gives (2) with exact sum. The same valuation checks and \(3u^2\mid H\)
give (5) with integral \(Z\) and integral half sums.

### The two reciprocal divisibilities and what is left

Write \(w=A/B\) in lowest terms with \(B>0\). Then \(B^2\mid P\)
and \(A^2\mid F_n(u)\). At primes outside \(6n\) that divide \(u\),
the condition \(3u^2\mid H\) is equivalent locally to
\[
                         u^2\mid n A^3+2 B^3.                     \tag{7}
\]
Indeed \(B,P\) are units there and \(P\equiv n\bmod u^2\).
Thus a fixed rational \(w\) permits only finitely many \(u\)
at exact level. To see this also at two, \(A,B\) are odd by (4),
\(v_2(P)=d\), and \(B^3 H=P(PA^3+2B^3)\) gives
\(2v_2(u)\le d+v_2(n A^3+2B^3)\) whenever \(3v_2(u)>v_2(n A^3+2B^3)\).
The constant \(n A^3+2B^3\) is nonzero since \(v_3(n)=1\).
The theorem of §1 in this case arranges \(A^2\mid F_n(u)\), split
prime divisors of \(P\) outside \(6n\), and the local square and
divisibility requirements to any prescribed finite precision.
It does not force (7) at all new primes or a global square in (4).

In fact the reciprocal conditions alone preclude a nonconstant
polynomial construction with fixed \(n\) in the following sense.
Suppose \(u,A,B\in\mathbb Q[t]\) are nonzero, \(\gcd(A,B)=1\),
\(A^2\mid F_n(u),\ B^2\mid n-u^3,\ u^2\mid nA^3+2B^3\).
If \(u\) is nonconstant, \(F_n(X)(n-X^3)\) is squarefree as a
polynomial in \(X\). Differentiation then shows \(AB\mid u'\).
Also \(u\) is coprime to \(AB\), and differentiation of
\(nA^3+2B^3\) gives \(u\mid A'B-AB'\).
But \(\deg A+\deg B\le\deg u-1\), so \(A'B-AB'=0\).
Then \(A/B\) is constant, and coprimality makes both constant.
This contradicts \(u^2\mid nA^3+2B^3\) because the latter is nonzero.
This argument places no such restriction on individual integer values.
