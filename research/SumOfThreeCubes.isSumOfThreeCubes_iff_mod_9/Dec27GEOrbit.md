# Unbounded fixed pair sums with a prescribed set of exact local lifts

Suppose \(n\in\mathbb Z,\ |n|>1,\ n\not\equiv\pm4\bmod9\).
For every positive integer \(M\), set \(P=6|n|(n^2-1)M\).
There exist a single integer \(a\ge4\) and a single sign \(e\in\{-1,1\}\)
such that for every integer \(H\) we can find integers \(u,p,Z,D\) satisfying
\[
\begin{gathered}
 |p|>H,\quad |u|>Hp^2,\quad up<0,\quad \gcd(u,p)=1,\\
 B=a^3+1,\quad n=u^3+Bp^3-3upZ,\quad x=u+ap,\\
 D=p^2-4u(au+a^2p+Z)>0,\quad
 3pD=4n-4x^3-p^3,\\
 p\equiv e,\quad u\equiv n-Be\pmod{q^4}\quad(q\ \text{prime},\ q\mid P).
\end{gathered}
\]
With the **same** \(x,p\), the equations
\[
                 y+z=p,\qquad x^3+y^3+z^3=n                       \tag{1}
\]
have a solution over \(\mathbb R\) and over \(\mathbb Z_q\) for every
prime \(q\mid Pu\). In particular, for every positive \(m\) supported
on those primes there is an integer \(y\) with
\(x^3+y^3+(p-y)^3\equiv n\bmod m\).
For the same \(x,p\), (1) has a solution over \(\mathbb Z\) if and only if
\(D\) is an integer square.

[Lean proof of the theorem](Dec27GEOrbit.lean), under the name
ThreeCubesResearch.GURec.State.Shift.Orbit.supply.
The order of quantifiers is important. The slope and the integer row
may depend on \(M\). No assertion has been proved for all primes on a
single row, nor that any of these \(D\) are integer squares.

## Choosing the slope

After simultaneous negation as necessary, let \(n>1\). Choose \(e\)
so that \(N=en\) is \(0,2,6\) or \(8\bmod9\).
The residues of \(u,p\) in the theorem are chosen to give
\[
  3D\equiv V(N,a):=4N-1-4(N-1+a-a^3)^3\bmod q^4 .
\]
For each \(q\mid P\) we choose \(a\bmod q^4\) so that \(q\nmid B\)
and every \(D\) satisfying this congruence is a \(q\)-adic square.
At \(q=3\) we also require \(3\mid a\).

* At two take \(a=0\). Then \(V\equiv3\bmod8\), giving \(D\equiv1\bmod8\).
  A root \(1+4t\) results from lifting \(t+2t^2=(D-1)/8\).
* At three enumerate \(N\bmod81\). Among multiples of three in
  \([0,26]\) there is an \(a\) with \(V\equiv3\bmod9\) or
  \(V\equiv27\bmod81\). Thus \(D\) or \(D/9\) is a square unit.
* At seven enumerate \(N\bmod343\). Choose \(a\) with \(7\nmid B\) and
  \(V\bmod7\in\{3,5,6\}\) or \(V\bmod343\in\{147,245,294\}\).
  Thus \(D\) or \(D/49\) is a square unit.
* At the other primes find \(a,t\in\mathbb F_q\) with
  \[
   4(N-1+a-a^3)^3+3t^2=4N-1,\qquad t\ne0,\qquad a^3+1\ne0.         \tag{2}
  \]
  Simple Hensel lifting applies to \(t^2\equiv D\bmod q\).

The checks at three and seven are in [OrbitWild](Dec27GEOrbitWild.lean).
For \(5\le q<173,\ q\ne7\), [OrbitFinite](Dec27GEOrbitFinite.lean)
contains complete tables of witnesses of (2), decoded and verified in
the Lean kernel. When \(4N=1\) take \(a=0,\ t=3N\). The following
elementary count treats every remaining case.

## The two finite field counts

Let \(q\ge173\), and count points
\(h_c=\#\{(x,t)\in\mathbb F_q^2:4x^3+3t^2=c\}\).
Then \(\sum_c h_c=q^2\), and
\(\sum_c h_c^2\le q^2(q-1)+3q^2\). Indeed for given \(x,x'\)
there are \(q-1\) choices of \((t-t',t+t')\) at equal levels
if \(x^3\ne x'^3\), and \(2q-1\) otherwise. This gives
\(\sum_c (h_c-q)^2\le2q^2\).
The bijection \((x,t)\mapsto(r^2x,r^3t)\) for \(r\ne0\) gives
\(h_{r^6c}=h_c\). When \(c\ne0\) each \(r^6 c\) occurs at most
six times, so
\[
       (q-1)(h_c-q)^2\le12q^2,\qquad 3h_c>2q+33 .
\]
[Second moment](Dec27GEOrbitMoment.lean)
and [amplification](Dec27GEOrbitScale.lean)

Let \(g(a)=L+a-a^3\) and \(f_x=\#\{a:g(a)=x\}\). Then
\(\sum_x f_x^2\le2q+1\), since off-diagonal collisions lie on
\(a^2+ab+b^2=1\). There are at most \(q+1\) points on this conic by
taking the lines through \((1,0)\), including its tangent.
If \(f_x=2\), one root is repeated, since the third root is
the negative sum of the other two. Hence \(27(x-L)^2=4\). We have
\[
    3\,1_{f_x>0}\ge4f_x-f_x^2-1_{27(x-L)^2=4}.
\]
Summing gives \(3|\operatorname{im}g|\ge2q-3\). After excluding the
at most three inputs where \(a^3+1=0\), the remaining image \(I\)
has \(3|I|\ge2q-12\). If no point counted by \(h_c\) has
\(x\in I,\ t\ne0\), then \(h_c\le2(q-|I|)+3\), a contradiction.
Taking \(L=N-1,\ c=4N-1\) proves (2).
[Conic bound](Dec27GEOrbitConic.lean)
and [image count](Dec27GEOrbitImage.lean)

Combine the classes modulo \(q^4\) by CRT and choose
\(a>3|w|+4\), \(w=e(n^2-1)\).
[Square lifting](Dec27GEOrbitSquare.lean)
and [simultaneous choice](Dec27GEOrbitCRT.lean)

## Returning to an integral reference state

Use the [reciprocal state](Dec26GURecState.lean)
\((A_i,B_i,X_i,X_{i+1},l_i)\) satisfying
\[
 l_iX_i X_{i+1}=B_i X_i^3+X_{i+1}^3+A_i B_i,\qquad
 X_i X_{i+2}=X_{i+1}^3+A_i B_i,\qquad
 (A_{i+1},B_{i+1})=(A_iB_i,A_iB_i^2).
\]
Take \(A_0=n^2,\ B_0=Bn^3\). A valid reference state has entries
\[
                 (X_0,X_1,l_0)=(-1,-w,Bn^3e-w^2).
\]
Let \(K\) be the part of \(P^4\) coprime to \(n\), \(L=n^4\), and
\(R=K|w|\). We have \(\gcd(R,A_0B_0)=1\) by construction. In the
finite ring modulo \(R\) the state map is reversible on valid states
with unit coefficients. Modulo \(L\), by contrast, the product
\(A_iB_i\) vanishes and the pair of units moves backward by
\[
                       (r,s)\longmapsto(r^3/s,r).
\]
This is also a permutation. Thus there are arbitrarily large multiples
\(j\) of three giving both a forward return of the reference state
modulo \(R\) and a backward return of \((-1,-w)\) modulo \(L\).
[Period proof](Dec27GEOrbitPeriod.lean)

Now construct a new integer trajectory, with terminal
\((X_j,X_{j+1})=(-1,-w)\). Since \(w\mid1-A_0\) and
\(A_j\equiv A_0\bmod R\), the preceding state can be taken with
\[
           X_{j-1}=(1-A_j)/w,\quad X_j=-1,\quad
           l_{j-1}=w-B_{j-1}X_{j-1}^2 .
\]
This has \(|X_{j-1}|>A_{j-1}+1\) since \(B_{j-1}>3|w|+2\).
The [integer pullback](Dec26GURecRows.lean) now applies to \(j-1\)
steps. We obtain arbitrarily large \(|X_0|\ge|X_1|\), with both
coordinates coprime to \(A_0B_0\) and to one another. At every
earlier step the sign of \(X_i\) is the product of the signs
of the next two entries, because \(|X_{i+1}|>A_iB_i+1\).
This gives \(X_0<0\) as \(3\mid j\).
[Terminal construction](Dec27GEOrbitTerminal.lean)
and [sign proof](Dec27GEShiftSigns.lean)

The integer trajectory has \(X_0\equiv-1,\ X_1\equiv-w\bmod L\)
by the backward permutation. At the terminal state the coefficient
congruences modulo \(R\), together with \(X_j X_{j+1}=w\), give
\(l_j\equiv Bn^3e-w^2\bmod K\). Reversibility and the return of the
reference state give agreement with it at all five initial entries
modulo \(K\). The extra factor \(|w|\) in \(R\) allows cancellation
even at primes dividing \(w\).
[Recovery](Dec27GEOrbitReach.lean)

## From the trajectory to the pair sum

Write \(v=-X_0>0,\ w'=-X_1\). Then the integers
\[
            p=\frac{n^2-v^3}{w'},\qquad u=\frac{n-Bp^3}{v}
\]
satisfy \(Bn^3p=X_1^2-l_0 X_0\).
Indeed \(w'\mid Bn^3(n^2-v^3)\) and
\((w')^3\equiv Bn^5\bmod v\). As \(\gcd(w',Bn^3v)=1\),
both divisions are exact. Since \(p\) is coprime to \(n\) and \(v\),
it is coprime to \(u\). From \(v^3\equiv n^2,\ uv\equiv n\bmod p\)
we get \(u^3\equiv n\bmod p\). This proves \(up\mid u^3+Bp^3-n\).
Modulo \(L\) the first division shows \(p\equiv e\), and modulo
\(K\) the same follows from \(Bn^3p=X_1^2-l_0 X_0\).
Thus \(p\equiv e,\ u\equiv n-Be\bmod q^4\) for each prime \(q\mid P\).
[Integer divisions](Dec27GEOrbitPair.lean)
and [fixed slope](Dec27GEOrbitFamily.lean)

At three we have \(3\mid a,\ en\not\equiv1\bmod3\), so \(u,p\)
are units modulo three. Cubing the residues gives
\(3\mid u^3+Bp^3-n\), hence the quotient
\(Z=(u^3+Bp^3-n)/(3up)\) is integral.
The definition of \(D\) gives \(3pD=4n-4x^3-p^3\) and the desired
congruence \(3D\equiv V(N,a)\bmod q^4\). This ensures local squareness
at every \(q\mid P\). At all additional primes dividing \(u\),
\(D\equiv p^2\) is a nonzero square and lifts immediately.
[Integral quotient and prescribed squares](Dec27GEOrbitMarks.lean)
and [additional primes and signs](Dec27GEOrbitRows.lean)

For \(v>n^2\), \(|w'|\le v\) gives \(|p|\ge v^2\) by integrality.
Then \(B\ge2\) gives \(|u|>vp^2\) and \(up<0\).
Taking \(v\) large gives the requested bounds and
\(|n|<|p|^3,\ |u|>(a+2)|p|\), implying \(D>0\).
[Growth and positivity](Dec27GEOrbitGap.lean)

Finally \(4(x^3+y^3+(p-y)^3-n)=3p((2y-p)^2-D)\).
A root \(d^2=D\) gives \(y=(p+d)/2\) and \(z=p-y\).
Over \(\mathbb Z\) and \(\mathbb Z_2\) the parity follows from
\(2\mid(p+d)^2\) and primality of two. This proves the assertion
over each ring in the theorem. Reducing the local solutions and
combining \(y\) by CRT proves the congruence statement.
[Square equivalence](Dec27GEOrbitExact.lean)
and [simultaneous congruence](Dec27GEOrbit.lean)

The Lean theorem and the auxiliary lemmas above use only
\(\mathrm{propext},\ \mathrm{Classical.choice},\ \mathrm{Quot.sound}\).

## How a global lift would have to split the shift

There is an additional restriction for the large anchored rows
constructed above. Work before the optional simultaneous negation,
write \(v=-X_0\), and assume \(a\ge4,\ v\ge a,\ |p|\ge v^2\).
If (1) has an integer solution, then for either \(w=y,z\) and
any \(q\ne0\) with \(u\mid wq\) we have
\[
                          3|p|\le v q^4 .
\]
In particular \(u\) cannot be a prime power up to sign.
Indeed \(u\mid yz\) and \(\gcd(u,y+z)=1\), so in the prime power
case one can take \(q=1\) at one of the two coordinates.
More generally the prime powers in \(|u|\) must split between
\(y,z\), with the product on **each** side at least
\((3|p|/v)^{1/4}\).

To see the estimate put \(wq=uk,\ P=|p|,\ U=|u|\). We have
\(Uv\ge a^3P^3,\ U\ge a^4P\), and
\[
   3Pyz=-U(U^2-3aUP+3a^2P^2-v),\qquad
   P w^2\le 2P(P^2-yz)\le U^3 .
\]
With \(r=q^2u+3p(k^2+aq^2)\), expanding the same identity gives
\[
        u^2 r=q^2\big(u(v-3a^2p^2)+3p^2 w\big).
\]
The squared parenthesis is bounded above by
\(18P^4(a^4U^2+w^2)\le36P^3U^3<vU^4\).
Thus \(0<vq^4-r^2\le vq^4\). This difference is divisible by
\(3p\) since \(u^2-v=3pZ\), proving the claim.
[Lean inequality](Dec27GEOrbitBranch.lean) and
[application to the anchored rows](Dec27GEOrbitSplit.lean).
