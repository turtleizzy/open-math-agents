# Integral lines with simultaneous local interpolation

For a finite set of primes \(\mathcal S\), consider a *single* integral affine
line in three variables. Its level is the sum of the cubes of its three
coordinates. Write
\[
  E_0=\{2,3,7,13,19,37\},\qquad
  c_2=8,\quad c_3=27,\quad c_p=p\ (p\ne 2,3).
\]

**Theorem.** For every \(n\not\equiv4,5\bmod9\) and every \(\mathcal S\)
there are integral lines of the form below with the following properties,
after a possible overall sign.

* The last two coordinates are coprime at every integral parameter.
* At each \(p\in\mathcal S\setminus E_0\) the level polynomial permutes
  \(\mathbb Z/p^k\) for **every** \(k\ge0\).
* Prescribe arbitrary integers \(n_p\) at \(p\in\mathcal S\), with
  \(n_p\equiv n\bmod c_p\) required only for \(p\in E_0\). For any prescribed
  exponents \(k_p\ge0\), arbitrarily large integral parameters on this same
  line give level congruent to \(n_p\bmod p^{k_p}\) for every \(p\in\mathcal S\).
* The parameters \(a,b\) specifying the direction can both be arbitrarily
  large and positive. For each such pair obtained here, \(M\) can still be
  arbitrarily large and positive.

The converse for all finite sets follows by taking the prime \(3\).
In Lean, [family_iff](Dec30QCLineTheorem.lean) uses a common sign on the
target. Negating all coordinates negates the level. The sign and one of two
orientations may be fixed as a function of \(n\) before choosing the finite
set. The line may depend on the set. This gives no equality over the integers.

## Equations and exact recovery

Take \(M,N,R,S\in\mathbb Z\) with \(N\ne0,\ R^2-RS+S^2=N^3\) and
\(\gcd(N,3MS)=1\). Use
\[
 A=R-S-3M^3,\quad B=S-3M^3,\quad K=R-2S,\quad
 D=N^3-9M^3(R-S),\quad P=N^3-9M^3S.
\]
The two equations defining the line are
\[
 (R-S)y+Sz=1+3M^3(y+z),\qquad
 -Sy+Rz=1+3MNx+6M^3(y+z).                                      \tag{1}
\]
There is an integral point exactly when \(\gcd(A,B)=1\). Indeed (1) becomes
\(Ay+Bz=1,\ -(R+3M^3)y+Az=3MNx\), with determinant \(D\).
The norm equation implies \(\gcd(D,3MN)=1\), so one can adjust a Bézout
solution by a multiple of \((-B,A)\) to meet the second equation. From
any one integral solution all others are
\[
 (x,y,z)(j)=(x,y,z)(0)+j(D,-3MN B,3MN A).
\]
Even after reduction into any commutative ring the same parameter covers
every solution of the reduced equations, by the same Bézout relation.

For a fixed \(n\), there is an integral point of level \(n\) on (1) if
and only if there are integers \(L,e\) with
\[
      Pe=2R-S+3MKL,\qquad N^3n=L^3+e(1+3ML).                     \tag{2}
\]
In the forward direction \(e=y+z,\ L=Nx+3M^2 e\). In reverse there is no
extra divisibility condition. Indeed for \(Z=3M(R-S)L+2R-S\) one gets
\(Z^3\equiv -3S^2P N^3 n\equiv0\bmod N^3\), and
\(Z=3MS(L-3M^2e)+N^3e\). Thus \(x=(L-3M^2e)/N\) is integral.
Also \(K\mid P(1-Be)\) by the first equation in (2) and
\(P-B(2R-S)=K(6M^3+R-S)\).
Since \(3S=Pe-K(2+3ML)\), one likewise has \(K\mid 3S(1-Be)\).
Use \(\gcd(P,3S)=1\) and \(K\ne0\) to take \(y=(1-Be)/K,\ z=e-y\).
The norm equation and coprimality at three give \(K\ne0\).
A useful necessary identity for \(W=1+3ML\) is
\[
             W^3-9MNxW=1+27(MN)^3n.                             \tag{3}
\]

Write \(f(j)\) for the level. Its cubic coefficient is \(P^3\).
Along the line \(L_j=L_0+NPj,\ e_j=e_0+3MNKj\). Subtraction in (2) gives
\[
 N^2(f(j)-f(i))=(j-i)\big[-3M(R+S)+
 P(L_j^2+L_iL_j+L_i^2+3M(e_j+e_i))\big].                      \tag{4}
\]
Consequently \(p\mid P,\ p\nmid 3M(R+S)\) suffices for injectivity, and
hence bijectivity, modulo every power of \(p\).

## Choosing directions

Let \(\omega^2+\omega+1=0\) and \(T=a+b\omega,\ N=T\bar T\).
Take \(R+S\omega=\chi T^3\) with \(\chi=1\) or \(\omega^2\). We prescribe
\(a,b,M\bmod c_p\) so that \(NK\ne0\bmod p\) everywhere in the finite set.
Include \(3\) in the set.

For \(p\notin E_0\) arrange \(P=0,\ 3M(R+S)\ne0\bmod p\).
If \(p\equiv2\bmod3\), use \(T=2+\omega\) for \(\chi=1\), and \(T=1\)
for \(\chi=\omega^2\). Cubing is bijective and \(9S\ne0\), so take
\(M=N/\sqrt[3]{9S}\). For \(p=31\), use \((a,b,M)=(1,2,17),(1,4,11)\)
respectively.

For the remaining split primes take \(w^2+w+1=0\) in the field,
\(J=w-w^2,\ \epsilon=\chi(w),\ \epsilon'=\chi(w^2)\). Choose the two
values of \(T\) at \(w,w^2\) to be \(t,1\). Then \(N=t\), and
\(U=R+wS=\epsilon t^3,\ V=R+w^2S=\epsilon'\). The finite-field lemma
below supplies nonzero \(t,d\) with
\[
    x=-\epsilon t^3/\epsilon',\qquad
    x+1=-Jd^3/(9\epsilon'),\qquad x^2+x+1\ne0.
\]
Now \(9S=d^3\) and \(K(R+S)=U^2-UV+V^2=V^2(x^2+x+1)\). Take \(M=N/d\).

**Finite-field lemma.** Let \(p\ge43,\ p-1=3m\). Any two prescribed
nonzero cubic cosets occur as \(x,x+1\) with \(x^2+x+1\ne0\). To see
this, let \(u,v\) be the desired \(m\)-th powers, with \(u^3=v^3=1\).
If there were no such pair, then
\[
 G=(X+1)(X^2+X+1)
    ((X+1)^{2m}+v(X+1)^m+v^2)(X^{2m}+uX^m+u^2)
\]
would vanish on every nonzero element. Since \(X^p-X\mid XG\) and
\(\deg G\le4m+3\), the coefficients of \(G\) in positions
\(m+4,m+5,m+6\) vanish. Dividing them by \(u\), they read
\(f_{j+3}+2f_{j+2}+2f_{j+1}+f_j\) for \(j=1,2,3\), where
\[
 f_i=\binom{2m}i+v\binom mi+u\binom{2m}{m+i}.
\]
Call the three summands \(a_i,b_i,c_i\). Since \(3m=-1\) in the field,
\[
 3(i+1)a_{i+1}=-(3i+2)a_i,\quad
 3(i+1)b_{i+1}=-(3i+1)b_i,\quad
 (3i+2)c_{i+1}=-(3i+1)c_i.
\]
The three vanishings and these recurrences give \(82880a_0=0\)
by an [explicit integral linear combination](Dec30QCLineMoment.lean).
But \(a_0=1,\ 82880=2^6\cdot5\cdot7\cdot37\).

At the six exceptional primes take \(T=1\bmod c_p\).
After sign choice, use \(\chi=1\) for \(n\equiv1,3\bmod9\)
and \(\chi=\omega^2\) for \(n\equiv0,7\bmod9\).
For the first orientation choose \(L=t,\ e=2+3Mt,\ y=1+3M^3e\).
For the second choose \(x=t,\ e=3Mt-1,\ z=-1-3M^3e\).
The [small tables](Dec30QCLineTable.lean) give \(M,t\) for each target
modulo \(c_p\), with derivative along the line nonzero mod \(p\) for
\(p>3\), or nonzero mod \(p^2\) at two and three. The resulting point
lifts to a parameter mod \(c_p\) by the reduced Bézout relation.
Taylor expansion then lifts to every higher power, including when
the derivative has valuation one.

Finally choose \(a\) by CRT, then \(b\) by CRT, additionally taking
\(b=1\bmod p\) at primes dividing \(a\) outside our set. At \(p\mid N\)
we have \(p\ne3,\ S\ne0\bmod p\). Otherwise \(R=0\bmod p\) too, so
\(3ab(a-b)=0\bmod p\), contradicting primitivity and \(N=0\bmod p\).
Then \(K\ne0\bmod p\) there as well. Choose \(M\) by CRT, additionally
equal to \(1\bmod p\) at \(p\mid N\) and \(0\bmod p\) at \(p\mid K\).
These auxiliary sets are disjoint and outside the chosen set. This gives
\(\gcd(N,3MS)=\gcd(A,B)=1\), the latter since \(A-B=K\) and \(S\ne0\)
at \(p\mid K\). All three choices permit arbitrary lower bounds.
Use CRT on the parameter to realize the simultaneous statement.

## Origin in the unitary flag, on paper

The proof above starts with (1). Here is a derivation from the exceptional
case \(k=0\) in the [flag equations](Dec30NXFlag.md). Write
\(Qz=z\bar z,\ J_*=1+2\omega,\ \beta=y+\omega z,\ e=y+z\),
and use the matrix \(M\) of [the orbit note](Dec30QCOrbit.md), called
\(\mathcal M\) here. Take an integral column \(v_0=(u,v,t)^t\) with
\(u\ne0\), and a unit \(q=-\omega\varepsilon,\ \varepsilon^3=1\)
after an overall column sign if needed. Impose
\[
 Qu+\mathrm{Tr}(t\bar v)=0,\quad [t\bar v]_0=0,\quad
 v_0\times\mathcal M v_0=q(\bar u,\bar t,\bar v)^t.
\]
For a noncube level the columns \(\mathcal M v_0,\mathcal M^2v_0,v_0\)
are then a unitary lift of determinant \(q\). Indeed the matrix
\(\mathcal M\) is self-adjoint for the orbit pairing, with cube \(nI\).
The Gram matrix of these columns is \(hJ\), where
\(h=\langle v_0,\mathcal M^2v_0\rangle\), and the determinant is \(qh\).
Irreducibility of \(X^3-n\) over the quadratic field gives \(h\ne0\),
so \(h^3=h^2\) gives \(h=1\).

We have \(t\bar v=\omega Qu\). Put \(w=u/t,\ \eta=q\bar t/t^2,\ H=Qt\).
The second cross equation gives
\(\bar\beta=\eta+(\bar\omega(x+eQw)-x)w\).
The first becomes \(\mathrm{Tr}(\bar\eta w)=0\). Thus
\(w=J_*m\eta,\ m\in\mathbb Q\), and \(Qu=3m^2\) forces \(m\in\mathbb Z\).
Set \(h=m^3 e/H,\ \ell=mx+3h\). Directly
\[
 \beta=\bar\varepsilon\,t\,C/\bar t^2,\quad
 C=1+3h+(1+3\ell-3h)\omega,\qquad m^3n=\ell^3+h(1+3\ell).
\]
It follows that \(W=1+3\ell\) satisfies \(W^3-9mxW=1+27m^3n\).
Monicity forces \(W\) integral, then \(W\equiv1\bmod3\), so \(\ell\)
is integral. Now \(3h,hW\) are integral, hence so is \(h\).

We have \(H\mid QC\), giving \(3\nmid H\). Any \(p\mid H\) divides \(m\)
since \(t\mid3m^2\), so \(C\equiv1+3h+(1+6h)\omega\bmod p\).
Thus \(p\nmid h\) and \(C\not\equiv0\bmod p\) in the Eisenstein ring.
Write \(t=gT\) with \(g>0,\ T\) primitive, \(N=QT,\ H=g^2N\).
Integrality of \(u=qJ_*m\bar T^2/N\) gives \(N\mid m\), since the
Eisenstein algebra modulo \(p\mid N\) is reduced and \(J_*\) is a unit there.
Also \(\bar t^2\mid tC\) gives \(g\mid TC\), hence \(g\mid NC\)
and \(g\mid N\). Now \(N^3\mid m^3e=g^2Nh\) forces \(N\mid g\).
Therefore \(g=N,\ m=MN,\ h=M^3 e,\ \ell=M(Nx+3M^2e)\).

Taking \(R+S\omega=\bar\varepsilon T^3\) gives
\(\overline{(R+S\omega)}\beta=C\), exactly (1). Conversely these
directions in (1) with \(M\ne0\) give the cross equations by substitution
with \(u=qJ_*M\bar T^2,\ v=3\bar\omega M^2 T,\ t=NT\).
No claim that all triples admit this special unit flag is used.

## Checks

Lean 4.33.1, namespace ThreeCubesResearch.QC.Line. The following is a
dependency order with common prefix Dec30QCLine and extension .lean.
The only other local research import is [Dec26MAHallField](Dec26MAHallField.lean)
for the finite-field cube criterion. The final theorem reports only
propext, Classical.choice and Quot.sound.

* Lift, X, Y, Iff prove [exact recovery and representation](Dec30QCLineIff.lean)
  for fixed frames. Axis, Param, Diff, Perm give the progression,
  [difference identity](Dec30QCLineDiff.lean) and [permutation](Dec30QCLinePerm.lean).
* Moment, Choose, Coeff, Gap, Shift, Unity, Spin, Split, Prime prove the
  [finite-field lemma](Dec30QCLineShift.lean) and [directions](Dec30QCLinePrime.lean).
* Digit, Sample, Table, Seed, Reach, CRT, Primitive, Global, Local, Theorem
  give [integral directions](Dec30QCLineGlobal.lean),
  [simultaneous interpolation](Dec30QCLineLocal.lean) and the
  [signed characterization](Dec30QCLineTheorem.lean).
