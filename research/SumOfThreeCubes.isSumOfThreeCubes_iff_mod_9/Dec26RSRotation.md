# Many integral rotations of one conic for every admissible noncube

Here \(J^2=-3,\ \omega=(-1+J)/2,\ E=\mathbb Q(J)\),
\(\mathcal O_E=\mathbb Z[\omega]\), and \(Q(x,y)=x^2-xy+y^2\).
This paper argument uses the [prime divisor theorem](Dec26Primitive.md),
[the sextic construction](Dec26Sextic.md), and
[the conic specialization](Dec26RSConic.md).
A rotation acts on a pair by multiplying
\[
                 C=\big((x+y)+J(x-y)\big)/2\in\mathcal O_E
\]
by an element of \(E\) of norm one. This convention gives \(C\bar C=Q(x,y)\).
Integral pairs correspond bijectively to Eisenstein integers.

**Theorem.** Fix any noncube \(n\not\equiv4,5\bmod9\), positive
integer \(M\), and nonnegative integer \(k\).
There are \(k+1\) elements \(q_0,\ldots,q_k\in\mathcal O_E\) of pairwise
distinct rational prime norms \(p_0,\ldots,p_k\), avoiding \(6nM\),
with \(n\) a cube modulo each \(p_i\). Put \(\tau_i=q_i/\bar q_i\).
For infinitely many signed integers \(m\) there are
\(Z\in\mathbb Z[t]\) of degree two and \(C\in\mathcal O_E[t]\)
of degree three such that
\[
 n=Z^3+mC\bar C,\qquad \deg\operatorname{Tr}C=2,\qquad
                  \bar q_0\cdots\bar q_k\mid C.
\]
For every \(I\subseteq\{1,\ldots,k\}\), form
\[
 C_I=\tau_0\Big(\prod_{i\in I}\tau_i\Big) C
       =((X_I+Y_I)+J(X_I-Y_I))/2 .
\]
Then \(X_I,Y_I\) are integer polynomials of degree three,
\[
                 n=Z^3+mQ(X_I,Y_I),\qquad X_I+Y_I\equiv m\bmod M,
\]
and these \(2^k\) pair sums have pairwise distinct cubic leading coefficients.
The congruence holds coefficientwise. Indeed products from **all** subsets
of \(\{0,\ldots,k\}\) give integral pairs of the same norm, and the stated
congruence is proved for subsets containing zero.

The unrotated pair sum has smaller degree but need not satisfy the
congruence. The theorem gives no bound putting a rotated sum within less
than \(M\) of \(m\), and it does not give the exact three-cube equality.
The primes and polynomial sizes can grow with \(k,M\).

## 1. The conic and the scaled data

As in the sextic construction remove powers of eight, then powers of 27
whenever the next quotient is admissible. Choose a sign to have
\(v_2(n)\le2\) and one of
\[
 n\equiv6,7,8\bmod9,\qquad
 n=9l,\quad3\nmid l,\qquad
 n=27l,\quad l\equiv4\bmod9.
\]
Scaling all coordinates and \(m\) by the removed signed cube root
preserves the assertions, provided the primes also avoid the original
integer, which we require below.

Use the formulas (2) of [the conic](Dec26RSConic.md) in the following form.
\[
\begin{aligned}
 P&=n-u^3,\quad m=Pw^2,\quad 4PZ=-(3T^2+u^4+8nu),\\
 R&=(3u^2Z-u^3-2n)/(Pw),\quad V=T(u-Z)/(Pw),\quad
 C=(R+JV)/2.
\end{aligned}                                                        \tag{1}
\]
In particular the identities make sense also at \(u=0\).
Use the same \(w\) as in §1 there, including its table for primes 5 and 7.
For \(n=9l\) use its rule with \(s=1,\ r=1\), hence \(w=F_n(c)\)
with \(c\) prime to three. The exclusion \(v_2(n)=0\) in that theorem
is unnecessary for choosing \(w\), as \(F_n(c)\) is odd when \(c\) is odd.
Write \(s=3\) only for \(n=27l\) above, \(s=1\) otherwise.
Thus \(sw\) is an integer prime to \(210nM\), \(sw\equiv1\bmod3\),
and \(N=nw^3\) is integral. Use \(U=uw,\ T'=Tw^2,\ P'=N-U^3\).
Formula (1) at level \(N\), parameter \(U,T'\) and scale one has
outputs \(P',wZ,wR,wV\).

Let \(\mathcal S\) consist of the primes of \(210nMsw\), adding any
primes removed from the original level. We may include additional
prescribed primes when choosing \(w\) by enlarging \(M\).
We first specify local data for \(u,T\) and a norm-one element
\(\tau=\alpha+J\beta\) at every prime of \(\mathcal S\). We need
\(C,\tau C,Z,m\) integral locally and \(\operatorname{Tr}(\tau C)=m\)
at places of \(M\). We require that \(\tau=q/\bar q\) locally for
\(q\) a unit which is a norm from \(L=E(\theta),\ \theta^3=n\).
All places where the prescribed \(\tau\) is 1 take \(q=1\).

## 2. Local choices

At each \(p\ge5\) in \(\mathcal S\), take \(\tau=1\).
Use exactly the local choices of the [conic proof](Dec26RSConic.md).
The only condition on \(N\) in that part is the table modulo 5 and 7,
which we have arranged also for \(n=9l\). This makes \(P\) a unit.

At two, if \(n\) is even, use \(\tau=1\) and the same even local conic
choice, giving \(v_2(P)=v_2(n)\). For \(n\) odd take \(U=T'=0\), so
\[
                P'=N,\quad wZ=0,\quad wR=-2,\quad wV=0 .
\]
Choose \(\alpha=-N/2,\ \beta=\tfrac12\sqrt{(4-N^2)/3}\).
The radicand is \(1\bmod8\). Thus \(w\tau C=-\tau\) is integral,
of trace \(N\), as required. Here \(P\) is a unit. The reduction of
\(\tau\) modulo two is not 1, since
\(\tau=(\alpha+\beta)+2\beta\omega\) has \(2\beta\) odd.
So \(q=1+\tau\) is a unit and \(q/\bar q=\tau\).
The norm from \(L\) to \(E\) is surjective locally at two for odd
\(n\). It is the product map from a split cubic algebra, since \(n\)
has a cube root in \(\mathbb Z_2\) and \(E\) contains \(\omega\).

At three use \(\tau=1\) and the same local conic choices, except
when \(n=9l\). In the case \(n=27l\), \(N\equiv4\bmod9\) because
\(sw\equiv1\bmod3\). Use \(U=1\) at the scaled level. The local
formula gives integral \(wZ\) and \(wR=P'\) with \(wV\) of denominator
dividing three. The factor \(1/w\) clears it. For \(n=9l\) take
\(T'=0,\ U=-1+3v\), and put \(\lambda=\theta/J\), so \(\lambda^3=lJ\).
Use the unit norm and rotation
\[
  q=N_{L/E}(1+\lambda)=1+lJ,\qquad
  \tau=q/\bar q,\qquad
  \alpha=\frac{1-3l^2}{1+3l^2}\equiv4\bmod9.
\]
Now \(P'\equiv1\bmod9,\ wV=0,\ wR=F_N(U)/(4(P')^2)\).
Solve
\[
               (4(P')^3-\alpha F_N(U))/9=0
\]
in \(v\). Indeed \((P')^3\equiv1\) and
\(F_N(U)\equiv1-18v+20N\bmod27\) coefficientwise.
The displayed quotient therefore has integral coefficients and
nonzero affine slope \(2\alpha\bmod3\), so a root lifts.
This makes \(\operatorname{Tr}(w\tau C)=P'\).

## 3. One prime for each rotation

At the places in \(\mathcal S\), approximate the specified local \(q\)
for \(\tau_0\), and approximate 1 for each other \(q_i\).
We can do so by norms of principal primes of residue degree one in \(L\).
Indeed take local units upstairs with the required norms. By CRT in
\(\mathcal O_L\) choose a global element \(a\) close enough to the
units at every place above \(\mathcal S\). Use a sufficiently divisible
modulus supported on those places. The primes in the ray class of \((a)\)
have positive Dirichlet density, also when restricted to degree one
([Sutherland, 18.785 Lecture 26, Proposition 26.10 and p. 7](https://math.mit.edu/classes/18.785/2016fa/LectureNotes26.pdf#page=6)).
Each such prime admits a generator \(\pi\) with \(\pi/a\)
congruent to one at the prescribed precision. There are no real places
of \(L\). Taking \(q_i=N_{L/E}(\pi)\) gives rational prime norm \(p_i\),
and we may keep these primes distinct. They split completely in \(L\),
since \(L\) is Galois over \(\mathbb Q\), and we avoid the ramified primes.
The resulting \(\tau_i\) are integral units away from \(p_i\).
All closeness conditions need only finite precisions, by continuity.
In particular each product with index zero retains the required
congruence at the original local data, and all products give integral pairs.

At \(p_i\), take \(u=0,\ \eta^3=n\) in \(\mathbb Z_{p_i}^\times\).
Choose \(T\) with \(T^2=-4n\eta/3\), possible since
\(n\eta=\eta^4\) and \(-3\) is a square.
Then \(P=n,\ Z=\eta,\ R=-2/w\), and
\[
                      R^2+3V^2=0 .
\]
Thus in the split algebra over \(\mathbb Q_{p_i}\) one component of \(C\)
vanishes while the other is a unit. Choose the sign of \(T\) so the zero
is at the prime of \(\bar q_i\). This ensures \(C\in\bar q_i\mathcal O_E\)
locally, a condition preserved by sufficiently close approximations of
\(u,T\). All \(p_i\) are outside \(M\).

## 4. Global patch

The set \(\mathcal S\) enlarged by the \(p_i\) meets the hypotheses
of [the prime divisor theorem](Dec26Primitive.md). Here we verify
the changes to §6 of [the sextic construction](Dec26Sextic.md).
Take its norm multiplier \(L_0=-2\) if \(v_2(n)=1\), and \(L_0=1\)
otherwise. At primes \(p>3\), \(P\)
is a unit, so the same local unit-norm proof applies. At two for even
\(n\) use its exact argument. For odd \(n\), \(u=0\) and \(P\) is
a unit. The rational component of \(\mathbb Q_2[\theta]\) then requires
only a unit norm from the unramified quadratic extension, and the
quadratic component splits. At three, \(P\equiv L_0\equiv1\bmod3\)
except when \(n=27l\), so \(L_0(\theta-u)\) is a local square
by reduction to the residue field and lifting. For \(n=27l\),
\[
 \pi_3=\theta/3-1,\qquad u=3/(sw),\qquad
 L_0(\theta-u)=3L_0\big(\pi_3+1-1/(sw)\big).
\]
Here \(\pi_3\) is a uniformizer, \(\pi_3^3/3\equiv1\bmod\pi_3\),
and \(1-1/(sw)\in3\mathbb Z_3\). Hence division by \(\pi_3^4\)
leaves a unit congruent to one, again a square. This verifies the
prime divisor theorem also when the level cannot be divided further by 27.

Choose one of the resulting infinitely many **nonzero** integer \(u\)
arbitrarily close to the local choices. At new primes of \(P\) the
unrotated conic admits integral output by §7 of the sextic construction,
as those primes split in \(E\). Every rotation is integral there.
Approximate \(T\) by CRT with denominators supported on these finitely
many primes and the previously prescribed ones. Elsewhere (1) and
all the rotations are integral. Vary \(T\) along a sufficiently divisible
arithmetic progression to ensure integrality of coefficients, the
divisibility of \(C\) by \(\bar q_0\cdots\bar q_k\) coefficientwise,
and all congruences modulo \(M\) coefficientwise.
This last step works by clearing denominators in the nonconstant
coefficients after translating the chosen origin. The constants already
satisfy every condition. The values of \(m\) are distinct as \(u\) varies.

In (1), \(Z,R,V\) have degrees \(2,2,3\) respectively.
Each product of rotations containing index zero has the form \(\alpha+J\beta\)
with \(\beta\ne0\), because its valuation at the prime of \(q_0\) is one.
The new sum and difference are \(\alpha R-3\beta V,\ \beta R+\alpha V\).
Neither \(\alpha=3\beta\) nor \(\alpha=-3\beta\) is possible over the
rationals since \(\alpha^2+3\beta^2=1\). Thus the new entries have
degree three. If two products had equal \(\beta\), they would coincide
or be negatives of each other's conjugates. The latter contradicts
the valuation at \(q_0\). Equality forces identical index sets by the
valuations at the other \(q_i\). This proves the theorem.

## 5. Numerical checks at each new branch

In each row take \(q=a+Jb\) up to a nonzero rational factor, and use
\(\tau=q/\bar q\) in (1). The variable \(T\) is unscaled.

| \(n\) | \(w\) | \(u\) | \(T\) | \((a,b)\) | prime | \(m\) | \((X,Y,Z)\) | \((X+Y-m)/54\) |
|---|---|---|---|---|---|---|---|---|
| \(-3\) | 1 | \(-4\) | 2628 | \((13,-9)\) | 103 | 61 | \((2813003,3432104,-84916)\) | 115649 |
| 9 | 1 | 2 | 20 | \((11,7)\) | 67 | 1 | \((-7208,-4185,-340)\) | \(-211\) |
| 108 | \(1/3\) | \(-6\) | 252 | \((4,-3)\) | 43 | 36 | \((287,289,-144)\) | 10 |

The first two rows take \(q=(a+Jb)/2\) to obtain the stated prime norm.
For the last row \(P=324,\ R=-144,\ V=322\).
Then \(\alpha=-11/43,\ \beta=-24/43\). Thus the new sum is 576 and
the new difference is \(-2\). One full polynomial progression comes
from \(T=252+27864t\).
\[
\begin{aligned}
 X&=287+92286t+9654876t^2+328892724t^3,\\
 Y&=289+102654t+11870064t^2+447509772t^3,\\
 Z&=-144-32508t-1797228t^2,\\
 (X+Y-36)/54&=10+3610t+398610t^2+14377824t^3.
\end{aligned}
\]
These examples verify the output identities directly and do not require
the displayed \(q\) to have been obtained by the ray class argument.
The last polynomial identity and congruence are
[verified in Lean](Dec26RSRotation.lean).

## 6. Exactness and the denominator of the angle

For any integral triple \(x^3+y^3+z^3=n\) with \(m=x+y\ne0\), there
exists a rational norm-one rotation giving this target from (1) if
and only if there are \(u,T,p\in\mathbb Q\) with \(p\ne0\) and
\[
        p^2=m(n-u^3),\qquad 3T^2+4(n-u^3)z+u^4+8nu=0 .          \tag{2}
\]
Indeed take \(w=p/P\). The target Eisenstein number
\(C'=((x+y)+J(x-y))/2\) has the same norm as \(C\) in (1), so the
rotation is uniquely \(\tau=C'/C\) for these data. The norm is nonzero
because \(m\ne0\). The converse follows immediately from (1).
In particular the rotation need not be the same for different triples.

Let \(D\) be the least positive integer with \(D\tau\in\mathcal O_E\).
Writing \(u=c/e\) in lowest terms with positive \(e\), every solution of
(2) with this rotation satisfies
\[
                              e^3\mid D^2 .
\]
Indeed \(DR\in\mathbb Z\) since \(C=\bar\tau C'\).
Use the [monic sextic identity](Dec26Line.md) with rational \(R\).
\[
               (3u^2 z-u^3-2n)^2=m(n-u^3)R^2 .
\]
At a prime \(\ell\mid e\), both \(3u^2z-u^3-2n\) and \(n-u^3\)
have valuation \(-3v_\ell(e)\). Hence
\(3v_\ell(e)+v_\ell(m)=-2v_\ell(R)\le2v_\ell(D)\).
This also proves the sharper bound retaining the part of \(m\) on
the denominator primes. In particular, for **any squarefree \(D\)**
the parameters \(u,p,T\) are integers. The bound gives this for \(u\), and the squares in (2) give it for \(p,T\). Every rotation produced by the theorem has
squarefree denominator.
The divisibility after clearing the sextic is
[verified in Lean](Dec26RSRotation.lean).

There is one more restriction if \(C\) is integral, as in the theorem.
When \(v_3(n)=1\), an exact solution has \(3\nmid m\) and \(x-y\)
divisible by three. Then \(p\) in (2) is a unit at three (valuation
one for \(P\) would be impossible), and \(u\) is a unit.
The conic gives \(z\equiv u\bmod3\), hence \(3\mid V\).
So in this case \(\tau=\alpha+J\beta\) must have
\(\beta\equiv0\bmod3\). This follows by dividing \(C'\) by \(C\),
both units at three. At odd hard levels the unrotated choice fails
by parity. Our local angles are designed to change the pair modulo
two while preserving the required behavior at three.
See [exact families at varying odd levels](Dec26RSRotationExact.md)
for examples including a fixed nonunit rotation of prime denominator.
