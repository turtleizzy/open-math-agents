# Exact nonunit rotations at odd levels divisible by three once

This note uses the notation \(E,J,C,R,V,u,T,P,w\) of
[the rotating conic](Dec26RSRotation.md), especially (1) there.
All the triple coordinates and levels in the constructions below are
integers. The arguments on elliptic curves are on paper.

## 1. Fixed-angle and dense families

**Theorem.** The projective directions of primitive triples obtained by
exact rotations of the conic, with **integral unrotated pair** and odd
\(n\) satisfying \(v_3(n)=1\), are Zariski dense in \(\mathbb P^2\).
In fact one fixed rotation
\[
            \tau=\frac{5+3J}{5-3J}=\frac{-1+15J}{26}
\]
alone gives infinitely many distinct such levels and directions.
Its least denominator in the Eisenstein order is the prime 13.

In this theorem the unrotated entries are equal, so \(V=0,\ Z=u\).
The rotated entries are unequal. This branch was impossible with
the three elementary choices of integral representation in
[the original conic test](Dec26Line.md) at odd levels of this kind.
The construction does not prescribe \(n\).

For the first example take
\[
    n=105,\quad u=Z=-4,\quad P=169,\quad w=1/13,\quad T=44.
\]
Then \(m=Pw^2=1,\ C=-13,\ \tau C=(1-15J)/2\). Thus
\[
                    (-7)^3+8^3+(-4)^3=105 .
\]
The two steps below first vary the pair ratio and then vary the third
entry for each ratio. For the fixed rotation just use the original
pair ratio in the second step.
The [algebraic conic identity and this example](Dec26RSRotation.lean)
are checked in Lean.

### A supply of primitive pairs

There are infinitely many distinct rational ratios \(b/a\) with
coprime odd \(a,b\), \(a>0,\ 3\mid b\), such that
\[
              4L^2=a^2+3b^2,\qquad d^2=3b^2-191a^2               \tag{1}
\]
for integers \(L>0,d\). For example \(a=1,b=-15,L=13,d=22\).
We give the argument to control the local conditions as well as existence.

Use the elliptic curve
\[
        Y^2=X(X^2+285X+20736),\qquad A=(12,540).
\]
The point \(A\) has infinite order. Doubling gives
\(X(2A)=81796/225\), and the substitution \(X'=X+95\) gives
a short Weierstrass equation with integral coefficients.
The [Nagell–Lutz theorem](https://math.mit.edu/~poonen/papers/elliptic.pdf#page=11)
rules out torsion.

For every odd multiple of \(A\), \(X/12\) is a rational square.
Indeed substitution of a chord or tangent shows that the three
intersection abscissas multiply to the square of the intercept.
In particular \(X(2A)\) is a square. Induction by adding \(2A\)
proves the assertion. None of these positive multiples is zero or
two-torsion. Write \(X=12t^2,\ v=Y/(3X)\). Then
\[
      1+3v^2=4(t+12/t)^2,\qquad 3v^2-191=(24/t-2t)^2 .
\]
Take odd positive multiples tending to \(-A\) at two and three.
Here and below simultaneous recurrence follows from compactness of
the finite product of the local elliptic curve groups. In detail,
take a convergent subsequence of the positive even multiples, with
successive indices increasingly far apart. Their successive differences
tend to zero. Subtract \(A\) from these differences.
Thus \(v\) is arbitrarily close to \(-15\) at both primes.
The resulting values of \(v\) are infinite in number since each \(v\)
gives at most two possibilities for \(X\) from the displayed curve.
Writing \(v=b/a\) in lowest terms gives the required parities and
\(3\mid b\). Both \((a^2+3b^2)/4\) and \(3b^2-191a^2\)
are integral rational squares, proving (1).
In particular \(L\) is odd and prime to three, and \(d=2h\)
where \(h^2=L^2-48a^2\).

### Varying the third coordinate

For every such pair take the elliptic curve
\[
      y^2=x^3-48a^2 L^4,\qquad B=(L^2,L^2h).
\]
Its point \(B\) again has infinite order. The doubling slope
\(3L^2/(2h)\) has odd numerator and even denominator. Thus \(x(2B)\)
is nonintegral, ruling out torsion by the same theorem.
Use rational points tending to \(B\) simultaneously at the real,
two-adic and three-adic places, obtained by recurrence as above.
For \(x\ne0\) put
\[
           U=-4aL^2/x,\qquad W=y U^2/(4a L^2).
\]
At \(B\), \(U=-4a\). Directly,
\[
                      W^2=-3U^4-4aL^2 U .                          \tag{2}
\]
Write \(U=r/s\) in lowest terms with \(s>0\). The local choices give
\(s\) prime to six and \(r\) even. The points can be selected with
\(s\) unbounded, because the real \(U\)'s are bounded and distinct
after passage to a subsequence. Set
\[
 \begin{aligned}
 x_1&=s(a+b)/2,\quad y_1=s(a-b)/2,\quad z_1=r,\\
 n&=r^3+aL^2s^3,\quad u=r,\quad T=s^2 W,\quad w=1/(Ls).
 \end{aligned}
\]
The first two entries have gcd \(s\), so the triple is primitive.
The level is odd. Since \(U\) is close to \(-4a\) at three and
\[
             (-4a)^3+aL^2=3a(b^2-85a^2)/4
\]
has valuation one, \(v_3(n)=1\). This same nonzero value is the real
limit of \(n/s^3\), so the absolute levels are unbounded.

By (2), \(T\) is an integer and satisfies the conic with \(Z=u\).
Now \(P=aL^2s^3,\ m=as,\ C=-Ls\).
The rotation
\[
                         \tau=-(a+Jb)/(2L)
\]
has norm one and sends \(C\) to \(((x_1+y_1)+J(x_1-y_1))/2\).
Its exact denominator is \(L\), since \(a,b\) are coprime and odd.
Every prime dividing \(L\) is split in \(E\) by (1), and \(n\equiv r^3\)
modulo every such prime. There is no assertion that \(L\) is squarefree
for all pairs. For the original pair \((1,-15)\) the rotation is precisely
the one in the theorem. If desired, require \(U\) close to \(-4\) also at
13 so that \(13\nmid n\).

Each pair ratio gives infinitely many projective points on the line
\(a(x_1-y_1)=b(x_1+y_1)\). A polynomial vanishing on all the directions
would have to contain infinitely many distinct linear factors.
This proves density. The use of the branch \(Z=u\) here does impose
a genuine restriction at fixed \(n\). Equation (2) with the scaled coordinates
gives \(T^2=u^4-4nu\), hence for \(u\ne0\) the point
\((-4n/u,4nT/u^2)\) on \(Y^2=X^3+16n^2\).

### Exactness together with any number of congruent rotations

Fix integers \(M\ge1,\ k\ge0\). One can retain Zariski density above
and arrange that the **same** \(m,z_1,n\) admit \(2^k\) integral
representatives of the same pair norm with distinct pair sums
congruent to \(m\bmod M\), one sum equal to \(m\).

Indeed \(L\) in (1) can be chosen divisible by 13 exactly once and
by arbitrarily many distinct primes outside \(6\cdot13M\).
Start with the pair \((1,-15)\) and \(L=13\). At any step choose
odd multiples on the first elliptic curve approaching the current
odd multiple at two, three and every prime of \(13ML\).
At each such prime the valuation of the reduced denominator \(a\)
of \(v\) remains fixed by closeness, since \(v\ne0\). The valuation
of \(L\) also remains fixed by \(4L^2=a^2(1+3v^2)\).
Yet the new \(L\)'s are unbounded, since bounded \(L\) allows only
finitely many \(a,b\). Thus a new prime occurs, retaining all old
prime factors. This procedure gives infinitely many ratios for any
desired number of primes. In the second elliptic recurrence impose
closeness also at all primes of \(L\). Then \(s\) and \(r\) are prime
to \(L\) since \((a,L)=1\) and \(U\) approaches \(-4a\).

The exact target \(C'=s(a+Jb)/2\) has, at a prime \(p\mid L\),
valuations \(2v_p(L),0\) in some order above \(p\), by coprimality.
For each such \(p\) outside \(13M\) take a generator \(\pi\) of the
prime with positive valuation in the Euclidean Eisenstein ring.
Multiplication by \(\bar\pi/\pi\) preserves the norm and keeps the
element integral. Use sufficiently many distinct primes to form
\(k\) disjoint nonempty groups whose respective products of these
ratios are \(1\bmod M\). This follows by repetition of prefix products
in the finite group \((\mathcal O_E/M\mathcal O_E)^\times\), or
directly for \(M=1\).
Multiplying \(C'\) by products for any subset of these groups gives
\(2^k\) distinct integral elements by valuations. None is the conjugate
of another, since the orientation at 13 was unchanged.
Equal trace and norm would imply equality or conjugacy, so the pair
sums are distinct. They are all congruent to \(\operatorname{Tr}C'=m\).

### Size of the set of levels

In fact this integral branch with \(u\ne0\) can cover at most
\(O(H^{2/3}\log(2H))\) different nonzero levels \(|n|\le H\).
Write \(u=e f^2\) with \(e\) signed squarefree, \(f>0\).
Since \(u\mid T^2\) we have \(T=efg\) with integral \(g\), so
\[
             4n=e(e^2 f^6-g^2).
\]
Put \(j=|e|\). For fixed \(j,f\) the number of possible \(|g|\)
is \(O(\min\{\sqrt{H/j},H/(j^2 f^3)\})\).
Indeed \(0<\big||g|-jf^3\big|\le 4H/(j^2 f^3)\),
and also this distance is at most \(2\sqrt{H/j}\) by the
difference of squares. The exclusion of zero distance absorbs the
interval endpoint. Sum over \(f\) by splitting at \(H^{1/6}/\sqrt j\).
For \(j\le H^{1/3}\) the contribution is \(O(H^{2/3}/j)\).
The remaining tail is \(O(\sum_{j> H^{1/3}}H/j^2)\).
Thus the density of projective directions does not amount to density
of the integral levels.

## 2. Exact rotations with unequal initial entries

A different family allows the initial pair to be rational and obtains
a primitive integral **target** with \(T\ne0,\ Z\ne u\), so that \(V\ne0\).
It also yields integral initial and final pairs after a common scaling
prime to six. For example take
\[
  (x_1,y_1,z_1)=(11,17,11),\quad n=7575,\quad
  u=-10,\quad T=270,\quad w=2/35.
\]
Here \(R=-155/7,\ V=-81/7\). The target corresponds to \(14-3J\).
Divide by \((R+JV)/2\) to obtain the rotation.

To vary the target, take coprime odd \(a>0,b\) with \(3\mid b,\ 7\nmid b\)
such that
\[
                  L^2=1117a^2+12b^2,\qquad h^2=1773a^2+28b^2 .    \tag{3}
\]
The equations imply \(L,h\) odd and \(3\nmid L\).
Use \(a=1,b=-3,L=35,h=45\) for the example.
There are infinitely many such ratios. On the elliptic curve
\[
        Y^2=X(X+7819)(X+5319)
\]
start at \(A=(756,-198450)\).
The point \(2A\) has abscissa \(75359761/7056\), still nonintegral
after clearing the quadratic term by
\(X'=9X+3(7819+5319),\ Y'=27Y\).
Nagell–Lutz applies. The chord calculation, translated by each of
the three rational roots, shows that positive odd multiples have
\(X,\ X+7819,\ X+5319\) in the square classes of \(84,7,3\)
respectively. Write \(X=84(b/a)^2\) in lowest terms for the ratio,
and choose multiples close enough to \(A\) at two, three and seven
to retain the required local conditions. Then (3) follows since
each right side is an integral rational square.

Set
\[
\begin{aligned}
 x_1&=14a+b,\quad y_1=14a-b,\quad z_1=11a,\quad
 n=6819a^3+84a b^2,\\
 u&=-10a,\qquad T=6ah,\qquad w=2/L .
\end{aligned}
\]
The first two entries are coprime because \(b\) is odd and prime
to \(7a\). The levels are odd, divisible by three exactly once, and
unbounded. Substitution gives \(P=7aL^2,\ m=28a,\ Z=11a\), and
\[
             R=(450a^2-L^2)/L,\qquad V=-9ah/L.
\]
Thus \(LC\) is integral in \(\mathcal O_E\).
The target element \(14a+Jb\) has the same norm as \(C\), so their
quotient is the desired rotation. On multiplying the entries on both
sides by \(L\), both pairs are integral and the new level is \(L^3 n\).
This second family lies on one fixed projective line, and it does
not establish the fixed-level existence problem.
