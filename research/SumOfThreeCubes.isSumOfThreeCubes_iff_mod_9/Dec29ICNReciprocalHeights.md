# Positive rational triples with smaller denominators on short intervals

Let \(f(n)>0\) tend to infinity, arbitrarily slowly, and fix
\(\epsilon>0\). There exists \(c=c(\epsilon)>0\) with the following
properties for almost all positive integers \(n\). The exceptional
proportion tends uniformly to zero even on subintervals of
\([N,2N]\) of length at least \(N^{46/51}\).
In both assertions we count **distinct exact denominators** of
positive rational triples satisfying
\[
              x^3+y^3+z^3=n,\qquad \min(x,z-x,y-z)>n^{1/3}/5.
\]
Write \(q\) for the least positive common denominator and call an
integer \(h\) rough here if it is coprime to \(n\) and has no prime
factor \(\le n^{1/f(n)}\).

* There are at least \(n^c\) such \(q\ll_\epsilon n^{61/51+\epsilon}\).
  When \(n\equiv0,\pm1\bmod9\) we can require \(q\) rough.
  Otherwise we can require \(q=3h\) with \(h\) rough.
* If \(n\not\equiv4,5\bmod9\), there are at least \(n^c\) such
  \(q\ll_\epsilon n^{217/51+\epsilon}\) with \(q\) rough.

The first exponent improves on \(11/9\) in the
[earlier density estimate](Dec29AGIDensity.md). Its shorter interval
claim and power-saving exceptional estimate do not follow here.
The second uses the [split chart](Dec29AGISplitChart.md) with a
cancellation at *both* reciprocal moduli. Its exponent can be compared
with \(17/3\) in that paper's result for every admissible level with
a finite prime exclusion. The assertions here permit exceptional
levels. Even on the other levels they do not force an integral triple.

## Choice of ranges

Take \(\delta,\rho<12/17\) close enough to \(12/17\) for
\[
      .69<\delta<\rho,\qquad
      (5-2\delta)/3<61/51+\epsilon,\qquad
      (17-6\delta)/3<217/51+\epsilon .
\]
We use the level \(m=a^3n\) for a fixed \(a\in\{1,2,6\}\) and
divide the coordinates by \(a\). Apply
[the reciprocal average](Dec29ICNReciprocalAverage.md) with target
\(m\) on pieces of lengths comparable to \(H=A^2W\), \(W=A^\rho\),
where \(A^3\) is the left endpoint of the piece. The constant in
front of \(H\) may be any sufficiently small fixed positive number,
and the pieces can be taken between half and twice such a length.
This partitions the scaled intervals because \((2+\rho)/3<46/51\).
The restriction to multiples of \(a^3\) and the required classes
modulo nine for \(n\) are fixed progression restrictions on \(m\).
For the sieve cutoff take
\[
  Z_*=A^{1/F},\qquad
  F=\min\big(\sqrt{\log\log A},\tfrac14\inf_{l\ge A^3/216} f(l)\big).
\]
Then \(Z_*>n^{1/f(n)}\) throughout the piece for large \(A\).

In both applications \(d\asymp A^\delta\) is the product of the
two primes of the average theorem, \(u=db\), \(u\asymp A,\ r\asymp W\).
Write
\[
    G=d^2 r^3,\qquad
    m\equiv u^3-\lambda r^3\bmod rd,\qquad (r,u)=1.                     \tag{1}
\]
In particular \((r,d)=1\). Both \(r\) and \(d\) are free of prime
factors at most \(Z_*\), so \((m,rd)=1\).

## Discarding exceptional configurations

For each fixed \(B\) and the corresponding fixed small-prime classes
of the average theorem, discard hits subject to any of these tests.

* A prime of \(d\) divides \(b\). For fixed \(d\), the fraction of
  possible \(u\)'s is \(O_L(1/\min_{p\mid d} p+d/W)\).
* At a prime \(p\mid d\), one additional specified class of \(m\)
  modulo \(p^2\) is forbidden among the lifts of (1).
* At a prime \(p>Z_*\) with \(p\nmid rd\) dividing a prescribed
  nonzero integer \(T(u,r)\ll A^{O(1)}\), forbid a bounded number
  of classes of \(m\bmod p\).

A single progression has probability \(O_L(1/Q)\), \(Q=A^\delta W\).
Adding a lift condition or new residue costs \(O_L(1/(Qp)+1/H)\),
since \(p\mid d\) occurs just once in \(rd\).
There are \(O(\log A)\) possible primes in the last test.
The expected total discarded is
\[
   \ll_L \mu\left(A^{-\eta}+\log A\,(1/Z_*+Q/H)\right)
\]
for some fixed \(\eta>0\), where
\(\mu\asymp_L W/(A^\delta\log^2 A)\).
This is negligible even after division by the logarithmic sieve
density in (9) of the average paper. Thus its variance proof and
Markov's inequality still give at least \(A^{(\rho-\delta)/2}\)
hits after these exclusions, with the same exceptional proportion
\(O(1/B)+o_B(1)\). We can impose a finite list of these tests together.

## The smaller height

Use \(\lambda=8\) and the [Richmond formulas](Dec29AGIDensity.md)
with \(v=-u,\ w=r\). Set
\[
 \begin{aligned}
 J&=v^3+24vr^2-16r^3,& L_1&=v^3+6v^2r-24vr^2+8r^3,\\
 M&=(m+J)^2-72m(v-r)r^2,&
 T&=(m+J)^3-108mr^2\big(v(m+J)-rJ\big),\\
 X&=972mv^3r^3+T,&Y&=972mv^3r^3-T,\\
 Z&=108mvr^2(m+L_1),& C&=18vrM .
 \end{aligned}
\]
The triple is \((X,Y,Z)/(aC)\). Choose small fixed neighborhoods
of \(r/W=3/2\) and \((A-u)/W=21/8\) and take the lengths of the
pieces in \(m\) sufficiently small compared to \(H\). This puts
\(\xi=(m-u^3)/(m^{2/3}r)\) as close to \(21/4\) as desired.
By substitution, uniformly for bounded \(\xi\),
\[
 \begin{aligned}
 M/(m^{4/3}r^2)&=\xi^2+72+o(1),\\
 (x+y)/n^{1/3}&=108/(\xi^2+72)+o(1),\\
 (x-y)/n^{1/3}&=-(\xi^3+108\xi-108)/(9(\xi^2+72))+o(1),\\
 z/n^{1/3}&=6(\xi+6)/(\xi^2+72)+o(1).
 \end{aligned}
\]
At \(21/4\) the limiting values of \((x,z-x,y-z)/n^{1/3}\)
are \((97,223,95)/472\), so the chamber is attained.

The [verified divisibility](Dec29AGIDensity.lean) applies by (1).
Divide all four entries by \(G\). The new denominator has size
\[
                   a|C|/G\asymp A^5/d^2 .                             \tag{2}
\]
Use \(\Phi=r u M\). For \(r\ne0\) modulo a prime,
its degree in \(u\) is seven with nonzero leading term, giving (2)
of the average paper. In selecting the small-prime classes take
\(r\) a unit at all of them. At each \(5\le p\le B\) take \(u\)
a unit with \(p\nmid M\). This is possible by degree for \(p\ge11\).
At five and seven \(r=1\) and the two candidates \(u=1,2\)
suffice by direct substitution.

### Exactness at primes at least five

Every prime \(p>Z_*\) dividing \(m\) and (2) divides \(uJ\),
since \(p\nmid rd\). Use the discarding argument to forbid
\(m\equiv0\bmod p\) for primes dividing \(uJ\), nonzero by the ranges.
By \(X+Y=1944mv^3r^3\), any prime \(p\ge5\) of (2) causing further
common cancellation now divides \(db\). At primes of \(b\) use
\[
                         T\equiv(m+8r^3)^2(m-64r^3)\pmod u
\]
and forbid \(m\equiv-8r^3,64r^3\bmod p\). At primes of \(d\) use
\[
           M\equiv(m+32r^3)(m+8r^3+24ur^2)\pmod{u^2}.
\]
The first factor is a unit and the second is divisible by \(p\).
Forbid its zero lift modulo \(p^2\), so \(p\parallel M\).
Since \(p\parallel u\), (2) is then prime to \(p\).
This proves exactness away from six and the desired roughness there.

### Two and three

Take \(a=2\) if \(n\equiv0,\pm1\bmod9\), and \(a=6\) otherwise.

At two write \(m=8t,\ u=2e\) and take \(e,r\) odd. With
\(j=e^3+6er^2+2r^3\),
\[
   J=-8j,\qquad M/64=(t-j)^2+9t(2e+r)r^2\equiv1\bmod2.
\]
Then \(v_2(aC)=9\). The terms \(T\) and \(972mv^3r^3\)
are both \(256t\bmod512\), and \(512\mid Z\).
Consequently the triple is integral at two.

For the choices at three one can fix \(u,r\) modulo \(3^8\) and
\(m\) modulo a fixed multiple of \(27a^3\). The calculations below
are at representatives for \(u,r\), and all the valuations asserted
or lower bounds used are below eight.

* For \(a=6\), use \(u=1,r=2\). Then \(J=-225,\ 27\mid m\),
  so \(v_3(m+J)=2,\ v_3(M)=4,\ v_3(C)=6\).
  The term \(T\) has valuation six, \(X,Y\) have valuation six,
  and \(3^6\mid Z\). Thus \(3\parallel q\).
* For \(9\mid n\), write \(m=9k\), and take \(u=1,r=2\)
  after simultaneously negating \(m,u,r\) if needed so that
  \(k\not\equiv1\bmod3\). Again \(v_3(m+J)=2\), and
  \(3\mid u+r\) ensures \(v_3(M)=4\). Now all three numerators
  are divisible by \(3^6\) since \(3\mid m+L_1\), and \(v_3(aC)=6\).
* For \(n\equiv\pm1\bmod9\), again up to simultaneous negation,
  \(m=9k-1\). Use \(u=1,\ r=1+3s\) with \(s=0\) or \(1\)
  chosen so that \(s\not\equiv k\bmod3\). Direct expansion gives
  \(M\equiv27(s-k)\bmod81,\ 9\mid m+L_1,\ 243\mid T\).
  Thus \(v_3(aC)=5\), and all three numerators are divisible by \(3^5\).

The exact denominator is therefore (2) divided by a fixed integer
depending only on the row. The single factor three in the first
row is unavoidable in this chart. For \(n\equiv4,5\bmod9\) use
the ordinary cube residues, and for \(3\parallel n\) use the
[monic inverse equation](Dec29AGIQuadratic.md). Here is also an
obstruction for \(n\equiv\pm2\bmod9\). If the triple is integral
at three, multiply by a common denominator prime to three.
The new integer level \(N\) is still \(\pm2\bmod9\) and the inverse
equation for the rescaled triple \(x',y',z'\) has an integer root
\[
 w^3-3N(x'+y'+z')w=N(2N+3(x'-y')(x'+y')(y'+z')) .
\]
Indeed the root scales by the square of the common denominator and
the polynomial is monic. Then \(w\equiv-1\bmod3\), and reducing
modulo nine forces \(N(x'-y')(x'+y')(y'+z')\equiv1\bmod3\).
But two of the three variables have equal nonzero residues, the
third zero. The product including \(N\) is then zero or two modulo three.

### Distinct denominators

We show that only \(o(H)\) target levels in a piece can have any
collision between two different surviving indices. First recall an
elementary version of the determinant method. For an integer polynomial
\(E\) of degree at most eight, of coefficients \(O(A^C)\) for fixed
\(C\), which is not a square in \(\mathbb Q[s]\), one has uniformly
\[
       \#\{W\le s\le2W:\ E(s)\text{ is a square}\}
                     \ll_{\eta,C} W^{1/2+\eta}                       \tag{3}
\]
for each \(\eta>0\). Here \(W=A^\rho\) as above.

To see this, omit the boundedly many roots and write \(y^2=E(s)\),
\(0<|y|\ll A^{C'}\). Use a sufficiently large fixed number of distinct
primes \(p\) in \([W^{1/2+\eta},16W^{1/2+\eta}]\) so that every such
\(y\) is a unit at one of them. For a fixed prime and residue pair of
\(s,y\) with \(p\nmid y\), evaluate the \(2l\) monomials
\[
              1,s,\ldots,s^{l-1},\qquad y,ys,\ldots,ys^{l-1}
\]
on any \(2l\) points in this residue pair.
The determinant is divisible by \(p^{l(2l-1)}\). Indeed, near one
point \(s_0,y_0\) the branch \(y\) is a power series in \(s-s_0\)
over \(\mathbb Z_p\). Its coefficients are obtained recursively by
division by \(2y_0\), and its values at these \(s\)'s agree with the
given roots by uniqueness in the unit residue class. Expanding the
columns in these powers, distinct exponents contribute at least
\(0+\cdots+(2l-1)\) powers of \(p\). The absolute value is
\(\ll_l W^{l(l-1)} A^{C'l}\), smaller than this divisor for \(l\)
sufficiently large in terms of \(C',\eta\). Thus the points satisfy
a nontrivial rational linear relation \(P(s)+yQ(s)=0\) of degrees
below \(l\). Since \(P^2-EQ^2\ne0\), there are \(O_l(1)\) such
points. There are at most \(2p\) residue pairs, proving (3).

Use indices \((r,d,u),(s,e,v')\), where both \(u,v'\) are positive.
Put
\[
  j(v',s)=v'^3+24v's^2+16s^3,\qquad
  h(v',s)=-v'^3+12v's^2+20s^3 .
\]
Then \(M(m,-v',s)=m^2+2h(v',s)m+j(v',s)^2\).
By the exact cancellations, equality of denominators implies
\[
    \alpha s^2 M(m,-u,r)=\beta M(m,-v',s),\qquad
    \alpha=e^2u,\quad \beta=d^2r^2v'.                               \tag{4}
\]
This is a nonidentity in \(m\) unless the indices are identical.
In fact an identity gives equality of both \(j\)'s and both \(h\)'s,
as \(j\) is positive. Since \(h+j=36(v'+s)s^2\), we then know
\(K=(v'+s)s^2\) and
\[
             j=K^3/s^6-3K^2/s^3+27K-9s^3 .
\]
The latter expression is strictly decreasing in \(s^3\) in the
ranges at hand since \(s^3\ll W^3=o(K)\). Thus \(s=r,\ v'=u\)
and then \(e=d\).

Fix the first index, \(v'\) and \(e\mid v'\). Let
\(h_0=h(u,r), j_0=j(u,r)\). The quarter-discriminant in (4) is
\[
   E(s)=(\alpha s^2h_0-\beta h(v',s))^2
          -(\alpha s^2-\beta)(\alpha s^2j_0^2-\beta j(v',s)^2).
\]
An integer root forces \(E(s)\) to be a square, including when the
quadratic coefficient vanishes. The coefficient of \(s^8\) is
\(256\alpha\beta\), a nonsquare unless \(uv'\) is a square.
For the ordinary \(v'\)'s, (3) bounds the choices of \(s\).
For the exceptional \(v'\)'s, knowing the squarefree part of \(u\)
leaves only \(O(\sqrt A)\) choices up to \(2A\), and we count \(s\)
trivially. Each distinct pair gives at most two levels \(m\).
Using the divisor bound for \(d,e\) and \(O(W^2 A^{o(1)})\) first
indices, the total is at most
\[
          W^2 A^{o(1)}\big(W^{3/2+\eta}+\sqrt A\, W\big)=o(H)
\]
for sufficiently small fixed \(\eta\), since \(\rho<.71\).
This proves the distinctness required for the first assertion.

## Full roughness for the remaining admissible classes

Only \(n\equiv\pm2,\pm3\bmod9\) remain. Use the
[split chart](Dec29AGISplitChart.md) with \(a=1,\lambda=1\).
Here \(m=n\) and the notation changes to
\[
\begin{aligned}
 h&=n-u^3-2r^3,& M&=h^2+9nr^3,& D_0&=3urM,\\
 P&=-27nu^3r^3,& Q_0&=2h^3-27nr^3(u^3+2r^3),&
 R&=9nur^2(h+3r^3).
\end{aligned}
\]
We have \(4nD_0^3=P(P^2-Q_0^2)+4R^3\). Put
\[
 \begin{aligned}
 H_0&=3P^2+Q_0^2,& C_0&=6D_0H_0,\\
 X&=9P(P^2-Q_0^2)+Q_0(9P^2-Q_0^2),&
 Y&=9P(P^2-Q_0^2)-Q_0(9P^2-Q_0^2),&Z&=6RH_0 .
 \end{aligned}
\]
The triple is \((X,Y,Z)/C_0\). Use small fixed neighborhoods of
\(r/W=3/2,\ (A-u)/W=9/4\), with the piece length sufficiently
small compared to \(H\). Then \(r/(n^{1/3}-u)\) is close to \(2/3\).
The real estimates from the split chart give the desired chamber,
\(C_0\asymp A^{17}r^9\).

Write \(k=(n-u^3+r^3)/(dr)\), an integer by (1). All four entries
\(D_0,P,Q_0,R\) are divisible by \(G\). Indeed after dividing,
\[
\begin{aligned}
 D'&=3b(dk^2+3kr^2+9d^2b^3r),&P'&=-27ndb^3,& R'&=9nbk,\\
 Q'&=2dk^3-18k^2r^2-27d^4b^6-27db^3r^3-27d^2b^3rk.
\end{aligned}
\]
Use these new entries in the formulas for \(X,Y,Z,C_0\), dividing
all four output entries by \(G^3\). With \(H'=3P'^2+Q'^2\) this gives
the denominator
\[
                    C'=6D'H'\asymp A^{17}/d^6.                        \tag{5}
\]

### Exactness and roughness

Use \(\Phi=r u M H_0\), of degree 25 and leading coefficient \(4r\)
in \(u\). This satisfies the bad-event bound of the average paper.
Take the classes at \(p\le B\) from the split chart. Explicitly,
take \(u,r\) odd. At three, if \(3\parallel n\), take
\(u\equiv r\equiv n/3\bmod3\). If \(n\equiv\pm2\bmod9\), take
\(r\equiv n,\ u\equiv-r\bmod3\). They give integral coordinates at
two and three, with \(v_2(C')\in\{3,5\},\ v_3(C')\in\{11,14\}\)
since \(G\) is a unit there. At primes \(5\le p\le B\)
choose classes with \(p\nmid\Phi\), possible by degree for \(p\ge29\)
and by the [small-prime table](Dec29AGISplitChart.lean) otherwise.

At primes \(p>Z_*\) dividing \(n\) and \(C'\), reduction in the
original expressions gives \(p\mid u(u^3+2r^3)\) since \(p\nmid rd\).
Forbid \(n\equiv0\bmod p\) at these primes as above. At primes of
\(b\) above \(Z_*\) forbid \(n\equiv-r^3,8r^3\bmod p\). This makes
\(Q'\equiv2k^2(dk-9r^2)\bmod p\) a unit. At primes of \(d\) forbid
\(n\equiv-r^3\bmod p^2\), so \(k\) is a unit and
\(Q'\equiv-18k^2r^2\bmod p\) is a unit.
Consequently for every \(p\ge5\) dividing (5) the two numbers
\(P',Q'\) do not both vanish modulo \(p\). The first two transferred
numerators cannot both vanish either. Their sum and difference
would give \(P'(P'^2-Q'^2)=Q'(9P'^2-Q'^2)=0\bmod p\), impossible.
Hence the least denominator is exactly (5) stripped of its
two- and three-parts, and is rough.

### Multiplicity

For fixed \(n,q\) there are boundedly many possible \(C'\) and
\(A^{o(1)}\) possible \(D',H'\), by the divisor bound.
For each \(H'\) there are at most \(A^{o(1)}\) choices of \(P',Q'\):
the Eisenstein integer \(Q'+P'\sqrt{-3}\) divides \(H'\) in that
Euclidean ring. Each rational prime gives at most two prime factors
there and the unit group has six elements. The cubic relation
then determines \(R'\) uniquely.

Set \(p=P'/D',\ l=R'/P',\ K=-n/p\). These are all nonzero.
Substituting \(n-u^3+r^3=-3lu^2r\) in \(M\) gives
\[
              n=u^3-r^3-3lu^2r,\qquad K=l^2u^2-lr^2+ur .
\]
Consequently \(v=u/r\) satisfies
\[
          K^3(v^3-3lv^2-1)^2=n^2(l^2v^2+v-l)^3 .
\]
The linear coefficient of the difference is \(-3n^2l^2\ne0\),
so there are at most six choices of \(v\). Each fixes \(r^3\)
and then \(u\). Allowing \(d\mid u\) thus gives only \(A^{o(1)}\)
indices per denominator.

## Conclusion

For fixed \(B\), sum over the finitely many classes of the target,
including the small-prime restrictions. The \(O(1/B)\) bound for the
exceptional proportion has a constant independent of these classes.
The other errors tend to zero uniformly over all pieces of the
scaled intervals. Let \(B\) tend to infinity after taking the limsup
in \(N\). In both assertions the remaining number of distinct
denominators is at least \(A^{(\rho-\delta)/2-o(1)}\), so one can
take \(c=(\rho-\delta)/8\). Equations (2) and (5) give the claimed
upper bounds.

## Verification scope

The Lean files in this group check the following inputs.

* [ReciprocalPhase](Dec29ICNReciprocalPhase.lean) checks the two
  congruences in one progression, the equation and inverse computation
  behind the CRT phase, the differenced rational function and its two
  nonzero pole numerators, and the inequalities between exponents.
* [ReciprocalLocal](Dec29ICNReciprocalLocal.lean) checks the dyadic
  congruence and divisibilities, the four representative calculations
  at three, the tests at five and seven and the limiting chamber values.
* [ReciprocalInverse](Dec29ICNReciprocalInverse.lean) checks the
  obstruction from the inverse equation for integer triples at the
  two classes \(\pm2\bmod9\).
* [ReciprocalCollision](Dec29ICNReciprocalCollision.lean) checks
  the lift at primes of \(d\), recovery from \(j,h\), the necessity
  of a square discriminant and the highest-coefficient nonsquare test.
* [ReciprocalChart](Dec29ICNReciprocalChart.lean) checks the
  reciprocal parameter, the four normalized entries and their level
  and cube identities, the reductions of \(Q'\), and the implication
  from vanishing of both transferred numerators over a field.
* [ReciprocalFiber](Dec29ICNReciprocalFiber.lean) checks the two
  inverse equations for the split chart and the finset bound of six
  for the ratio, assuming the indicated rational relations.

The analytic estimates, sieve, determinant count, passage to exact
denominators and remaining arguments in these two papers are paper
proofs. None of the verifications proves existence of an integral
point at an arbitrary admissible level.
