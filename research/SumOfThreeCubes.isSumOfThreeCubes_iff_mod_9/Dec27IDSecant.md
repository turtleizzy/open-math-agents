# Secants at coprime denominators and a prime abscissa difference

## A sufficient test at the prescribed level

Consider rational points on
\[
         4z^3-3d w^2=4n+d^3,\qquad x+y=-d,\quad x-y=w.          \tag{1}
\]
Fix odd integers \(d,a,c\) with \((3a,c)=1,\ ac\ne0\). Suppose
there are integers \(A,B,C,D\) with
\[
 4A^3-d B^2=27a^6(4n+d^3),\qquad
 4C^3-3dD^2=c^6(4n+d^3).                                    \tag{2}
\]
The points on (1) have \((z,w)\) equal to
\[
                  (A/(3a^2),B/(9a^3)),\quad (C/c^2,D/c^3).
\]
If
\[
                  |Ac^2-3Ca^2|\ \text{is prime to }3acd
                  \ \text{and is a prime number},             \tag{3}
\]
there is an **integral** triple at level \(n\) with \(x+y=-d\).
Both signs of the gap are allowed. The theorem assumes no starting
integral point.
[Lean proof of the test](Dec27IDSecantCriterion.lean) Secant.prime_gap.

The criterion imposes genuine extra conditions on the rational points.
The existence of a suitable pair at every admissible \(n\) is open.

## Why a prime suffices

Put \(T=ac,\ U=Ac^2,\ V=3Ca^2,\ E=Bc^3,\ F=9Da^3,\ m=U-V\). Then
\[
        4U^3-dE^2=4V^3-d F^2=27T^6(4n+d^3).
\]
Both \(E,F\) are odd. Since
\(d((E-F)/2)((E+F)/2)=m(U^2+UV+V^2)\), one of the two half-sums
is divisible by \(m\). Change the sign of \(F\) as necessary to write
\[
         E=s+mr,\quad F=s-mr,\qquad d r s=U^2+UV+V^2=N.
\]
All further arguments need only these equations and the coprimalities,
so composite \(m\) can also work when one half-sum is divisible by \(m\).

Writing \(H=U+V\), define
\[
              Z=d r^2-H,\qquad W=s+2d r^3-3rH.
\]
One has \(4Z^3-dW^2=4V^3-dF^2\) by expansion. In fact this is
the third intersection of (1) with the secant of slope \(2r/(3T)\).
The useful congruences are
\[
\begin{aligned}
 mZ&=-d r F+V(U+2V)=d r E-U(2U+V),\\
 mW&=(m-2d r^2)F+6rV^2=(m+2d r^2)E-6r U^2 .
\end{aligned}
\]
The first expression on each line gives divisibility by \(3a^2,9a^3\)
respectively, and the second by \(c^2,c^3\). Combining and cancelling
\(m\) shows that \(z=Z/(3T^2)\), \(w=W/(9T^3)\) are integers.
The equation at two now gives odd \(w\), so \(x,y\) are integral.
[Prime sign choice](Dec27IDSecantPrime.lean) ·
[Denominator removal](Dec27IDSecantClear.lean) ·
[Secant output](Dec27IDSecantOutput.lean)

## Prescribing both denominators

For arbitrary integers \(a,c\) prime to six and to one another, there are
arbitrarily large **primes** \(d\) such that on the single pair sum
\(-d\) there are arbitrarily negative levels
\[
                         n\equiv3\bmod9,\quad (n,d)=1
\]
satisfying (2) and (3) with gap \(m=-2\). The two rational triples have
exact denominators \(9|a|^3, |c|^3\), respectively, and the integral
output is primitive. Negating all coordinates gives arbitrarily large
positive levels congruent to six modulo nine.
[Lean existence theorem](Dec27IDSecantFamily.lean) Secant.prescribed ·
[Reduced numerators](Dec27IDSecantFull.lean) Family.full.

Choose an arbitrarily large positive prime \(d\) with
\[
             d\equiv -2+9a^4\bmod27a^3,\qquad d\equiv2\bmod c^3.
\]
The class is invertible, and \(d\equiv1\bmod3\). Choose \(V\) in the
simultaneous progression
\[
 \begin{aligned}
       V&\equiv3a^4\bmod 9a^3,\qquad V\equiv2\bmod c^3,\quad V\text{ odd},\\
       0&\equiv3V^2-6V+4\bmod d.
 \end{aligned}
\]
For the last condition take \(V=2/(1-\omega)\) modulo \(d\) with
\(\omega\) a nontrivial cube root of unity. This gives a full progression
\(V=V_0+18T^3d t\) for \(t\in\mathbb Z\).
[Choice of the prime and root](Dec27IDSecantSelect.lean) ·
[Progression](Dec27IDSecantProgression.lean)

Set \(U=V-2,\ r=1,\ s=(3V^2-6V+4)/d\). Then
\[
        A=U/c^2,\quad B=(s-2)/c^3,\quad C=V/(3a^2),\quad
        D=(s+2)/(9a^3)
\]
are integral. Indeed \(d(s+2)=3V^2-6V+4+2d\) is divisible by
\(27a^3\), so even \(3\mid D\). Similarly \(c^3\mid s-2\). Also
\(C\equiv1\bmod3\), and \(D\) is odd. The equality
\[
             27a^6(4C^3-3dD^2)=c^6(4A^3-dB^2)
\]
gives \(c^6\mid 4C^3-3dD^2\). The quotient is \(d^3\bmod4\) by parity.
Thus there is an integer \(n\) satisfying (2), and reduction modulo nine
gives \(n\equiv3\). As \(V\to-\infty\), the identity
\[
               27 T^6(4n+d^3)=4V^3-d(s+2)^2                 \tag{4}
\]
gives \(n\to-\infty\).
[Parameter divisibility](Dec27IDSecantAlignment.lean) ·
[Level](Dec27IDSecantLevel.lean)

The gap \(-2\) gives \((A,3a^2)=(C,c^2)=1\). The equations (2) then
give \((B,9a^3)=(D,c^3)=1\). Odd \(B,D,d\) show that halving to recover
the pair coordinates adds no factor at two. The identity
\(d s=3V^2-6V+4\) gives \((d,V)=1\), then (2) implies \((d,n)=1\).
A common divisor of the output triple must divide \(x+y=-d\) and \(n\).
[Primitivity](Dec27IDSecantPrimitive.lean)

For example \(a=1,\ c=5,\ d=1627,\ V=-6873\) gives
\[
           (A,B,C,D)=(-275,697,-2291,9681),\quad
           n=-1084808598=-2\cdot3\cdot47\cdot419\cdot9181.
\]
The rational triples have denominators \(9,125\). The secant returns
\((-755,-872,205)\). [Lean example](Dec27IDSecantFull.lean) checks
existence from (2) and (3). The factorization here is a calculation
on paper.

## Avoiding all fourth powers

The following extension is on paper. For each fixed \(a,c,d\) and each
chosen progression above, a positive lower proportion of the parameters
give fourth-power-free levels. Thus no unbounded fourth-power factor is
needed, and the [repeated slope obstruction](Dec27IDMoment.md) applies
to any attempt to realize those levels by that different construction.

Let \(N=3V^2-6V+4\). By (4), the polynomial for \(108 d T^6 n\) is
\[
             P(V)=4dV^3-(N+2d)^2-27d^4 T^6.
\]
It has no repeated roots. Indeed \(P'/12=dV^2-(V-1)(N+2d)\). At a
common root, multiply \(P\) by \((V-1)^2\), use the derivative relation,
and cancel \(d\). The common root would satisfy
\[
                 (V-1)^2(4V^3-27d^3 T^6)-d V^4=0.
\]
The two integer polynomials reduce modulo \(d\) to \(-N^2\) and
\(4(V-1)^2V^3\), which are coprime. They retain their degrees, so a
common nonconstant factor is impossible by Gauss's lemma.

We check that no prime forces a fourth-power factor.

* At \(3\) the residue is fixed modulo nine, and \(d\nmid n\).
* At \(p\mid a\), \(p>3\), one has \(p\mid C\). As \(t\) varies,
  \(D(t)-D(0)\equiv-12c^3 t\bmod p\). Choose \(D\equiv0\), giving
  \(4n\equiv-d^3\ne0\bmod p\).
* At \(p\mid c\), \(p>3\), one has \(p\mid A\) and
  \(B(t)-B(0)\equiv108a^3 t\bmod p\). Set \(B\equiv0\) and argue
  as in the preceding case.
* At \(2\), increasing \(t\) by two increases \(V\) by \(4L\) with
  \(L=9T^3d\) odd. The difference of the two \(N\)'s is
  \(24L(V-1+2L)\), a multiple of 16. Thus the square term in \(P\)
  changes by a multiple of 32. The cubic term changes by \(16\bmod32\),
  so \(n(t+2)-n(t)\equiv4\bmod8\).
* At all other primes \(p\), the quartic in \(t\) has unit leading
  coefficient modulo \(p\) and \(p\ge5\), hence some value is a unit.

For each prime the condition is periodic, since the denominator of the
polynomial is fixed. Outside finitely many primes the quartic is separable
modulo \(p\) and has at most four roots modulo \(p^4\), by simple lifting.
The product of the local allowed proportions is positive, since
\(\sum_p4/p^4<\infty\). The finite products give exact densities by CRT.
For \(1\le |t|\le X\) of the sign making \(V\) tend to minus infinity,
one has \(|n|\ll X^4\). Hence a prime fourth power dividing \(n\ne0\)
has \(p\le C X\) for a constant \(C\). Primes larger than \(Y\), with
\(Y\) beyond the exceptional primes, exclude at most
\[
                     4X\sum_{p>Y}p^{-4}+4\pi(CX)
\]
parameters. Here \(\pi(CX)=o(X)\), for one may bound the upper density of
the primes by \(\prod_{p\le y}(1-1/p)\) for each fixed \(y\), and its
reciprocal is at least \(\sum_{k\le y}1/k\). Sending \(Y\) to infinity
proves the claim.
