# Choosing an integral return for a prescribed pair

Fix two numerators \(A,B\) of a primitive denominator-three representation, with \(3\nmid AB\) and \(D=(A^3+B^3)/27\in\mathbb Z\). The free coordinate is the integer \(w\), so the level is \(w^3+D\). The constructions below select \(w\) using the prescribed pair. For an already specified \(w\), each chart also gives an exact square test.

For proposed integral coordinates write \(h=x+y,d=z-w,V=x-y,T=z+w\). The governing identity is
\[
 4D=h^3+d^3+3hV^2+3dT^2.
\]
One recovers \(x=(h+V)/2, y=(h-V)/2, w=(T-d)/2, z=(T+d)/2\) when the two parities match. [Kernel-checked identity](Dec26DescentPairShift.lean)

## The exceptional two-cube residuals

Write \(A+B=9s, U=A-B\), with \(3\nmid sU\). Then \(4D=sU^2+27s^3\). Suppose \(D\equiv\pm4\pmod9\). Every decomposition of \(D\) into four signed integer cubes consists of four units with the same signed cube residue. It gives a hard level \(w^3+D\) when one of the four coordinates is taken to be \(-w\). For general integers in these two classes the four-signed-cubes problem is open. Here the prescribed rational pair gives an additional condition on \(D\). [Cohen, §6.4](https://swc-math.github.io/aws/2006/06CohenExtract.pdf#page=44)

On the chart \(h=2s,d=-s\), the criterion is the real quadratic norm
\[
 N=(U^2+20s^2)/3,\qquad T^2-2V^2=-N .
\]
This gives infinitely many integral returns for the same prescribed pair **if and only if** every prime \(p\equiv3,5\pmod8\) dividing \(N\) has even valuation. For the additional requirement that \(w\) itself be prescribed, set \(T=2w-s\) and test whether \((3T^2+U^2+20s^2)/6\) is the square of an even integer. The output is
\[
 (s+V/2,\ s-V/2,\ w-s).
\]
In particular the free coordinate differs by the fixed integer \(s\) from an output coordinate. [Lean return, Pell recurrence and hard residues](Dec26DescentPairShift.lean)

For the equivalence, \(\mathbb Z[\sqrt2]\) is norm Euclidean, since rounding the two coefficients of a quotient to the nearest integers gives absolute error norm at most \(1/2\). The inert primes are precisely those in classes 3 and 5 mod 8. Their norm valuations must be even. Factorization gives a norm for all the other prime powers, including two, and the unit \(1+\sqrt2\) gives either sign. The integrality parities are automatic: for odd \(s,U\), \(-N\equiv1\pmod8\) forces \(T\) odd and \(V\) even. For even \(s,U\), divisibility of \(-N\) by four forces both even. There is no further congruence to check at three, since \(D\equiv\pm4\) forces the four signed unit cubes as soon as the integral identity holds. Multiplication by powers of \(3+2\sqrt2\) supplies unbounded \(|T|\), hence infinitely many different \(w\).

This criterion succeeds on many prescribed differences even at the one fixed pair sum \(A+B=9\). Its seed is \((U,T,V)=(13,3,6)\), with \(D=49\), old pair \((11,-2)\), \(w=2\), and integral output \((4,-2,1)\) at 57. Keep \(T=3\) and use the independent Pell equation \(U^2-6V^2=-47\), multiplying by powers of \(5+2\sqrt6\) which act identically modulo 18. Infinitely many \(U\equiv13\pmod{18}\) give the required hard residual. For each \(U\) the first Pell group supplies infinitely many \(w\). These residuals occupy infinitely many rational cube classes. Fixing an integer cubefree representative \(d\) would give \(U^2+27=4d b^3\) with integer \(b\), a smooth genus-one affine curve with finitely many integer points by Siegel. [Silverman, Chapter IX](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf)

More quantitatively, for every \(\epsilon>0\) there are \(\gg_\epsilon H^{1-\epsilon}\) different positive \(U\le H\) giving such a return at this prescribed pair sum. Consider the ternary quadratic form \(q=U^2+3T^2-6V^2\). It is anisotropic over the rationals: an integral zero forces \(3\mid U\); dividing by three then forces \(3\mid T,V\). Thus the integral automorphism group on the upper sheet of the real hyperboloid \(q=-20\) is a cocompact hyperbolic lattice; imposing identity modulo 18 gives a finite-index subgroup with the same property. Its orbit of the seed is a bounded-distance net in the hyperbolic plane. A ball of radius \(R-O(1)\) has area \(\asymp e^R\), and is covered by bounded-radius balls centered at orbit points in the ball of radius \(R\). The coordinates of those points have size \(O(e^R)\) by the hyperboloid model. We obtain \(\gg H\) integral triples bounded by \(H\), all equivalent to the seed modulo 18. For fixed \(U\), the number of choices of \(T,V\) of that height is \(O_\epsilon(H^\epsilon)\). Indeed an element of absolute norm \(N\) divides the integer \(N\) in \(\mathbb Z[\sqrt2]\), giving \(O_\epsilon(N^\epsilon)\) choices of principal ideal by the divisor bound; the two real embeddings then give \(O(\log H)\) possible powers of a fundamental unit per ideal. We may take absolute values of \(U\) since changing its sign just interchanges \(A,B\); the two resulting signs have the same cubed sum. The implied constants apply to this one pair sum. [McMullen, Theorem 6.8](https://people.math.harvard.edu/~ctm/home/text/class/harvard/275/24/html/base/ergodic/course.pdf#page=78)

A basic restriction separates this construction from an affine progression identity. For fixed unit \(s\), no four rational affine functions of \(U\) can sum in cubes to \((sU^2+27s^3)/4\) identically and have one integral specialization of residue \(\pm4\pmod9\). Center at that specialization and write the functions as \(b_i+a_i L\); the \(b_i\) are all units of the same sign mod 3. If \(m=\min_i v_3(a_i)\), the four normalized slopes \(3^{-m}a_i\) sum to zero in cubes. Their number of units must be two or four, since one or three signed unit cubes cannot sum to zero mod 9. Hence \(\sum b_i(3^{-m}a_i)^2\) is a unit. The quadratic coefficient of the sum has valuation \(1+2m\), but the target's quadratic coefficient \(s/4\) has valuation zero. This rules out rational affine rules even on arbitrary nonconstant progressions by rescaling the variable back.

A finite menu of two prescribed pair sums cannot cover a positive density of the progression \(U\equiv13\pmod{18}\), even with free \(w\). At \(s=1\) a successful pair of sums \(h,d\) must satisfy \(h\equiv d\equiv-1\pmod3\). The field \(K=\mathbb Q(\sqrt{-hd})\) is inert at three while \(F=\mathbb Q(\sqrt{h^3+d^3-27})\) splits there or is trivial. The radicands are nonzero units and the fields are distinct. Chebotarev thus supplies a positive density of odd primes \(p\nmid 6hd(h^3+d^3-27)\) split in \(F\) and inert in \(K\). The equation \(3hV^2+3dT^2=U^2-(h^3+d^3-27)\) cannot hold at any such prime where the right side has valuation one, since the binary quadratic form is anisotropic modulo \(p\). Each prime forbids \(2(p-1)\) classes modulo \(p^2\), coming from its two simple roots. CRT for the finite sieves, followed by divergence of the reciprocal primes in this Chebotarev class, gives zero density. Taking a finite union preserves zero density. This is compatible with the near-linear lower bound above.

## Every paired residual of valuation one

Suppose \(A+B=27c\) and \(3\nmid cU\). Then \(4D=729c^3+3cU^2\) and \(D\equiv\pm3\pmod9\). Every such prescribed pair has an explicitly selectable \(w\equiv0\pmod3\) with a global integral return. The existence of some \(w\) also follows from Demjanenko's four-cube theorem, since in these classes precisely one of the four cubes is zero mod 9. The formulas here specify the shifts and do not require a four-cube search.

First divide the pair by its largest common power of two, and scale both \(w\) and the three output coordinates back at the end. For the normalized pair, choose \(h=-c,d=ce^2\), reducing the problem to
\[
 (eT)^2-V^2=U^2+(730-e^6)c^2/3 .
\]
For odd \(c\), \(U\) is odd. Set \(e=2,N=U^2+222c^2\equiv7\pmod8\), take \(V=(N-1)/2\), and \(T=\epsilon(N+1)/4\) with \(\epsilon=\pm1\) chosen congruent to \(-c\) mod 3. The difference-of-squares identity holds, \(V\) is odd, \(T\) is even and \(w=(T-4c)/2\) is divisible by three.

For even \(c\), put \(C=c/2\), \(u=U/2\). The two numbers have opposite parity because the normalized old numerators are odd. Set \(e=1\), \(N'=u^2+243C^2\) odd, \(V=N'-1\), and \(T=\epsilon(N'+1)\), choosing \(\epsilon\equiv C\pmod3\). The even values \(T,V\) give \(w=(T-c)/2\) divisible by three. In both cases the integral output is \(((-c+V)/2,(-c-V)/2,w+ce^2)\). For fixed \(w\) it is still necessary to check the displayed norm or look for a different shift. [Lean identities](Dec26DescentPairShift.lean)

The norm criterion, integral formulas, and congruences give sufficient tests at an originally prescribed level. The existence and counting results with a selectable \(w\) do not remove that remaining condition.
