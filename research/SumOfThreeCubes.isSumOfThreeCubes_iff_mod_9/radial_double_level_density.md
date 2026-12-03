# The levels admitting an integral radial double have density zero

Let \(\mathcal D\) be the nonzero integers \(n\) for which a smooth radial plane of \(x^3+y^3+z^3=n\), marked by a rational boundary flex, has an integral nontorsion point equal to \([2]P\) for a rational point \(P\). Then \(\#\{n\in\mathcal D:|n|\le X\}=o(X)\). Even among prime levels the relative density is zero. Nevertheless, infinitely many explicitly represented prime levels can be certified to have no integral radial double using four fixed congruences. The theorem concerns every choice of plane and all possible rational denominators of the half. The last-multiplication restrictions apply to any sequence that ends in a nontrivial elliptic multiplication. [Single-index arithmetic](radial_integral_multiple_parameters.md)

## The two integer identities

Let \(S=x+y,\ W=x-y,\ z=z\) refer to the **integral output**, and let \(r=a/b\), \(b>0\), be the reduced parameter \(1-(x_P+y_P)(x_P-y_P)^2/n\) of its half. Put
\[
  s=2a+b,\quad f=a^2+4ab+b^2,\quad B=b-a,\quad D=b+3a.
\]
Then \(b\mid n\), \(s^3\mid9n\) and, with \(m=n/b\),
\[
      s^3 S W^2=m f^2,\qquad s^3(S^3+4z^3)=m D B^3.
\]
The first identity and divisibilities follow from the doubling formula and \(\gcd(f,b)=1\). The second follows from \(S^3+4z^3+3SW^2=4n\) and \(4bs^3-3f^2=DB^3\). The quantities \(s,f,S,W,B,D\) are nonzero. A zero of \(s,B,D\) is a torsion or pole parameter, \(f\) has no rational root, and \(S W=0\) forces a boundary or two-torsion output. [Cleared identities, excluded residues and prime example](RadialDoubleLevelSieve.lean) · [Exact denominator theorem](RadialIntegralHalfParameters.lean)

Two divisibility restrictions give the density result.

* If \(q\nmid6s\) is a prime with \(v_q(m)=1\), the first identity gives \(v_q(S)\equiv1\pmod2\), hence \(q\mid S\). If \(q\nmid DB\), the second gives \(v_q(S^3+4z^3)=1\). Reduction first forces \(q\mid z\), and then both summands are divisible by \(q^3\). Therefore \(q\mid DB\).
* Let \(q\nmid6m\) be a prime at which 2 is a noncube. It cannot divide \(B\). Otherwise \(a=b\ne0\bmod q\) by primitivity, and \(s=3b,\ f=6b^2\) are units. The first identity makes \(S\) a unit. The second gives \(S^3+4z^3=0\bmod q\), forcing \((-2z/S)^3=2\bmod q\). Even if \(q\mid m\), the same exclusion holds provided \(q^3\nmid n\). Indeed the valuation of a nonzero \(S^3+4z^3\) is \(3\min(v_q(S),v_q(z))\) by anisotropy. At \(q\mid B\), \(D=4b\bmod q\) is a unit. The second identity forces \(3\mid v_q(m)\), and \(q^3\nmid n\) then gives \(v_q(m)=0\), the case already excluded.

## Counting the possible levels

It suffices to take \(n>0\) by negation. Write \(n=u v\) with \(u\) squarefree, \(\gcd(u,v)=1\), and \(v\) the product of all prime powers of exponent at least two in \(n\). The upper density of \(n\) with \(v>V\) is at most \(\sum_{v>V,\ v\ \mathrm{squarefull}}1/v\), which tends to zero. Every squarefull integer is of the form \(r^2 h^3\) with \(h\) squarefree, so the series converges.

Fix \(v\). Only finitely many \(s\) are possible since \(s^3\mid9uv\) and \(u\) is squarefree and coprime to \(v\). For one such \(s\), write \(m=c d\), extracting into \(c\) every prime power supported on \(6sv\). This leaves a squarefree \(d\) and boundedly many \(c\) depending on \(v,s\). By the first restriction,
\[
          d\mid (3b-s)(3s-b)=4BD .
\]
There are at most \(2^{\omega(d)}\) possible residues of \(b\) modulo \(d\), since each factor is linear and \(3\nmid d\). Also \(d\ll_s b^2\) and \(b d\le X\), so \(d\ll_s X^{2/3}\). For a cutoff \(Y\), the number of eligible levels with \(d>Y\) is bounded by
\[
 \sum_{Y<d\ll_s X^{2/3}}2^{\omega(d)}
       \left(\frac{X}{d^2}+1\right)
 \ll_s X\sum_{d>Y}\frac{\tau(d)}{d^2}
       +X^{2/3}\log(2X).
\]
For each of the finitely many \(d\le Y\), \(m=c d\) is fixed. The second restriction forbids \(3b\equiv s\bmod q\) at every \(q\nmid6ms\) where 2 is a noncube. These primes have density \(1/3\) among the primes. They correspond to the two 3-cycles in the splitting field of the irreducible cubic \(T^3-2\), whose nonsquare discriminant gives group \(S_3\). Their reciprocal sum diverges. Applying CRT to larger finite subsets shows that the upper density of the allowed \(b\) is at most \(\prod_q(1-1/q)=0\). The same holds for \(n=bm\) with this fixed \(m\). Taking \(X\to\infty\), then \(Y\to\infty\), and finally \(V\to\infty\) proves the claim. [Chebotarev's theorem, Milne, §VIII](https://www.jmilne.org/math/CourseNotes/CFT.pdf)

Combined with the fixed cube-part finiteness theorem for indices at least three, this gives density zero for levels admitting **any** integral nontorsion radial multiple of index at least two. For \(n=n_0t^3\), the levels with \(t>T\) contribute at most \(X\sum_{t>T}t^{-3}\) up to \(X\). For the finitely many \(t\le T\) there are finitely many levels admitting an index at least three. Thus, for almost every admissible level, a nonintegral rational triple cannot first enter the integral locus by a sequence consisting entirely of radial multiplications. To see that torsion adds at most a density-zero set of levels, omit cubes and the levels \(-6r^3\) for integral \(r\). On a noncube level every rational point of order three lies at infinity. Order six would require nonidentity rational boundary three-torsion, so the plane has total zero, together with a rational point of order two of the form \((r,r,-2r)\). Its level is \(-6r^3\), which forces \(r\) integral. All other affine torsion points have order two and their affine multiples equal the starting point. Finally, \([-1]\) interchanges the two undistinguished coordinates and preserves the denominator. [Global index bound and exceptional levels](radial_cubefree_terminal_indices.md) · [Rational torsion classification](radial_rational_torsion.md)

## Represented primes that pass none of the doubling tests

For \(n=p>5\) prime, \(b=1\) or \(p\), and \(s\in\{-3,-1,1,3\}\). For \(b=1\), the possibilities are \(a=-2,-1,0,1\). At \(a=1\) the input is a torsion parameter. At the other three, no prime above five divides \(6sBD\), while \(v_p(m)=1\) would require \(p\mid BD\). Thus \(b=p\) and \(m=1\). For each possible \(s\), eligible primes \(p\) exclude \(3p=s\bmod q\) for all noncube primes \(q\nmid6s\). Applying the prime number theorem in each fixed arithmetic progression and then increasing the finite set of \(q\)'s, their relative upper density is at most \(\prod_q(1-1/(q-1))=0\). The union over the four \(s\)'s still has relative density zero. [Prime distribution in arithmetic progressions, Kedlaya, Chapter 4](https://kskedlaya.org/ant/chap-primes-in-ap.html)

For an explicit class, take \(p\equiv3072\bmod63973\), where \(63973=7\cdot13\cdot19\cdot37\). The successive prime factors force \(3p\equiv-3,-1,1,3\), respectively. At each modulus 2 is a noncube. Consequently every prime in this class above five has no integral nontorsion radial double. Among these primes \(12605753=(-221)^3+225^3+229^3\) gives a checked integer example.

Infinitely many represented primes occur in this class. The form \(F(x,y)=x^3+y^3+(x+2y)^3=2x^3+6x^2y+12xy^2+9y^3\) is irreducible. A rational projective zero would give a rational point on the Fermat cubic of exponent three, whose only rational points are the three permutations of \([1:-1:0]\). None is on \(z=x+2y\). At \(7,13,19,37\), respectively, choose \((x,y)=(1,6),(0,4),(0,10),(1,3)\). The values \(F(x,y)\) are \(6,4,13,1\) modulo these primes, exactly the desired nonzero residues. Away from the modulus the endpoint coefficients 2 and 9 are coprime, so the translated two-variable lattice has no fixed prime divisor. The theorem of Heath-Brown and Moroz gives arbitrarily large prime values of \(F\) on this lattice. These primes have an integer triple and no integral radial double on any marked plane. The density and the use of the prime-values theorem are paper arguments. [Heath-Brown and Moroz, Theorem 2](https://ora.ox.ac.uk/objects/uuid%3Af9bbed32-c170-427e-b683-8fd72a426827/files/m98f5c889f0f41496bdbd5f3cfca2b711#page=2)
