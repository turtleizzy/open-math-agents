# The rotating conic and the free sextic have incomparable images

Consider primitive integer triples with odd level
\(n=x^3+y^3+z^3\) divisible by three exactly once. Write \(m=x+y\)
and \(v=x-y\). For each ordering of the triple consider the two tests

* [Free sextic](Dec26SexticImage.md), with \(s=-m,\ r=v\)
  \[
       U^3+\frac{z}{m}UV^2-\frac{v}{3m}V^3=-n,\qquad U,V\in\mathbb Q.
                                                               \tag{1}
  \]
* [Rotating conic](Dec26RSRotation.md), allowing any norm-one angle
  \[
       p^2=m(n-u^3),\qquad 3T^2+4(n-u^3)z+u^4+8nu=0,
             \qquad u,T,p\in\mathbb Q.                        \tag{2}
  \]

The three entries are units of the same sign modulo three, by reducing
modulo nine. Thus \(m\ne0,\ 2s^3+9n\ne0\) and \(n\) is a noncube,
so both image criteria apply.

**Proposition.** Each test admits a Zariski dense set of projective
directions of such triples failing the other test in **every ordering**.
Each construction gives infinitely many levels. Where (2) is the
successful test we can even require the initial pair before rotation
to be integral.

These are assertions about individual triples. There is no claim that
either test misses a whole level. The [Lean file](Dec26RSCompare.lean)
checks both examples with integral initial pair in (2), and the algebraic
step in the construction for (1).

## 1. The conic can avoid the binary cubic at two primes

Use
\[
         105=(-7)^3+8^3+(-4)^3,\qquad u=-4,\ T=44,\ p=13.
\]
This is the integral rotation in
[the exact family](Dec26RSRotationExact.md). For each cyclic ordering
there is a prime \(\ell\) such that
\(3mX^3+3zXY^2-vY^3\) has no projective zero modulo \(\ell\).
The leading coefficients are nonzero, and the lists give the values
at \(Y=1,\ X=0,\ldots,\ell-1\) reduced modulo \(\ell\).

| \((m,v,z)\) | \(\ell\) | values |
|---|---|---|
| \((1,-15,-4)\) | 7 | \(1,6,1,4,5,1,3\) |
| \((4,12,-7)\) | 5 | \(3,4,2,4,2\) |
| \((-11,3,8)\) | 5 | \(2,3,1,3,1\) |

Every nonzero rational value of this form has valuation divisible by
three, by scaling the two arguments until their minimum valuation
is zero. But \(-3mn\) has valuation one. Interchanging the first two
entries only negates \(v\), absorbed by changing the sign of \(Y\).
These obstructions persist when the triple is congruent to a unit
multiple of the original one modulo \(5^2 7^2\).

In §1 of [the exact family](Dec26RSRotationExact.md), use the first
recurrence near \(-A\) also at 5 and 7. Then \(b/a\) is arbitrarily
close to \(-15\) at those primes, with \(a\) a unit. Use the second
recurrence near \(B\) at the same primes, so \(r/s\) is close to
\(-4a\), with \(s\) a unit. Consequently the primitive triples
\[
             \big(s(a+b)/2,\ s(a-b)/2,\ r\big)
\]
are congruent to \(as(-7,8,-4)\) at the stated precision. The proof
of density and unbounded levels is unchanged. The additional conclusion
there about \(2^k\) distinct pair sums congruent to the exact sum modulo
any prescribed \(M\) also persists upon keeping these neighborhoods
at every recurrence.

## 2. The binary cubic can avoid the conic at two

At any odd integral level a solution of (2) must have \(v_2(u)>0\),
including \(u=0\) by convention. Indeed for \(v_2(u)\le0\) divide
the second equation by \(u^4\). The term \(4(n-u^3)z/u^4\) is
divisible by eight, using \(n\) odd in the case \(v_2(u)=0\).
The term \(8n/u^3\) also vanishes modulo eight. This would require
\(3(T/u^2)^2=-1\bmod8\), impossible even over \(\mathbb Q_2\).
Thus \(n-u^3\) is a unit at two and \(v_2(m)\) is even.
When all three entries are congruent to the same odd number modulo four
this excludes (2) in all orderings.

For instance \(3=1^3+1^3+1^3\) works in (1) with \((U,V)=(-1,2)\).
To vary it put
\[
             x=1+r,\quad y=1-r,\quad z=t,\qquad (U,V)=(-1,b)
\]
initially over the rationals. Then (1) is equivalent to
\[
              (36r-b^3)^2=(-6t)^3-18b^2(-6t)+b^6-216 .          \tag{3}
\]
At \(r=0,\ t\ne0\) this gives \(b^2=2(1+t^3)/t\), the elliptic curve
\[
         Y^2=X^3+8,\qquad X=2/t,\quad Y=2b/t .
\]
Its point \((2,4)\) has infinite order because the double has
abscissa \(-7/4\). We use
[Nagell–Lutz](https://math.mit.edu/~poonen/papers/elliptic.pdf#page=11).
Take rational points approaching \((2,4)\) at two, three and the real
place, by recurrence in the compact product of these local groups as
in [the exact family](Dec26RSRotationExact.md). Thus there are infinitely
many distinct \(b\) with solutions \(t=t_0\) close to \(b=2,t_0=1\)
in this product. A fixed \(b\) allows only finitely many \(t_0\).

For each such \(b\) use
\[
         Y^2=X^3-18b^2X+b^6-216,\qquad A_b=(-6t_0,-b^3).
\]
At \(b=2,t_0=1\) the cubic is nonsingular and the abscissa of
\(2A_b\) is \(273/16\). Sufficient closeness at two retains
nonsingularity and a nonintegral abscissa at two. If \(d\) is the
odd reduced denominator of \(b\), the change
\(X'=d^2X,\ Y'=d^3Y\) makes both coefficients integral, preserving
this nonintegrality. Hence \(A_b\) has infinite order.
Apply the same recurrence near \(A_b\), now setting \(t=-X/6\)
and \(r=(Y+b^3)/36\).

There are infinitely many rational points of (3) for each selected
\(b\), arbitrarily close to \(r=0,t=t_0\) at the same places.
After restricting at two and three, a common denominator prime to six
clears all three entries of \((1+r,1-r,t)\). Dividing by their gcd
still gives three entries congruent to the same odd number modulo four
and to the same unit modulo three. This yields odd levels of
three-adic valuation one, with the required failure of (2).
Equation (1) persists by scaling \(U,V\) by the same factor as the
triple. The normalized level \(2+6r^2+t^3\) stays bounded away from
zero at the real place and the primitive scaling factors are unbounded.
Indeed with bounded scale and bounded normalized entries only finitely
many integer triples could occur.

In the affine chart \(x+y=2\) of the projective plane, the cubics
(3) are irreducible by nonsingularity and pairwise distinct for
distinct \(b\) by the coefficient of \(r\). A polynomial vanishing
on all the directions would have infinitely many irreducible factors,
since it vanishes at infinitely many points on each cubic.
This proves the proposition.
