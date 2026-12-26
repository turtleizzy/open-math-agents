# Two simultaneous localizations of a rational pair, with an integer coordinate

There are \(\gg X^{1/3}\) different integers \(z\), \(2X^{1/3}<|z|\le 3X^{1/3}\), such that for each such coordinate there is a rational pair \(x,y\) satisfying
\[
                     n=x^3+y^3+z^3
\]
with both entries of that pair integral at both of the indicated primes, for all but \(o(X)\) admissible \(0<|n|\le X\) in each row. The implied constants are absolute. The pair and the coordinate may differ from one row to another.

| Primes | Additional conditions on \(n\) |
| --- | --- |
| \(2,7\) | \(7\nmid n\) |
| \(3,7\) | \(7\nmid n,\ 9\nmid n\) |
| \(2,3\) | \(9\nmid n\) and either \(n\) odd or \(v_2(n)=4\) |

Here admissibility means \(n\not\equiv4,5\bmod9\). In the last row one can also take \(v_2(n)=3j\) or \(3j+4\) for any fixed \(j\ge0\), at a cost of \(2^{-j}\) in the lower bound, by applying the row to \(n/8^j\). In every row the slice at this same coordinate has algebraic rank one and an integral affine pair over every \(\mathbb Z_p\). Each counted coordinate has infinitely many distinct rational pairs retaining the two prescribed integral localizations.

The theorem uses [finiteness of Tate–Shafarevich groups over the rationals](Dec26IntegerCoordinateBSD.md) as an **external theorem** to pass from Selmer groups to rational points. The Selmer counts and analytic transfer are paper deductions. The conditional counting inequalities and local lifting steps linked below have Lean checks. This argument does not make the three promises simultaneous, bound the other denominator primes, or give a conclusion for a prescribed individual \(n\).

## Two local images

Take \(E_D\) to be the plane Fermat cubic \(x^3+y^3=D\) with origin \([1:-1:0]\), equivalently \(Y^2=X^3-432D^2\), with \(D>0\). We use the following quotients of \(E_D(\mathbb Q_p)/2E_D(\mathbb Q_p)\).

* At 3 take the full quotient when \(D\equiv\pm2\bmod9\). Its order is two. There is exactly one nonzero rational 2-torsion point locally, since \(D/2\) has exactly one cube root in \(\mathbb Q_3\).
* At 7 take the full quotient when \(D\equiv\pm2\bmod7\). Its order is four. There are three local cube roots of \(D/2\).
* At 2 the full quotient has order four for \(v_2(D)=1\), and order two for \(v_2(D)=0,2\). Use that every odd unit has exactly one dyadic cube root. At the valuation 1 there is also an order-two quotient described below.

Indeed the nonidentity 2-torsion points have \(x=y\). The other two flexes at infinity, when rational, are of order three. The local index formula for doubling multiplies the local 2-torsion size by two at 2 and leaves it unchanged at odd places, as in [Alpöge–Bhargava–Shnidman, §5](https://arxiv.org/pdf/2210.10730#page=37).

A nonzero image in the full quotient forces both coordinates to be integral at an odd prime. At 2 it permits at most one factor of two in the common denominator. Here is an elementary verification valid even at bad reduction. The coordinates of a rational pair have equal reduced denominators \(d\), by taking denominators of \(x^3=D-y^3\). Put \(r=x d\). At a pole at an odd prime \(q\) solve
\[
               ru(2-Du^3)=d(2Du^3-1)
\]
by lifting \(u=0\bmod q\), since the derivative is \(2r\) there. When \(4\mid d\), put \(u=2v,\ d=4k\), and lift
\[
             rv(1-4Dv^3)=k(16Dv^3-1)
\]
from \(v=k\bmod2\). For the resulting small \(u\), put \(a=1/u,\ b=y(Du^3-2)/(1+Du^3)\). Direct calculation gives \(a^3+b^3=D,\ a^3\ne b^3\) and
\[
       x=\frac{a(a^3+2b^3)}{a^3-b^3},\qquad
       y=-\frac{b(2a^3+b^3)}{a^3-b^3}.
\]
These are the third intersection of the tangent at \((a,b)\) with the cubic, hence the original point is minus a double. This proves the assertions and shows that scaling both coordinates by 2 clears every allowed dyadic pole. [Hensel and tangent certificate](Dec26Image63Half.lean) · [Simultaneous denominator bounds and scaling](Dec26Image63TwoLocal.lean)

For \(v_2(D)=1\) or \(2\), we can instead demand a nonzero class already in the order-two **reduction quotient** at 2. Use
\[
       Y_0^2=X_0^3-27(D/2)^2,\quad
       X_0=\frac{3D}{x+y},\quad Y_0=\frac{9D(x-y)}{2(x+y)} .
\]
For a dyadically integral pair both entries are odd. At a pole of order \(j>0\), multiplying the entries by \(2^j\) again gives two odd units. Thus \(v_2(x^2-xy+y^2)=-2j\) where \(j=0\) in the integral case, so \(v_2(X_0)=-2j\). All local points reduce to smooth points of this model. The origin and every pole reduce to infinity, whereas an integral point reduces to the unique point with \(X_0=1\) over \(\mathbb F_2\). For the other geometric points at infinity of the plane cubic, \(\mathbb Q_2\) does not contain \(\mu_3\). The smooth reduction group has order two and reduction is onto by Hensel lifting. This gives the required quotient, and a nonzero image forces integrality before scaling.

## The two-place Selmer count

Use a fixed acceptable congruence family in the sense of [ABS, Definition 5.2](https://arxiv.org/pdf/2210.10730#page=36) with negative root number, and prescribed quotient orders \(A,B\) of the type just described. Take either \(A=4,B=2\) or \(A=B=4\). Discard the exceptional parameters \(D\) for which \(D/2\) is a rational cube. There are \(O(X^{1/3})\) up to \(X\), and all their curves are isomorphic. Write \(m\) for the full 2-Selmer size and \(a,b,c\) for the sizes of the two kernels and their intersection. The averages on every fixed positive interval \([uX,vX]\), \(0<u<v\), are
\[
          \overline m=3+o(1),\quad
          \overline a=1+2/A+o(1),\quad
          \overline b=1+2/B+o(1),\quad
          \overline c=1+2/(AB)+o(1).
\]

For clarity these last local variants follow directly from the proof of [ABS, Theorems 5.3–5.4 and (5.2)](https://arxiv.org/pdf/2210.10730#page=37). In the count of nonidentity Selmer elements modify the local orbit weight at each specified place by keeping exactly the classes in the chosen kernel. The sum in (5.2) is over all local Kummer classes with equal summands. For the full quotient only the zero class remains. For the reduction quotient just half the classes remain. These restrictions are locally constant on the nonsingular invariant locus. Indeed on small parameter neighborhoods the ratios of parameters are local unit cubes, so scaling identifies the local curves, their Kummer images and the reduction kernels. In the orbit parametrization a fixed nonsingular orbit is open in its invariant fiber by the local inverse function theorem, since the stabilizer is finite and the orbit has the dimension of the fiber. Equivalently one can combine the group action with scalar multiplication on the representation, varying the nonzero degree-six invariant through a neighborhood. This scalar change identifies the cubic twists by unit scaling and preserves the selected kernel. Thus the weights at these finitely many places still satisfy the congruence condition. The changed Euler factors multiply, and the identity element always contributes one. For positive parameters and intervals use the [one-sided real-orbit count and subtraction](cube_shift_rank_density.md).

By parity and the external rank input \(m=2\) or \(m\ge8\). On \(m=2\) the nonzero class is realized by a rational point because the rational rank is odd. Put \(G=1\) if \(m=2,\ a=b=1\), and zero otherwise. The number of elements with both images nonzero is \(m-a-b+c\). For \(B=2\) this is at most \(m/2\), so
\[
               m-a-b+c\ \le\ G+\tfrac23(m-2).
\]
For \(B=4\) it is at most \(3m/4\), giving \(m-a-b+c\le G+(m-2)\). [Pointwise and aggregate inequalities in Lean](Dec26Image63Mass.lean)

For \(A=4,B=2\) the mean left side is \(3/4+o(1)\) and the lower proportion with \(G=1\) is at least \(1/12\). For \(A=B=4\) the corresponding numbers are \(9/8\) and \(1/8\). Every successful curve therefore has rank one and a rational point with both prescribed images nonzero. All odd multiples of this point retain the images. It has infinite order because the global rational 2-torsion vanishes. The origin is the sole rational point at infinity on the plane model.

## Choice of the slice

Put \(m_0=sn\) for a sign \(s\) and take \(v>0\) integral. Write
\[
      H=m_0+v^3,\qquad D=H/L^3,\qquad z=-sv .
\]
A pair on \(E_D\) is multiplied by \(sL\) to give the desired companions. We take \(L=1\) or \(2\). The following choices force the needed dyadic valuations on a fraction at least \(1/32\) of the residues \(v\bmod32\).

* For \(3,7\), make \(H\) odd and use \(L=1\).
* For \(2,3\), take \(v_2(H)=4,\ L=2\). For odd \(n\) choose \(v^3\equiv16-m_0\bmod32\) using bijective cubing on odd units. If \(v_2(n)=4\), take \(4\mid v\). Thus \(v_2(D)=1\). Use the full dyadic quotient of order four and clear the possible dyadic pole by \(L\).
* For \(2,7\), if \(v_2(n)=1,2\), take even \(v\) and \(L=1\), using the order-two reduction quotient. Otherwise take \(v_2(H)=3,\ L=2\). For odd \(n\) use \(v^3\equiv8-m_0\bmod16\). For \(8\mid n\) take \(v\equiv0\) or \(2\bmod4\) according as \(m_0\equiv8\) or \(0\bmod16\). Here \(D\) is odd and we use the full order-two quotient.

Choose \(D\bmod9\) as follows.

| \(v_2(D)\) | \(9\nmid n\) | \(9\mid n\) |
| --- | --- | --- |
| \(0,1\) | \(7\) | \(8\) |
| \(2\) | \(2\) | \(1\) |

Indeed \(L^3\equiv\pm1\bmod9\). For \(9\nmid n\) choose \(m_0\bmod9\) among \(1,2,3\) to reach \(H=2\bmod9\), or among \(6,7,8\) to reach \(H=7\bmod9\), using \(v^3=0,\pm1\bmod9\). Otherwise either sign of one is attainable. When 7 is marked, require \(H\equiv\pm2\bmod7\). This is possible for every \(m_0\not\equiv0\bmod7\), since \(0,\pm1\) are cubes. If it is unmarked allow also \(\pm1\), covering \(7\mid m_0\). These choices give integral local pairs everywhere on \(E_D\). At two use the smooth reduction of the affine Fermat equation at a pair of units for even \(D\), and a unit with a zero coordinate for odd \(D\). The other places use the [standard local test](fixed_coordinate_rank.md).

## Constant lower bound without a squarefree hypothesis on the target

Take the fixed modulus \(Q=(K!)^4\), \(K\ge7\). For each \(p\mid Q,\ p\ge5,\ p\ne7\), allow the four exact valuations \(e_p=v_p(H)\) from zero through three. Impose just one parity condition. The number of inert primes \(p\equiv2\bmod3\) in this list with \(e_p\in\{2,3\}\) must be even. Away from \(Q\) we will require \(H\) squarefree.

Remove cubes in \(D\) to get its cube-free part \(\lambda\). The condition \(\lambda\equiv\pm1\bmod9\) is invariant under removal of these unit cubes. The parity of the number of distinct inert prime divisors in \(\lambda\) is read from \(D\bmod3\), with one correction per inert prime of exponent two or three in \(D\). The parity condition leaves only the correction at \(v_2(D)=2\). Substituting the table into [Kezuka, Proposition 4.1](https://arxiv.org/pdf/2110.05521#page=13) now gives root number \(-1\) in all cases, with \(\lambda=1,2\) excluded. This exclusion also follows from the sign computation on the residue data, or one may discard the \(O(X^{1/3})\) parameters in those two cube classes before applying any rank argument.

For each such \(p\), at most \(3/p^2\) of all \(v\bmod p^4\) give \(e_p\ge4\), uniformly in \(m_0\). If \(p\nmid m_0\) there are at most three simple roots. If \(v_p(m_0)=1,2\) there are none. For \(v_p(m_0)=3\), divide the equation by \(p^3\) after writing \(v=pw\), giving at most three classes of \(w\bmod p\). For \(p^4\mid m_0\) the excluded \(v\) are the multiples of \(p^2\). Also \(e_p\ge2\) occurs on at most \(1/p\) of the residues, by the same simple-root argument or by \(p\mid v\). Thus conditional on \(e_p<4\) each inert prime flips the sign with probability \(a_p\le(1/p)/(1-3/p^2)<1/2\). By CRT these choices are independent, and the probability of an even number of flips is
\[
                  \tfrac12\bigl(1+\prod_p(1-2a_p)\bigr)\ge\tfrac12 .
\]
Consequently the fraction of \(v\bmod Q\) with compatible \(H\) is bounded below by an absolute positive constant, using convergence of \(\prod_{p\ge5}(1-3/p^2)\). This is where allowing the second and third powers avoids a loss depending on the square divisors of \(n\).

For fixed \(Q\) and each compatible class \(H\bmod Q\), the integer \(D\) occupies a fixed class modulo \(Q/L^3\). Requiring squarefreeness off \(Q\) makes the \(D\) an acceptable family. Their relative density in this class is \(\prod_{p\nmid Q}(1-p^{-2})\ge1/\zeta(2)\) by the squarefree sieve. On \([10X,24X]\) in the variable \(H\), the two-place calculation gives \(\gg X/Q\) successful \(H\) in the class, with an absolute constant for sufficiently large \(X\) depending on \(Q\).

Finally use [the Fourier transfer for cubic shifts](cube_shift_rank_density.md), equations (1) and (2), with \(Q=(K!)^4\) in place of \((K!)^2\). The proof only uses divisibility by the integers through \(K\) and fixes \(Q\) before sending \(X\) to infinity. The bounded function is the indicator of successful \(H\) in \([1,30X]\), defined by the two local images and one-dimensional Selmer group, independently of \(K\). Use one indicator per choice of \(L\), dyadic valuation and prescribed places. For \(|m_0|\le X\) the common interval \([10X,24X]\) lies in \(m_0+(8X,27X]\). The model convolution is therefore bounded below by a positive absolute constant from the progression counts and CRT fraction. The mean-square error divided by \(X\) has limit superior \(O(K^{-2/5})\). There are only finitely many indicators and signs, so letting \(K\) tend to infinity gives \(o(X)\) exceptional levels. Each actual atom at \(v^3\) has weight at most \(27X^{-1/3}\), proving the count of coordinates.

## Other choices of two primes

The same proof works for a fixed split prime \(q\equiv1\bmod3\) instead of 7 when \(q\nmid n\). Require \(D\) to be twice a nonzero cube modulo \(q\). If \(q\ge13\), the smooth curve \(2u^3-v^3=m_0\) has at least \(q+1-2\sqrt q>6\) projective points, so there is an affine solution with \(u\ne0\). At 7 keep the unmarked local test. The local quotient at \(q\) has order four. One can also pair two such split primes at all admissible levels prime to both, or a split prime with an odd inert one by requiring a unit residual at the latter. Use \(H=D\) odd for these two variants, and include the prescribed primes in \(Q\). The implied constants may depend on the two primes. For any replacement at an odd prime, local nonvanishing gives integrality by the same Hensel argument.
