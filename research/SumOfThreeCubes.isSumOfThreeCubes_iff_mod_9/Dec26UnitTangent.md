# A primitive norm family with multiplier one at every admissible level

Fix a noncube integer \(n\not\equiv4,5\bmod9\). Make one choice of sign throughout so that \(n\equiv0,1,2,6\bmod9\). As in the [norm divisor test](Dec26Divide.md), write
\[
 E=\mathbf Z[\omega],\quad J=1+2\omega,\quad
 N(x+\omega y)=x^2-xy+y^2,\quad \ell(x+\omega y)=x+y .
\]
Use \(N_3\) for the cubic norm in \(\theta^3=n\) and a bar for conjugation of \(\omega\) fixing \(\theta\). Write \([C,D]=C\bar D+\bar C D\). Call \(D\in E\) primitive if its two coordinates are coprime and \(3\nmid N(D)\).

**Theorem on paper.** Given \(M>0,\ k\ge0\), choose \(k\) Eisenstein prime elements \(\pi_i\equiv1\bmod M E\) of distinct rational prime norms \(p_i\) away from \(6nM\), with \(n\) a cube modulo each \(p_i\). Such lists exist, and the following construction works with any such list.

There are infinitely many integers \(u\), each with a primitive \(D\in E\) of norm \(P=n-u^3\), and polynomials \(Z\in\mathbf Z[t],\ A\in E[t]\) of degrees two and three, respectively, such that
\[
 \begin{aligned}
                Z^3+N(A)&=n,\qquad \ell(A)\equiv1\bmod M,\\
      \gcd(P,n-Z(t)^3)&=\prod_i p_i,\qquad \prod_i\pi_i\mid A .
 \end{aligned}                                                     \tag{1}
\]
Here \(A(t)\) is primitive for **every** integer \(t\), and both \(P\) and \(n-Z(t)^3\) are positive with only prime factors \(1\bmod3\). The congruence and the Eisenstein divisibility hold coefficientwise. One may also arrange \(p_i\parallel P\) and \(p_i\parallel n-Z(t)^3\).

Each prime independently gives three choices for \(A\). Leave its factor \(\pi_i\) in place, conjugate that factor, or remove it. Let \(A'\) denote the result and \(s\) the product of the rational primes removed, initially 1. Then
\[
          Z^3+sN(A')=n,\qquad \ell(A')\equiv s\bmod M.               \tag{2}
\]
All \(3^k\) resulting sums are **distinct cubic polynomials**. All coordinates are integral. In particular a single quadratic \(Z\) supports \(2^k\) different cubic sums with the same fixed multiplier 1. For the original sign, negate \(Z,A'\) and \(s\) if necessary.

These conclusions combine the [two quadrics](Dec26LiftApplications.md), [prime avoidance](Dec26Primitive.md) and [conic rotations](Dec26RSRotation.md). The canonical multiplier is fixed independently of the modulus. The polynomials and primes can depend on the modulus. No argument yet forces \(\ell(A')=s\) at an integer parameter. For \(s=1\) alone this would even require a solution with two entries summing to one.

## Integral tangent formula

Suppose \(n=u^3+N(D)\) and \(D\) is primitive. There is an integral \(B\) with
\[
                    [D,B]=3u^2 .
\]
In fact the row \((2D_1-D_2,2D_2-D_1)\) is primitive, since its common divisors must divide 3 and \(D_1+D_2\not\equiv0\bmod3\). All solutions are given by \(B+tJD\), for integer \(t\), and likewise locally with \(t\in\mathbf Z_p\). For any one of them put
\[
             h=3u+N(B),\qquad Z=u-h,\qquad A=D+hB.                   \tag{3}
\]
Expanding gives \(n=Z^3+N(A)\). This is the third intersection of a tangent line with the surface. With \(T=D_1 B_2-D_2 B_1\),
\[
 \begin{aligned}
        2B\bar D&=3u^2+JT,\qquad
        3T^2=-u^4+4Zu^3-8nu-4nZ,\\
        \bar D A&=W=P+(u-Z)(3u^2+JT)/2,\qquad N(W)=P(n-Z^3).          \tag{4}
 \end{aligned}
\]
Conversely given \(u,Z,T\) satisfying the quartic equation and \(N(D)=P\ne0\), the first equation determines \(B\) and recovers (3). In the pencil \(T\) changes by \(2Pt\), \(N(B)\) has leading term \(3Pt^2\), and \(A\) has leading term \(3PJD\,t^3\). [Lean identities and hit criterion](Dec26UnitTangent.lean)

## Preparing the seed with no common divisors

Use the twist \(\delta\) from [the two-quadric construction](Dec26LiftApplications.md). Thus \(\delta=1\) except at \(n\equiv6\bmod9\). In that class it has norm one, equals \(\omega^2\bmod3\), and is \(1\bmod p\) at the other primes of \(2n\). Its two valuations over a single auxiliary split prime \(q\) are \(1,-1\), and \(n\) is a nonzero cube modulo \(q\). Take \(q\) away from the specified primes and \(M\). In addition to the specified list choose a further prime \(\pi_0\) in the same way. The prime choices follow from the argument there using [Kai's statement of Mitsui's theorem, Theorem 1.2.1](https://arxiv.org/pdf/2209.11816#page=2) and cubic reciprocity.

Let \(S\) contain the primes of \(6nM\), the auxiliary \(q\) if used, and the \(p_i\) including \(p_0\). We will prescribe local integral data for
\[
       H\bar H=\theta-u,\qquad D=\delta N_3(H),\qquad
       [D,B]=3u^2.                                                \tag{5}
\]
At these primes \(P\) will be a unit or have valuation exactly one at a split prime. We need \(P\) a unit at \(2,3\) and at every prime dividing \(n\). We first show that the \(u,H\) in (5) can be approximated arbitrarily closely by **integral global** data with \(|u|\) unbounded and \(D\) primitive.

Apply [the determinant preparation](Dec26Primitive.md) at scale one to
\(H=X+b\theta+c\theta^2\). This preserves the requested finite precisions, including that for \(H\), since all column adjustments can be made arbitrarily small and \(X,u\) are then determined continuously at nonzero determinant. It also arranges \(p\nmid P\) at every new prime of the nonzero determinant \(\Delta=b_1c_2-b_2c_1\). Keep \(b,\Delta\) fixed and shear \(c\) to \(c+\tau b\) as in that proof. We can restrict \(\tau\) to multiples of an integer supported on \(S\) and the primes of \(\Delta\) to preserve all these properties.

Consider \(p\notin S,\ p\nmid\Delta\) with \(p\mid P\). A bad event is
\[
                         X+ub+u^2c=0\bmod p
\]
in **both** coordinates after the shear. At an inert prime this always occurs by anisotropy. At a split prime it occurs whenever \(D\) has both coefficients divisible by \(p\). Indeed \(\theta^3-n\) then splits into three distinct linear factors modulo \(p\). Away from the root \(u\), all components of \(H\) are units by (5), so the two vanishing components of \(N_3(H)\) must come from evaluation at \(u\).

Write \(Q=N(b),\ H_1=[b,c],\ C=N(c)\) before shearing. As in the inert calculation every bad event forces \(p\) to divide the fixed nonzero integer
\[
       N_3(-4-27\Delta^2 n\theta+27Q^2\theta^2).
\]
There are at most two bad choices of \(\tau\bmod p\). Indeed any bad value of \(u\) solves
\[
                  27Q^2u^2-27\Delta^2 n u-4=0.
\]
For each such \(u\), if \(Q\ne0\bmod p\), the equation \(3u^2(H_1+2\tau Q)+3uQ+2=0\) determines \(\tau\). If \(Q=0\bmod p\), then \(H_1^2=-3\Delta^2\ne0\) and
\[
            Q=u(H_1+2\tau Q)+2u^2(C+\tau H_1+\tau^2Q)
\]
determines \(\tau\) instead. [Lean proof including the split case](Dec26UnitAvoid.lean)

Since \(p>3\), CRT avoids every bad choice along one progression. As before \(u\) is unbounded along this progression. Thus \(D\) is integral and primitive, and every prime factor of \(P\) splits. We may assume \(u\ne0\).

## Local choices in (5)

At all primes in \(S\) other than the listed \(p_i,\ i\ge1\), choose \(\ell(A)=1\) and \(n-Z^3=N(A)\) a unit locally. The local data need only be approximated to finite precision in the end.

* **Primes of \(n\) other than three.** Take \(u=Z\) with \(u^3=n-1,\ u\equiv-1\bmod p\), and \(A=D=1\). The local construction in [the lift](Dec26LiftApplications.md) supplies \(H\), with the twist. Solve \(T^2=u^4-4nu\), a unit square by Hensel for odd \(p\), or by reduction modulo eight at two. Equation (4) gives an integral \(B\), since at two \(T,u\) are odd and \(J\equiv1\bmod2\).
* **Two for odd \(n\).** Take \(u=Z=T=0,\ B=0,\ A=D=x+\omega(1-x)\), solving \(1+3x(x-1)=n\) by Hensel starting from 1. Here \(P=n\) is a unit and the unramified lifting argument below supplies \(H\).
* **Three for \(n\equiv0,1,6\bmod9\).** Use \(u=Z,\ D=A\) from the multiplier-one local solutions of [the lift](Dec26LiftApplications.md). For \(n\equiv1\), \(Z=T=0\) works. In the other cases \(u\) is a unit, and \(T^2=u^4-4nu\) has a unit solution. Since \(2P\) is a unit the required \(B\) is integral.
* **Three for \(n\equiv2\bmod9\).** Take \(A=1\), \(Z^3=n-1\), \(u=Z+6\). Thus \(Z\equiv1\bmod3,\ P\equiv1\bmod3\). In (4),
  \[
                   T^2=u^4-4nu+4P(u-Z)/3\equiv1\bmod3 .
  \]
  Take a square root and set \(D=\bar W\), of norm \(P\). Then \(D\equiv1\bmod3\), \(B\) is integral, and (3) gives \(A=1\). To obtain \(H\), first take the square root of \(\theta-u\) congruent to 1 in the residue field of the local cubic order. Its cubic norm is 1 modulo three. As in the lift for \(n\equiv1\), the cubic norm of \((1+J\theta)/(1-J\theta)\) is \(1-6nJ\bmod9\). Its powers correct the norm-one ratio modulo nine since \(n\) is a unit. Correct the remaining ratio by a scalar cube root congruent to 1 modulo three. This gives (5) with \(\delta=1\).
* **The other primes, excluding the listed \(p_i,\ i\ge1\).** Here \(p\nmid6n\). Use the [finite-field calculation and Hensel lift](Dec26LiftApplications.md) to get \(Z,A\) with \(\ell(A)=1,\ N(A)=n-Z^3\) a unit. If \(p\) splits and \(n\) is a cube modulo \(p\), take \(u\) with \(v_p(P)=1\), including at \(q,p_0\). Then \(3T^2\equiv-9u^4\bmod p\) has unit solutions, which lift in (4).

  Otherwise solve (4) in \(u,T\) modulo \(p\). The quartic on the right has discriminant \(-110592 n^2(n-Z^3)^2\) and hence four simple roots over the algebraic closure. Its double cover of the projective line branched over those four points has genus one. The [Hasse–Weil bound](https://samirsiksek.github.io/siksek.github.io/theses/carlosphd.pdf#page=57) gives at least \(p+1-2\sqrt p\) points. At split primes \(p\ge7\) this is greater than two and we discard at most two points at infinity. At inert primes there is no rational point at infinity, and no rational affine point with \(u^3=n\), since \(-3\) is a nonsquare. Thus in these remaining cases \(P\) is a unit. Smoothness supplies a lift.

  In either case put \(D=\bar W A/N(A)\), with \(W\) as in (4). This has norm \(P\) and yields the desired \(A\). When \(P\) is not a unit, \(Z-u\) is, so \(B=(A-D)/(u-Z)\) is integral. Otherwise use (4) directly. At \(q\), reversing the sign of \(T\) interchanges the two valuations of \(W\), which are 0 and 1. Choose it so \(D/\delta\) is integral.

* **The listed primes.** At \(p_i,\ i\ge1\), take \(u=Z\) with \(v_{p_i}(P)=1\) and \(D=A\) of norm \(P\) divisible by \(\pi_i\). Choose the sign of the local square root \(T^2=u^4-4nu\) so that \(3u^2+JT\) is divisible by \(\bar D\). This is possible since its two components modulo \(p_i\) are 0 and \(6u^2\) in some order. Then \(B\) is integral.

For completeness, at unramified primes with \(P\) a unit the local argument of the lift applies to any unit \(D/\delta\) of norm \(P\). At split primes take one Eisenstein component of \(H\) of cubic norm the corresponding component of \(D/\delta\), using surjectivity of unramified norms on units. Its partner is determined by \(H\bar H=\theta-u\). At inert primes first solve this last norm equation by unramified lifting, then use the linear factor of the cubic order to correct the cubic norm by a norm-one unit. At split primes with \(v_p(P)=1\), the cubic algebra splits completely, and \(\theta-u\) has two unit entries and one entry divisible exactly once by \(p\). The two requested component norms of \(H\) have valuations 0 and 1. Choose the unit component to have its prescribed product and divide \(\theta-u\) by it to get the other one.

## Avoiding common factors on the entire tangent family

Take one of the unbounded global seeds. Solve the linear equation for \(B\) over the integers. The local choices for \(B\) can be preserved to any fixed finite precision, because at least one entry of the row of the polar form is a unit at every prime. Adjust that coordinate locally, then prescribe the parameter of the integral pencil modulo the required prime power.

For each prime of \(P\) outside \(S\), choose the parameter to make \(n-Z^3\) a unit. Indeed \(T^2\equiv-3u^4\bmod p\) here by (4), so \(T\) is a unit. Since
\[
        N(B+tJD)=N(B)+3Tt+3Pt^2,
\]
the parameter lets \(Z\) attain every residue. Discarding at most three residues suffices.

At every remaining prime a common divisor of the coordinates of \(A\) would force both
\[
                     2P+3u^2 h=0,\qquad hT=0\bmod p
\]
by (4), since \(p\nmid 6P\). Thus \(h\ne0\) and \(T=0\bmod p\). Substitution in (4) gives
\[
                          p\mid u^6-20nu^3-8n^2 .
\]
This integer is nonzero since \(X^2-20X-8\) has no rational root. For each of its remaining prime divisors simply avoid \(T=0\), using the step \(2P\) for \(T\). By CRT these finitely many requirements hold along a single arithmetic progression. Substituting it into the pencil produces integral polynomials preserving all the stated congruences coefficientwise. Each \(A(t)\) has coprime coordinates, and its norm is a unit at three. At an inert prime a norm can vanish only when both coordinates vanish. This proves the prime assertion and (1). [Lean proof of the content restriction](Dec26UnitContent.lean)

## Distinct choices and the last equation

Equation (2) follows because \(\pi_i\equiv1\bmod M E\). In the rational polynomial \(A'=\lambda A\), the factor \(\lambda\) is a product, with choices \(1,\bar\pi_i/\pi_i,1/\pi_i\) independently. All these products are distinct by their valuations over the \(p_i\). The leading coefficient of \(\ell(A')\) is nonzero because \(\ell(J\lambda D)=0\) would force \(\lambda D\) to be a rational multiple of \(1+\omega\). Its two valuations over the extra prime \(p_0\) differ. Finally in (4), viewed as a polynomial in \(T\), \(2W\) has scalar part of degree two since \(u\ne0\), and coefficient of \(J\) of degree three. The functionals \(C\mapsto\ell(C),\ell(JC)\) are independent. Hence equality of two trace polynomials forces equality of \(\lambda D\), proving distinctness.

For any choice write \(a=\ell(\lambda D),\ b=(\lambda D)_1-(\lambda D)_2\). Then \(4P=s(a^2+3b^2)\). The remaining equation is
\[
                   2P(s-a)=3h(a u^2+b T).                         \tag{6}
\]
The factor \(h\) is quadratic in the pencil parameter, the last factor is linear, and the right side minus the left is congruent to zero modulo \(2PM\). Indeed \(2P A'=(\lambda D)(2P+h(3u^2+JT))\) by (4), and \(\ell(J\lambda D)=3b\). Apply \(\ell\) and use (2). The [product formula in Lean](Dec26UnitContent.lean) covers (6) when only removals are used. The calculation here allows conjugations as well. An exact zero would give an integer solution at the original level. The construction does not supply such a zero.
