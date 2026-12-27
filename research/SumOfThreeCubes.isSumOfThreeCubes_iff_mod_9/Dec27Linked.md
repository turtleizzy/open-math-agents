# The norm equations with two linked factors

Fix a signed integer \(n\) outside \(4,5\bmod9\). Let \(K=\mathbb Z[\theta]\) denote the formal algebra with \(\theta^3=n\), also for cube levels, and let \(\omega^2+\omega+1=0\). Write \(N\) for cubic norm in the \(\theta\) coordinate, and use a bar for the involution fixing \(\theta\) and exchanging \(\omega,\omega^2\). Choose \(q=1\) if \(9\mid n\) and \(q=\omega\) otherwise. Take \(B,C\in K\) and \(s\in\mathbb Z\), and form
\[
 W=B-\omega s C,\qquad
 P=C W\bar W=C(B^2+s B C+s^2 C^2),\qquad
 x+\omega y=\bar q\,N(W).
\]
Use subscripts \(0,1,2\) for the coefficients in the power basis of \(K\). Consider the three equations
\[
                         P_1=1,\qquad P_2=0,\qquad x+y=N(C).             \tag{1}
\]
They are cubic in the six coefficients of \(B,C\) for fixed \(s\). They specialize the [norm grid](Dec26Grid.md) by requiring the imaginary coefficient of one factor to be a fixed integer multiple of the other, and the twist to be the prescribed unit. If (1) holds over the integers, setting \(z=-P_0\) gives
\[
          n-z^3=N(P)=N(C)(x^2-xy+y^2)=x^3+y^3 .
\]
This is a sufficient condition. The norm grid lifting theorem does not impose the extra proportionality.

The identity and the implication to the exact conjecture predicate are checked in [Dec27Linked.lean](Dec27Linked.lean). That file also gives
\[
               3s\mid y\quad(q=1),\qquad 3s\mid x-y\quad(q=\omega).
\]
Concrete rows appear in [Dec27LinkedMarks.lean](Dec27LinkedMarks.lean), including \(n=0,\ s=-1,\ C=1,\ B=-\theta+\theta^2\), and for \(n=2\) the family
\[
 s=2h,\quad C=\theta,\quad B=-1-h\theta,\qquad
 (x,y,z)=(1+6h^3,1-6h^3,-6h^2).
\]

**Local statement, proved here on paper.** For every such \(n\ne0\) there is a reduced residue class for a prime \(l\), with infinitely many choices of that prime, such that (1) has solutions modulo every positive integer for the same slope
\[
            s=l\quad(2\mid n),\qquad s=2l\quad(2\nmid n).
\]
The prime can also be chosen in any prescribed unit class modulo any fixed positive integer coprime to \(14n\), and in any unit class modulo any power of three. Intersect extra prescriptions only when compatible. For \(n\) odd the factor of two is necessary, since even modulo two an odd slope gives \(P_1=P_2\) by [the parity lemma](Dec27LinkedMarks.lean).

The missing step is the existence of a single pair \(B,C\) over the integers. Even an unrelated slope for that step would suffice.

## Normalization and lifting

For a variable \(T\) in the cubic algebra let
\[
 H_s(T)=T^2+sT+s^2,\qquad
 F_s(T)=\ell\big(\bar q N(T-\omega s)\big),\qquad \ell(x+\omega y)=x+y.
\]
Taking \(B=CT\), a sufficient system for (1) is
\[
             F_s(T)=1,\qquad C^3 H_s(T)=\theta-z                     \tag{2}
\]
for some \(z\). If \(C,H_s(T)\) are units modulo a prime \(p\ne3\) and one directional derivative of \(F_s\) is nonzero there, these equations lift to \(\mathbb Z_p\) for every lift of \(s\). Indeed the derivative in \(C\) is multiplication by the unit \(3C^2 H_s(T)\).

The lifting argument throughout is elementary. At a solution modulo \(p^k\) for \(k\ge1\) add \(p^k\) times a vector. Modulo \(p^{k+1}\) the change in the equations is \(p^k\) times the Jacobian applied to the vector. Full row rank modulo \(p\) allows cancellation of the current error. Repeat and take the limit.

At \(p\ge23\) a nonzero \(D\) can be written \(X^3+\lambda Y^3\) with \(X,Y\) nonzero for each nonzero \(\lambda\) by the [weighted unit cube theorem](Dec27GECoset.lean). In particular \(UV(U+V)=D\) has a solution with nonzero factors by taking \(\lambda=1\), \(U=X^2/Y,\ V=Y^2/X\).
[Finite enumeration in Lean](Dec27LinkedField.lean) gives all nonzero values of the latter product also at \(5,11,13,17,19\). At seven only \(3,4\) are missing.

## A starting point at zero slope

At \(s=0\) write \(\lambda=1\) if \(q=1\), and \(\lambda=-2\) if \(q=\omega\). Suppose that \(b=N(B)\) is a unit and
\[
                         z^3+\lambda b^3=n.
\]
Then \(C=(\theta-z)/B^2\) gives (1), since \(x+y=\lambda b=N(C)\). This construction has rank three for (1) in characteristic zero, and modulo \(p\) whenever \(p\nmid 3\lambda\). Indeed varying \(C\) varies \(P=CB^2\) freely, while \(B\mapsto rB,\ C\mapsto r^{-2}C\) preserves \(P\) and gives derivative \(9\lambda b\) in \(x+y-N(C)\) at \(r=1\).

For any \(p\ge5\) with \(p\nmid n\), the norm on the cubic algebra modulo \(p\) is onto on units, since the algebra is a product of finite fields. Thus we can use the weighted unit cube theorem for \(p\ge23\), and direct enumeration for \(p=5,7,11,13,17,19\) allowing \(z=0\). The only exceptions are \(q=1,\ p=7,\ n\equiv3,4\bmod7\). We simply prescribe a unit slope at seven.

## Two

Take \(s\) of opposite parity to \(n\). For odd \(n\) work at \(s=0\bmod 2\). The zero-slope argument works with \(B=1,z=0\) if \(q=1\). For \(q=\omega\), take \(B=1,\ C=\theta-1\). Then \(P=C\), and the derivative of \(x+y-N(C)\) in \(C_0\) is \(-3\). The Jacobian of (1) in \(C\) is invertible.

For even \(n\) work at \(s=1\bmod 2\). For \(q=1\), a scalar \(a\) has
\[
                  F_s(a)=a^3-s^3-3sa^2-6s^2a .
\]
Use \(T=1,\ C=1+\theta+\theta^2\) modulo two in (2). Indeed \(H_1(1)=F_1(1)=1\) and \(C^3=1+\theta\) modulo two, with \(F_1'(1)\) odd.

For \(q=\omega\) at two take \(B=1,\ s=1,\ C=\theta+\theta^2\) modulo two. The Jacobian of (1) in \(C\) is invertible there. Indeed \(P=C+C^2+C^3\), with differential given by multiplication by \(1+\theta^2\), and \(x+y-N(C)\) has differential \(d C_0\).

## Three, for every slope

Write \(B=sC+L\) and \(S=N(C)\). Take \(z,C\) with \(n-z\equiv S\ne0\bmod3\). We will solve
\[
          C(L^2+3sLC+3s^2 C^2)=\theta-z .                            \tag{3}
\]
Modulo three the cubic algebra is \(\mathbb F_3[\theta]/((\theta-n)^3)\). In its residue field the right side divided by \(C\) is 1, since the norm is the cube of the residue. Thus there are two unit square roots in this algebra, by lifting once at each power of \(\theta-n\) using derivative \(2L\). Select the sign for which \(x+y\equiv S\bmod3\). Indeed \(W=L+(1-\omega)sC\), and setting \(\omega=1\bmod3\) gives \(x+y\equiv N(L)\). The derivative of (3) in \(L\) modulo three is multiplication by a unit. For either choice of sign there is a unique lift over \(\mathbb Z_3\) fixing \(z,C\). When these parameters change by multiples of \(3^k\) for \(k\ge1\), with the same sign choice, uniqueness at each stage shows the change in \(L\) is in \(3^k\) times the algebra. Moreover \(Y=y\) for \(q=1\) and \(D=x-y\) for \(q=\omega\) are multiples of three as polynomials in the input coefficients. Consequently the change in \(Y\) or \(D\) respectively is divisible by \(3^{k+1}\).

If \(9\mid n\), fix \(C=1\) and start at \(z=-1\). Vary \(z\) to impose
\[
              n=z^3+1-3Y+3Y^2 .
\]
It holds modulo nine at the start. Changing \(z\) by \(3^k t\) changes the right hand side by \(3^{k+1}z^2 t\bmod 3^{k+2}\), so each next digit can be chosen. Taking norms in (3) and subtracting the imposed equality yields
\((x+y-1)(x+y+1-3Y)=0\), with the second factor a unit.

Otherwise start with \(z,C_*\) for which \(S_*=N(C_*)\) is a unit and
\[
                    4(n-z^3)\equiv S_*^3\bmod27.
\]
For \(n\equiv\epsilon,3\epsilon\bmod9,\ \epsilon=\pm1\), take \(C_*=-\epsilon\). Then \(n+\epsilon/4\equiv-\epsilon,\epsilon\bmod9\), respectively. Either class consists of cubes in \(\mathbb Z_3\), since \((\pm1+3a)^3\equiv\pm1+9a\bmod27\) and the remaining digits lift one by one. For \(n\equiv2\epsilon\bmod9\), take \(z=0\). Here \(4n\equiv-\epsilon\bmod9\) is a cube. The units modulo nine are generated by \(-1,n\), so \(C_*=\pm\theta^j\) for some \(0\le j\le 2\) gives a norm equal modulo nine to a cube root of \(4n\). These choices satisfy the initial residue condition on \(n-z\).

Now fix \(z\), take \(C=\lambda C_*\) with \(\lambda\equiv1\bmod3\), and impose
\[
             4(n-z^3)=S^3+3SD^2,\qquad S=\lambda^3 S_* .
\]
It holds modulo 27 for \(\lambda=1\). Changing \(\lambda\) by \(3^k t\) changes \(S\) by a multiple of \(3^{k+1}\) and the right hand side by \(3^{k+2}t\lambda^8 S_*^3\bmod3^{k+3}\). Again choose the digits successively. Taking norms in (3) gives \(4(n-z^3)=S((x+y)^2+3D^2)\), forcing \(x+y=S\) by the sign condition.

## Primes \(p\ge5\) dividing the level

Here we choose one nonzero residue of \(s\) modulo \(p\). For \(q=1\), take \(s=-1,\ T=0,\ C=1+\theta/3-\theta^2/9\) modulo \(p\) in (2). This gives \(C^3=1+\theta\) and \(F_{-1}'(0)=-6\) in the scalar direction.

For \(q=\omega,\ p\ge5\), use \(C=1,\ B=a+b\theta+c\theta^2\). Modulo \(p\), (1) becomes
\[
 (2a+s)b=1,\qquad (2a+s)c+b^2=0,\qquad
             (s-a)(s+2a)(2s+a)=1 .
\]
Take \(r,u\) with \(ru(r+u)=1\), by the field argument above or finite enumeration below 23. Set \(s-a=r,\ s+2a=u\). We can ensure that the derivative in \(a\) of the product is nonzero. Its logarithmic derivative is
\[
                   -1/r+2/u+1/(r+u).
\]
The value minus its counterpart with \(r,u\) swapped is \(3(1/u-1/r)\). If \(r=u\) it equals \(3/(2r)\). To keep \(s=(2r+u)/3\) nonzero, observe that \(2r+u=0\) would give \(2r^3=1\). When this is possible just use \(r=u\) with that value of \(r\). Now \(2a+s=u\ne0\) and we can solve for \(b,c\). The triangular Jacobian in \(a,b,c\) is invertible, even when \(H_s(B)\) is a nonunit.

## Unit slopes away from the level

Suppose \(p\ge5,\ p\nmid n\). The zero residue of \(s\) was handled above. Take \(s\ne0\) in \(\mathbb F_p\).

**One linear and one quadratic factor.** For \(p\equiv2\bmod3\) the cubic algebra modulo \(p\) is \(\mathbb F_p\times\mathbb F_{p^2}\). Take \(T=(a,t)\) with \(a,t\in\mathbb F_p\). Then \(F_s(T)\) is affine in \(a\) with slope \(\ell(\bar q(t-\omega s)^2)\), a quadratic with nonzero leading coefficient. Choose \(t\) off its roots, then \(a\) giving \(F_s(T)=1\). Both components of \(H_s(T)\) are base field units, hence cubes.

Write \(\theta=(\alpha,\beta)\). As \(z\) runs through \(\mathbb F_p\), the values \((\beta-z)^{p-1}\) exhaust the norm-one subgroup except 1, by injectivity. That subgroup has order \(p+1\). Thus \((p+1)/3-1\) of these values are cubes in the subgroup. Each corresponding \(\beta-z\) is a cube, since the kernel of the power map is \(\mathbb F_p^\times\), of order prime to three. For \(p\ge11\) we can avoid \(z=\alpha\) by the count. At five let \(\xi=\beta/\alpha\), a primitive cube root of unity. Then \((\beta-\alpha)^{p-1}=(\xi^2-1)/(\xi-1)=-\xi^2\) has order six and is not a cube in the norm-one subgroup. This solves the second equation in (2) with \(C\) a unit, so the solution lifts.

**Three linear factors.** In the fully split case use the three simple roots \(\alpha_i\in\mathbb Z_p\) of the cubic and work componentwise. Set \(z=\alpha_1,\ B_1=C_1=0\), making the two sides of the norm condition zero. For \(i=2,3\) we need
\[
      C_i(B_i-\omega s C_i)(B_i-\bar\omega s C_i)=\alpha_i-\alpha_1
\]
where \(\omega\) is a primitive cube root of unity in \(\mathbb Z_p\). Put \(U=B_i-\omega s C_i,\ V=-B_i+\bar\omega s C_i\), independent coordinates. We need \(UV(U+V)=-(\bar\omega-\omega)s(\alpha_i-\alpha_1)\). For \(p\ge13\) these values are attained modulo \(p\). At seven we may multiply all the roots by a common cube root of unity before choosing \(z\). This cycles the three nonzero classes up to sign. Each of \(i=2,3\) rules out only one choice because the missing values are \(3,4\bmod7\). Lift by scaling both entries by the same unit congruent to one modulo \(p\), whose cube is the desired ratio.

**Irreducible cubic.** Here \(p\equiv1\bmod3\), the cubic algebra is \(\mathbb F_{p^3}\) and \(\omega,\bar\omega\) denote the two roots of the quadratic in \(\mathbb F_p\). On Eisenstein elements with components \(U,V\) in this order, \(\ell(\bar q\,\cdot)=aU+bV\) with \(ab=1\). For \(q=\omega\) both coefficients are \(-1\), and for \(q=1\) they are
\((1-\bar\omega)/(\omega-\bar\omega),\ (\omega-1)/(\omega-\bar\omega)\).
By the [finite field lemma](Dec27MarkedField.lean) take \(z,u,v\) with \(uv\ne0,\ n=z^3+uv(u+v)\). Since \(n\) is a noncube here, \(t=u+v\ne0\). Take \(U=u/(at), V=v/(bt)\). Then \(aU+bV=1\) and \(n-z^3=UVt^3\), as in [simultaneous](Dec27LinkedField.lean).

We can impose the two norms
\[
                    N(T-\omega s)=U,\qquad N(T-\bar\omega s)=V
\]
with \(T\) of degree three. Indeed there are \(p\) monic cubics taking values \(-U,-V\) at \(\omega s,\bar\omega s\). Every other element of \(\mathbb F_p\) rules out just one cubic by being a root. At least two cubics are irreducible. Choose \(T\) a root of one of them. The differentials of these norms are independent, since the trace pairing is nondegenerate and \(U/(T-\omega s), V/(T-\bar\omega s)\) are independent over \(\mathbb F_p\). In particular the derivative of \(F_s\) is nonzero.

Now \((\theta-z)/H_s(T)\) is a cube, since its norm \(t^3\) is a cube and in this degree-three extension the norm induces an isomorphism on the quotients by cubes. Indeed it takes a generator of the multiplicative group to a generator. This proves (2) with units and gives a lift again.

## Combining the local choices

For \(n\ne0\) write \(s=e l\), where \(e=1\) if \(n\) is even and \(e=2\) otherwise. Prescribe \(l\) odd, impose the chosen nonzero classes for \(el\) at primes \(p\ge5\) dividing \(n\), and keep \(l\) a unit at seven. By CRT and Dirichlet's theorem (Mathlib's `Nat.forall_exists_prime_gt_and_zmodEq`) this gives arbitrarily large primes \(l\), including with the compatible extra restrictions stated at the start. No condition at the prime \(l\) itself is missing, by the zero-slope argument. Given a positive modulus combine the lifted coefficients by CRT on its prime powers. This proves the local statement.

## Restriction on exact rows

The following consequences for **integer** solutions are proved in [Dec27LinkedRank.lean](Dec27LinkedRank.lean). Assume \(s\ne0\).

* If \(B,C\) have zero \(\theta^2\)-coefficients then \(n=2\) or \(n=-2\).
* If \(B_1 C_2=B_2 C_1\), either \(n=\pm2\) or \(r^3-nt^3=\pm1\) for integers \(r,t\) with \(t\ne0\). In particular \(n\) must be a sum of two rational cubes. This explains the examples with \(n=9\) and \(63\), where \(2^3-9=-1\) and \(4^3-63=1\).

For the second statement, write \(B=b+aU,\ C=d+cU,\ U=r\theta+t\theta^2\), using a primitive vector for the common direction. Write \(P=\alpha U^3+\beta U^2+\gamma U+\delta\). With \(g=\gamma+3\alpha nrt\), (1) gives
\[
             gr+\beta n t^2=1,\qquad gt+\beta r^2=0 .
\]
Consequently \(r^2=g(r^3-nt^3),\ t=-\beta(r^3-nt^3)\). The common factor divides the square of the left hand side of the first equality, hence is a unit. If \(t=0\) use the first statement.

For the first statement set \(U=\theta\), so \(\beta=0,\ \gamma=1\). Modulo \(c\) these equalities give \(da^2\equiv0,\ ad(2b+sd)\equiv1\). Thus \(c\mid1\) by squaring the second congruence. Set \(A=a^2+sac+s^2c^2,\ D=ad-bc\). The coefficient identities
\[
   c\gamma-d\beta=D(D-(2a+sc)d),\qquad c\gamma=D^2-3Ad^2+2d\beta
\]
give \(D^2=1,\ c=1-3Ad^2\). Hence \(c=1,\ d=0\) since \(A>0\), giving \(b=\pm1,\ s=-2a\). When \(q=1\) the balance reads \(n=b^3-9a^3n\), impossible for \(9\mid n\). Otherwise \(n=-2b^3\).

This leaves the independent case open.
