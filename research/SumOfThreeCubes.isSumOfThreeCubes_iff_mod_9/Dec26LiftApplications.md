# Exact norm equations approaching the pair-sum condition

**Written result.** Let \(n\ne0\) be an integer outside the two forbidden classes modulo nine. After a possible change of sign take \(n\equiv0,1,2,6\bmod9\). For \(P=1\), and for every product \(P\) of distinct members of a certain infinite set of primes depending on \(n\), the following holds. Given **any** positive integer \(M\), there exist integral \(X,Y,z\) with unbounded \(H=\max(|X|,|Y|)\) such that
\[
 z^3+P(X^2-XY+Y^2)=n,\qquad X+Y\equiv P\bmod M,\qquad
 |X+Y|=O_{n,P,M}(H^{7/9}).                                      \tag{1}
\]
One may prescribe that all the primes in the set are \(1\bmod D\) for any fixed \(D>0\). To return to an original level with opposite sign, negate \(X,Y,z,P\).

Here \(P\) is the desired sum of the pair. Requiring \(X+Y=P\) exactly would give three cubes. For a fixed \(P\) that last requirement is a separate integral point problem. Even letting \(P\) vary, (1) leaves the question open. In particular the implied constant depends on \(M\) and the solutions for different \(M\) need not be the same.

This note uses [the two-quadric theorem in Lean](Dec26LiftStrong.md) with further arguments **on paper**, including a prime existence theorem. We use its notation \(E,K,\theta,Q,N\) and write \(\ell(x+\omega y)=x+y\).

## A fixed twist and an infinite set of multipliers

We will use \(\delta\in\mathbb Q(\omega)\) of norm one. For \(n\equiv0,1,2\bmod9\), take \(\delta=1\). For \(n\equiv6\bmod9\), we choose a split prime \(q\nmid6n\) and \(\pi\in E\) of norm \(q\), with
\[
 n\text{ a cube mod }q,\qquad
 \delta=\pi/\bar\pi\equiv\omega^2\bmod3,\qquad
 \delta\equiv1\bmod p\quad(p\mid 2n,\ p\ne3).
\]

Indeed take a prime element \(C\) of rational prime norm \(q\) with
\[
 C\equiv\omega^2\bmod p\quad(p\mid 2n,\ p\ne3),\qquad
 C\equiv1+3s\omega\bmod9,\qquad \pi=\omega C .
\]
For each \(s\in\{0,1,2\}\) such primes exist by [Mitsui's prime number theorem, as stated by Kai, Theorem 1.2.1](https://arxiv.org/pdf/2209.11816#page=2). The fixed residue class is a unit. Apply the theorem in a growing disk, where the main term has quadratic growth in the radius, and discard inert rational primes and their associates, of total logarithmic weight \(O(R\log R)\) at radius \(R\).

To choose \(s\), use [the three local rules for cubic reciprocity](Dec26RationalReciprocity.md#the-three-local-rules). Since \(3\mid\operatorname{im} C\), \(C\) is a Jacobi generator of norm \(q\) up to sign and choice of conjugate. Indeed the two conjugate Jacobi generators account for both primes above \(q\), and among their unit multiples only signs preserve this normalization. For the corresponding cubic character \(\chi\) modulo \(q\),
\[
 \chi(n)=\prod_{p^e\parallel |n|} A_p(C)^e .
\]
Signs do not matter. The factors away from three are already fixed by the prescribed classes modulo \(p\), independently of \(q\). For example the split rule can be read with one fixed choice of reduction at each \(p\). The factor at three is \(\omega^s\) and occurs just once. Choose \(s\) to make the product one. This proves the claim.

Now choose infinitely many split rational primes away from \(6n\) and the auxiliary \(q\), each with a generator \(\gamma\equiv1\bmod 18|n|D\). The same prime theorem supplies them, and the same character calculation with all factors trivial gives that \(n\) is a cube at each of these primes. For a product \(P\) as in (1), take \(\Gamma\) to be the product of their chosen generators, so \(Q(\Gamma)=P\), with the empty product allowed. Set \(\rho=\delta/\Gamma\).

## The local system

For each rational prime \(p\) write \(E_p=E\otimes\mathbb Z_p\) and similarly for \(K_p\). We claim there are integral local \(B\in K_p\otimes E_p,\ A\in E_p,\ z\in\mathbb Z_p\) with
\[
      B\bar B=\theta-z,\qquad \delta N B=\Gamma A,\qquad \ell(A)=P.       \tag{2}
\]
The middle equality is read after clearing denominators. We give details including the primes of \(P\) and of the denominator of \(\delta\).

### A finite-field calculation

At any \(p\ne2,3\) and \(a\in\mathbb F_p^\times\) one can solve
\[
 w^3+1+3x(x-1)=a,\qquad 1+3x(x-1)\ne0
\]
with \(w\ne0\) or \(2x\ne1\). For \(p\equiv2\bmod3\) take \(x=0\). For the small split primes, the lists below give \((x,w)\) in order \(a=1,\ldots,p-1\).

| \(p\) | Pairs |
|---|---|
| 7 | (0,0) (0,1) (4,1) (3,3) (3,0) (3,1) |
| 13 | (0,0) (0,1) (4,7) (5,2) (3,4) (0,7) (2,0) (2,1) (0,2) (4,4) (3,7) (2,7) |
| 19 | (0,0) (0,1) (5,8) (5,0) (5,1) (2,8) (2,0) (0,4) (0,2) (4,5) (4,10) (0,5) (0,10) (2,4) (2,2) (5,10) (4,8) (2,5) |

For the remaining split primes write \(h=(p-1)/3\ge 8,\ k=3h/2,\ c=a-1/4\). If \(c=0\) take \(w=-3t^2,\ x=1/2+3t^3\), avoiding \(t=0\) and the at most six roots of \(w^3=a\). Otherwise, if no solution exists, every nonzero cube \(T\ne a\) gives a nonsquare \((c-T)/3\). Consequently
\[
 (T-a)((c-T)^k+3^k)\equiv0\bmod (T^h-1).
\]
For \(h/2+2\le j<h\) the coefficient of \(T^j\) receives no terms from degrees \(j+h\) or higher. Its vanishing implies
\[
       jc+(k-j+1)a=0,
\]
using \(c\ne0\) and \(k<p\). Subtract two consecutive such equations to get the contradiction \(c=a\).

### Unramified primes away from the twist and multiplier

Suppose \(p\nmid 3nP\) and \(p\ne q\) when \(q\) is used. Apply the calculation with \(a=n/P^3\). Lift \(w,x\) to \(\mathbb Z_p\) by Hensel's lemma using the indicated nonzero derivative. For \(p=2\) start instead from \(w=0,\ x=1\) modulo two and lift in \(x\). Set
\[
             z=Pw,\qquad A=P(x+\omega(1-x)).
\]
Then \(n-z^3=P Q(A)\) is a unit. In particular \(\theta-z\) is a unit.

The cubic algebra \(K_p\) is a product of unramified integer rings. If \(E_p\) splits, choose the first component \(B_1\) to be a unit with \(N B_1=(\Gamma A/\delta)_1\), and take \(B_2=(\theta-z)/B_1\). The required second norm follows by multiplication. Here each unramified factor has surjective norm on units, by the finite-field norm followed by successive lifts using the residue trace. If \(E_p\) is inert, the same argument, allowing split factors, first solves \(B\bar B=\theta-z\). Since cubing is bijective on \(\mathbb F_p^\times\), \(K_p\) has a direct factor \(\mathbb Z_p\). Multiply \(B\) in that factor alone by \((\Gamma A/\delta)/(N B)\), whose quadratic norm is one. This gives (2).

### The primes of \(6n\) requiring special treatment

Suppose \(p\mid3n\). Replace \(n\) by \(a=n/P^3\) and \(\theta\) by \(\theta'=\theta/P\) to work first with multiplier 1. Indeed there is \(\alpha\in E_p\) with \(\alpha^3=\Gamma P,\ Q(\alpha)=P\). The right side is \(1\bmod p\) for \(p\ne3\), and \(1\bmod9\) at three. Choose a root congruent to 1 modulo \(p\). At three one uses
\[
 (1+3v)^3=1+9(v+3v^2+3v^3)
\]
and lifts \(v\) successively, since the derivative is 1 modulo three. The norm equality follows by uniqueness of the scalar cube root near 1, also at three since \(\mathbb Q_3\) has no nontrivial cube root of unity. Given a solution \(B',A',w\) with \(B'\bar B'=\theta'-w,\ \delta N B'=A',\ \ell(A')=1\), take \(B=\alpha B',\ A=P A',\ z=Pw\).

* If \(p\mid n,\ p\ne3\), put \(A'=1\) and take \(w^3=a-1\) with \(w\equiv-1\bmod p\). In the local ring \(K_p\) the unit \(\theta'-w\) has residue 1. Choose \(B_0\equiv1\) modulo the maximal ideal with \(B_0\bar B_0=\theta'-w\). For odd \(p\) use a square root in \(K_p\). At two lift the relative norm successively in powers of the maximal ideal, using \(\omega+\bar\omega=-1\) for surjectivity of the trace. The ring is complete for this ideal since its reduction modulo \(p\) has nilpotent radical. Then \(N B_0\equiv1\bmod p E_p\) by triangularity on the truncated polynomial ring modulo \(p\). The scalar \((\delta N B_0)^{-1}\) has norm one and is 1 modulo \(p\). Multiply \(B_0\) by its cube root near 1, also of norm one.
* For \(p=3,\ n\equiv0,2\bmod9\), take \(A'=1\) and \(w^3=a-1\). The latter unit is \(1\) or \(-1\bmod9\), hence is a cube by the displayed lifting formula. In the local ring \(K_3\), \(\theta'-w\) has residue 1. Its square root reducing to 1 has cubic norm 1.
* For \(p=3,\ n\equiv6\bmod9\), take \(A'=\delta/\ell(\delta)\). The two coefficients are both \(-1\bmod3\) and sum to 1, so \(Q(A')\equiv7\bmod9\). Take \(w^3=a-Q(A')\equiv-1\bmod9\). Again \(\theta'-w\) has residue 1. Its square root in \(K_3\) has cubic norm \(\pm1/\ell(\delta)\), and we can choose the sign.
* For \(p=3,\ n\equiv1\bmod9\), take \(w=0\) and \(A'=1-y+\omega y\) with \(y\in3\mathbb Z_3,\ y^2-y=(a-1)/3\), by Hensel's lemma. Let \(B_0\) be the square root of \(\theta'\) reducing to 1. Then \(A'/N B_0\) has norm one and is \(1\bmod3\). Put \(J=1+2\omega\). The unit
  \[
     U=(1+J\theta')/(1-J\theta')
  \]
  has \(U\bar U=1\) and \(N U=(1-3aJ)/(1+3aJ)\equiv1-6aJ\bmod9\). Its powers give all residues modulo nine of norm-one elements congruent to 1 modulo three. Indeed \(1+3b\) of norm one has \(\operatorname{Tr}(b)=0\bmod3\), a one-dimensional subspace generated by \(J\) modulo three. Multiply \(B_0\) by a power of \(U\), then by the scalar cube root near 1 of the remaining ratio, which is \(1\bmod9\). The scalar has norm one as before.

### Split primes in the chosen factors

At \(p=q\) label the two components of \(E_p\) so that \(\delta\) has valuations \(1,-1\). Here \(K_p=\mathbb Z_p^3\) since \(n\) is a nonzero cube modulo this split prime. Take \(z^3=n\) and write \(\theta-z=(0,d_2,d_3)\) with \(d_2,d_3\) units. Choose \(A\) with \(\ell(A)=P,\ A_1=0\). This gives \(A_2\) a unit since the two roots of unity and 1 are distinct modulo \(q\). Set
\[
 B_1=(0,1,1),\qquad B_2=((\Gamma A/\delta)_2/(d_2d_3),d_2,d_3).
\]
These are integral and give (2).

At \(p\mid P\), label the components so that \(\Gamma_1\) has valuation 1. Take \(A=1+\omega(P-1)\), of unit norm modulo \(p\). Lift any root \(z^3=n-PQ(A)\) from a root of \(n\) modulo \(p\). In the split cubic algebra write \(\theta-z=(d_1,d_2,d_3)\) with \(d_2,d_3\) units and \(v_p(d_1)=1\). For \(V=\Gamma A/\delta\), take
\[
 B_1=(V_1,1,1),\qquad B_2=(d_1/V_1,d_2,d_3).
\]
The quotient is integral, and taking products verifies (2). This completes all local cases.

## Lifting and controlling the real direction

Write \(\rho=r/t\) with nonzero \(r,t\in E\), and put \(m=M Q(t)\). Use CRT on (2), clearing denominators, at the prime powers of \((24nm)^2\). By [effective lifting](Dec26LiftStrong.md) take an integral \(B=u+b\theta+c\theta^2\) with
\[
 B\bar B=\theta-z,\qquad \Delta=b\wedge c\ne0,\qquad
 A=\rho N B\in E,\quad \ell(A)\equiv P\bmod M.
\]
Indeed preserving the coefficients modulo \(m\) keeps \(rN B\) modulo \(tM E\). Keep \(\Delta\) fixed. Replace the matrix of columns \([b\ c]\) by \(G[b\ c]\) for any \(G\in\mathrm{SL}_2(\mathbb Z)\) congruent to the identity modulo \(3m\Delta\). Solving the two coefficient equations for \(u\) again gives integral \(u\) in the original class modulo \(m\) by Cramer's rule. More explicitly,
\[
                  u=-\frac{J}{3\Delta}\left(Q(b)b+(1-nQ(c))c\right),
                  \qquad J=1+2\omega.                           \tag{3}
\]
This follows from \(\langle Jb,c\rangle=3(b\wedge c)\). At every step redefine \(z=-Q(u)-n\langle b,c\rangle\) and \(A=\rho N B=X+\omega Y\). Taking norms gives the exact equation in (1).

In \(E\otimes\mathbb R=\mathbb C\) choose a nonzero vector \(v\) with \(\ell(\rho(Jv)^3)=0\), possible by taking a complex cube root. The line through \(v\) is irrational in the coefficient basis. Otherwise some \(w\in\mathbb Q(\omega)^\times\) would have \(\rho w^3\in\mathbb Q^\times(1-\omega)\). If \(P>1\) or \(\delta\ne1\), the difference between the two split valuations over a prime of \(P\) or the auxiliary \(q\) is nonzero modulo three on the left and zero on the right. In the remaining case \(\rho=1\), the binary cubic \(\ell((x+\omega y)^3)=x^3+3x^2y-6xy^2+y^3\) has no nontrivial rational zero by the rational root test.

Use two consecutive convergents of the slope of \(v\) as columns of an integral matrix \(G_i\), changing one sign if necessary to have determinant 1. With \(R_i\) the larger denominator, both columns have size \(O(R_i)\) and distance \(O(1/R_i)\) from this line, and the larger has size at least \(R_i\). Pass to a subsequence with fixed reduction modulo \(3m\Delta\) and with \(G_i/R_i\) converging to a nonzero rank-one matrix. Right multiply by the inverse of the first matrix of the subsequence to obtain the identity reduction. Another fixed right multiplication by a shear congruent to the identity gives matrices \(G\) along which the new columns satisfy
\[
 b/R_i\longrightarrow \beta v,\qquad c/R_i\longrightarrow \gamma v,
                 \qquad \beta^3-n\gamma^3\ne0 .
\]
Indeed the limiting nonzero row before multiplying by the original \([b\ c]\) can be moved through infinitely many projective directions by one of the two shear subgroups, and this last column matrix is invertible. The line-distance bounds persist under all the fixed right multiplications.

By (3), \(u/R_i^3\) converges to a nonzero multiple of \(Jv\), and the distance of \(u\) from that line is \(O(R_i)\). Consequently
\[
             \rho N B=\rho u^3+O(R_i^5),\qquad
             H\asymp R_i^9,\qquad
             \ell(\rho N B)=O(R_i^7).
\]
The last bound uses the derivative of the cubic on a ball of radius \(O(R_i^3)\), bounded by \(O(R_i^6)\). This proves (1).

## The remaining constraint

For \(3\mid M\), put \(h=(P-X-Y)/3\), \(x=X+h,\ y=Y+h\). Then
\[
       x+y+h=P,\qquad x^3+y^3+h^3-3xyh+z^3=n.
\]
This is an exact identity with \(M/3\mid h\) and \(|h|=O_{n,P,M}(H^{7/9})\). Exactness of the original three cubes would follow here from \(h=0\). A bound relative to the height, even together with divisibility at an arbitrarily prescribed finite set of primes, does not force this.
