# Global restrictions on the last multiplication on a radial plane

Write a nonzero target as \(n=n_0t^3\), with \(t>0\) and \(n_0\) a signed cubefree integer. Suppose an integral nontorsion triple \(Q=[m]P\), \(m\ge2\), arises from a rational point on one of the three radial planes marked by its rational boundary flex. Then an absolute constant \(C\) satisfies
\[
                  m\le C(1+\sqrt{\log(2t)}).
\]
For each fixed \(t\), only finitely many \(n_0\) admit **any** such terminal multiplication of index \(m\ge3\), across all input points and all planes. In particular, on all but finitely many cubefree levels the only possible nontrivial last radial multiplication into the integral locus has index two. Index four is impossible on every cubefree level. These restrictions concern the last operation, irrespective of how its rational input was constructed.

## A height estimate on the common quotient

On the marked plane write \(S=x+y,\ W=x-y\), with \(z\) the distinguished coordinate. Normalize the short Weierstrass model over an algebraic extension to \(E:Y^2=X^3+1\). The degree-six function
\[
 \pi(U)=-\frac{1+4/X(U)^3}{3},\qquad
 r(P)=1-SW^2/n=\pi(U)
\]
is the quotient by the six origin-preserving automorphisms. It is compatible with multiplication by \(m\), so that \(\pi([m]U)=r(Q)\) is rational. The point \(U\) has degree at most six because it lies in a fiber above a rational parameter. The height convention \(h(X)=2\hat h(U)+O(1)\) gives \(h(\pi(U))=6\hat h(U)+O(1)\) uniformly on this fixed curve. Nontorsion \(U\) of degree at most six have \(\hat h(U)\) bounded below by an absolute positive constant, by Northcott and the bounded difference just given. [Radial quotient formulas](radial_integral_multiple_parameters.md)

At the real absolute value the uniform estimate needed here is
\[
       \log^+|\pi([m]U)|\ll (1+\hat h(U))\log(2m).
\]
To see this choose a logarithm \(u\) of one complex embedding of \(U\) in a fixed translate of a bounded fundamental parallelogram with positive distance from zero. The periods \(\omega_1,\omega_2\) are fixed nonzero numbers. Reduce \(3mu\) modulo the period lattice by choosing integers \(k_1,k_2=O(m)\) so that \(\Lambda=3mu-k_1\omega_1-k_2\omega_2\) is nearest to zero. It is nonzero. Apply the complex-multiplication estimate of Ably and Gaudron to the three logarithms \(u,\omega_1,\omega_2\), with coefficient vector \((3m,-k_1,-k_2)\), using the field obtained by adjoining the CM field to a field of definition of \(U\). Its degree is at most 12. In their formula (6) set the real auxiliary parameter equal to \(\exp(1)\). The product of the three logarithmic point-height factors is \(O(1+\hat h(U))\), since the periods exponentiate to the identity. The height of the single linear equation is \(O(\log(2m))\). The other terms involving the input logarithms and their inverses are bounded by the translated choice of representatives. This proves \(-\log|\Lambda|\ll(1+\hat h(U))\log(2m)\). The poles of \(\pi\) are the two nonzero points \((0,\pm1)\) of order three, both of multiplicity three. In a neighborhood of either point, distance to the pole is one third of the distance of its triple to zero in the complex torus. Away from these neighborhoods \(\pi\) is bounded. This proves the estimate, including its uniformity in \(U\). [Ably–Gaudron, Théorème 1.1 and formula (6)](https://lmbp.uca.fr/~gaudron/art3.pdf#page=3)

Now put \(b=\operatorname{den}r(P),\ d=\operatorname{den}r(Q)\). Integrality of \(Q\) gives \(d\mid |n|\). At a prime \(p>3\) with \(p\nmid b\), any positive \(p\)-valuation of \(d\) is a multiple of three. In fact, with \(r=r(P)\), the coordinates obey
\[
                   X^3=-4/(1+3r),\qquad Y^2=3(r-1)/(1+3r).
\]
If \(r\equiv-1/3\bmod p\), the point reduces to the origin on the good curve. If \(r\equiv1\bmod p\), it reduces to nonzero two-torsion. Multiples of these reductions never meet the two nonzero pole reductions of order three. For every other finite residue both radicands are units, and a chosen lift belongs to the maximal unramified extension by Hensel. Its multiples belong to the same extension. At a pole reduction their abscissa has positive integral valuation, so \(-v_p(\pi([m]U))=3v_p(X([m]U))\). Exact branch parameters or a pole in characteristic zero would give torsion, already excluded.

It follows that
\[
                        d\mid 36b^2t^3.
\]
At a prime outside \(6b\), its valuation in \(d\) is a multiple of three and is at most \(3v_p(t)+2\), hence is at most \(3v_p(t)\). At all remaining primes \(36b^2\) supplies the two extra exponents. The rational height identity \(h(r(Q))=\log d+\log^+|r(Q)|\) now gives
\[
  6m^2\hat h(U)\le O\big((1+\hat h(U))\log(2m)+\log(2t)\big).
\]
Dividing by the positive height floor proves the asserted absolute bound.

## A uniform lower bound for every output denominator

For any nontorsion rational affine mark \(P\), let \(D_m\) be the least positive common denominator of \([m]P\). Scale the three affine coordinates by \(D_m\). This preserves the marked radial group law by isomorphism, and the level becomes \(n_0(tD_m)^3\) with the output integral. The parameters \(r(P)\) and \(r([m]P)\) are unchanged. On the fixed curve \(E\) the lifts of a given \(r\) differ only by automorphisms preserving the canonical height. Substituting \(tD_m\) in the denominator divisibility above gives
\[
          \log(tD_m)\ge 2m^2\hat h(U)
                         - O\big((1+\hat h(U))\log(2m)\big)
\]
with an absolute constant. In fact \(\log b\le6\hat h(U)+O(1)\), and \(3\log(tD_m)\) accounts for the remaining contribution to the finite height. Consequently, on **every** cubefree level and for **every** nontorsion rational mark, \(D_m\ge\exp(c m^2)\) for all sufficiently large \(m\), where both \(c>0\) and the threshold are absolute. More generally, for each fixed \(t,B\), only finitely many cubefree parts \(n_0\) can have an index \(m\ge3\) with \(D_m\le B\): apply the finiteness below for each of the finitely many cube parts \(tD_m\). None of these bounds requires that the input denominator have a prescribed prime factorization.

There is also a restriction on which plane can decrease the input denominator. Write the three quotient parameters obtained by choosing the three possible axes as \(r_1,r_2,r_3\), and let \(D\) be the denominator of the rational source. For **each pair** \(i\ne j\) for which both parameters are finite,
\[
         D^3\mid \operatorname{lcm}(\operatorname{den}r_i,\operatorname{den}r_j),
         \qquad h(r_i)+h(r_j)\ge 3\log D .
\]
Indeed, at each \(p\mid D\) use primitive spatial numerators \(A,B,C\). At most one of \((A+B)(A-B)^2\) and its two other pairings can vanish modulo \(p\). Two such vanishings would force all three numerators to be equal up to sign, all nonzero by primitivity. Their cube sum would be \(\pm A^3\) or \(\pm3A^3\bmod p\). The only remaining characteristic, three, is excluded modulo nine: three unit cubes are each \(1\) or \(-1\bmod9\), with sum nonzero modulo nine, whereas \(nD^3\) is zero modulo nine. Every unit pairing gives exact denominator exponent \(3v_p(D)+v_p(n)\) in its \(r_i\) by the defining identity. This proves the divisibility at all primes simultaneously.

Thus at least two axes have \(h(r_i)\ge(3/2)\log D\). For all sufficiently large \(D\) these two marks are nontorsion because torsion with bounded field degree on the fixed curve has bounded quotient height. On both axes every sufficiently large \(m\), uniformly in the mark and level, satisfies \(D_{i,m}\ge D^{c_1 m^2}/t\) for an absolute \(c_1>0\), by the preceding bound and \(1+h(r_i)\ll\hat h(U_i)\) at nontorsion points. On cubefree levels at most one of the three planes can consequently offer a decreasing large-index move from a given sufficiently large denominator. A decreasing move on that plane is not guaranteed.

## A finite list across all cubefree parts

On the quotient line write \(L_m=[F_m:G_m]\) as a coprime pair of homogeneous integral forms with nonzero resultant \(R_m\). The denominator has the factorization
\[
       G_m(a,b)=c_m b^\epsilon A_m(a,b)^3,\qquad
       \epsilon=\begin{cases}1,&3\nmid m,\\0,&3\mid m,\end{cases}
\]
with \(c_m\) a nonzero integer and \(A_m\) a primitive squarefree homogeneous form, having \((m^2-\epsilon)/3\) distinct geometric zeros. Indeed \([m]\) is unramified in characteristic zero. At an ordinary preimage of a pole of \(\pi\), \(L_m\) consequently has local degree three. The only ramification of \(\pi\) occurs at the origin, the three nonzero points of order two and the two stated points of order three. Among these only the last pair can map to a pole; this happens exactly when \(3\nmid m\), yielding the single simple pole \(b=0\) after taking the quotient. Counting the full degree \(m^2\) gives the formula and Gauss's lemma supplies the integral factorization.

For a primitive pair \((a,b)\) with \(\pi(U)=a/b\), the specialized content divides \(|R_m|\), by the binary resultant identities. Since the reduced output denominator divides \(n\), this gives \(3v_p(A_m(a,b))\le v_p(R_m)+2+3v_p(t)\) at every prime. Thus \(A_m(a,b)\) is a nonzero signed divisor of \(tR_m\). For each of the finitely many \(m\ge3\) there are at least three distinct roots. If one irreducible factor has degree at least three, its value is restricted to signed divisors and finitely many Thue equations suffice. Otherwise there are at least two nonproportional irreducible factors. For fixed nonzero integer values \(c_1,c_2\) of two such factors of degrees \(d_1,d_2\), the nonzero homogeneous form \(c_2^{d_1}A_1^{d_2}-c_1^{d_2}A_2^{d_1}\) gives finitely many projective parameters. This leaves finitely many \(r\) and output parameters \(q=L_m(r)\), independently of \(n_0\).

For fixed \(q\) we have \(q\ne1,-1/3\), since these are branch parameters of torsion. On an integral output,
\[
     SW^2=(1-q)n,\qquad 4z^3+S^3=\frac{1+3q}{1-q}\,S W^2.
\]
Outside the fixed primes dividing \(6t\) and the numerators or denominators of \(1-q,1+3q\), a prime divisor of \(S\) would have \(1\le v_p(S)\le2\) and \(v_p(W)=0\). The second equation would then force \(3v_p(z)=v_p(S)\), impossible. At every remaining prime \(v_p(S)\le v_p(1-q)+2+3v_p(t)\). Hence \(S\ne0\) runs through a finite set of signed integers. For each one, the second equation is a smooth fixed genus-one curve with finitely many integral \((z,W)\), by Siegel or the effective integral Mordell equation after fixed scalings. Each triple determines its level. This proves the finiteness across cubefree parts.

## Index four on every cubefree level

Let \(a/b\) and \(c/d\), each in lowest terms with positive denominator, be the parameters of \(P,[2]P\). Put \(s=2a+b,\ f=s^2-3a^2,\ G=bs^3,\ F=G-f^2\), so \(c/d=F/G\). If the next double is integral then \(d\mid n\), by the squared-numerator formula for that step and coprimality of its quadratic numerator with \(d\). Both \(2c+d\) and \(2a+b\) therefore belong to \(\{-3,-1,1,3\}\) on a cubefree level; for the first parameter use \(d\mid n\) to infer \(n(1-c/d)\in\mathbb Z\). Applying the exact denominator lemma with \(d\) in place of \(n\) also gives \(G\mid9d\). Consequently
\[
               2F+G=3b s^3-2(s^2-3a^2)^2\quad\hbox{divides }27.
\]
Indeed \((2F+G)d=(2c+d)G\), and \(G\mid9d\). For \(b\ge40\) and \(|s|\le3\) this polynomial is less than \(-27\). The finite check below 40 leaves \(a/b\in\{0,1,-1/3\}\). The last two are torsion branch parameters. At zero the duplication map fixes the parameter, so \([2]U=\alpha U\) for some origin-preserving automorphism \(\alpha\) of order dividing six. Then \([64]U=U\), which also forces torsion. [Exact two-step parameter check](RadialIntegralQuarterParameters.lean) · [Single-step denominator theorem](RadialIntegralHalfParameters.lean)

The parameter elimination for index four and its dependency on the two cleared duplication identities are the Lean portion. The global height, ramification, Thue and Mordell arguments above are classical arguments outside the kernel. No explicit numerical universal multiplier cutoff is asserted here. This removes the large-index option for terminal integral descent while leaving the constructive search for an integral double or primitive mark on a general target open.

## Indices five and seven on every cubefree level

Neither an integral fifth nor an integral seventh multiple of a nontorsion rational point occurs on a cubefree radial level. This conclusion uses two certified Thue computations external to Lean.

For index \(l=5,7\), let \(P_l(b,a)\) denote the homogenization in that order of the respective univariate polynomial
\[
\begin{split}
 P_5(X,1)&=X^8+10X^7+40X^6+70X^5+25X^4-35X^3+10X^2-35X-5,\\
 P_7(X,1)&=X^4+5X^3+3X^2-7X+7 .
\end{split}
\]
The exact quotient computation verifies \(P_l(b,a)^3\mid G_l(a,b)\). The numerator of the affine quotient has leading coefficient a unit, and its resultant with the denominator is supported at three. Hence the homogeneous pair has no common projective root in any characteristic other than three. On a cubefree level every prime other than three dividing the displayed factor would survive with exponent at least three in the output denominator, a contradiction. The factor itself cannot vanish at a nontorsion mark.

Set \(d_l=\deg P_l\). The reduction \(P_l(X,1)=(X-1)^{d_l}\bmod 3\) and the unit leading coefficient show that three divides \(P_l(b,a)\) only when \(a,b\) are units with \(b/a\equiv1\). In that case \(3^{-d_l/2}P_l(1+3u,1)\equiv1\bmod3\), as a polynomial with integral coefficients. Thus \(P_l(b,a)\) belongs to \(\{\pm1,\pm3^{d_l/2}\}\). For each \(l\), PARI's unconditional Thue routine gives the following complete sets of integer pairs \((b,a)\). The negative right sides have no solutions.
\[
 \begin{array}{c|l}
 1&(-3,1),(-1,0),(1,0),(3,-1)\\
 3^{d_l/2}&(-2,1),(-1,-1),(1,1),(2,-1).
 \end{array}
\]
The only additional quotient parameter beyond the three in the index-four proof is \(-1/2\), whose double maps to a pole, again forcing torsion. The script builds the division polynomials from their recurrences, verifies the resultant and three-adic identities using integer arithmetic, and runs all eight equations with the unconditional initialization flag. [Replay for indices five and seven](radial_small_prime_terminal.py) · [PARI documentation for thueinit and thue](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Polynomials_and_power_series.html#thue)

Combining with the independent tripling exclusion, a terminal multiplier on a cubefree level is divisible by none of \(3,4,5,7\). If it is greater than two then it has a prime divisor of at least eleven. [Tripling exclusion](radial_integral_triple_exclusion.md)
