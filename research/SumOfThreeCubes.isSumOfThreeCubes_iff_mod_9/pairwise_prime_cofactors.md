# Pairwise coprime coordinates for \(114p\)

Every reduced residue class \(r\bmod M\) contains arbitrarily large primes \(p\) such that \(114p=x^3+y^3+z^3\) with three distinct, pairwise coprime integer coordinates. One example in the class \(1\bmod114\) is \(p=4561\), with \((x,y,z)=(23,83,-40)\).

Lean checks the example directly. For the general theorem it checks the implication from the translated binary-cubic prime-values theorem of Heath-Brown and Moroz, supplied as the explicit hypothesis <code>TranslatedPrimeValues</code>. Both declarations use only <code>propext</code>, <code>Classical.choice</code>, and <code>Quot.sound</code>. [Final Lean theorem](PairwisePrimeCofactors.lean) and [Heath-Brown and Moroz, Theorem 1](https://doi.org/10.1112/S0024611503014497)

Set \(K=114M\) and choose \(s\equiv r\bmod M\) coprime to \(K\). Choose integers \(a,b,c\) with \(a,b>0,\ c>2b\), such that
\[
 a^3+b^3+c^3\equiv114s\bmod114K
\]
and at least two of \(a,b,c\) are units at each prime of \(K\). At a prime \(q\ne3\) dividing \(114s\), lift \((1,-1,0)\) by changing the first coordinate. At \(q\ne3\) away from \(114s\), begin with any local solution modulo \(q\). If two coordinates vanish, replace those zeros by \(1,-1\). Since the sum is a unit, multiplying the triple by a scalar congruent to one modulo \(q\) supplies the required higher-power lift. At 3, start with three signs \((1,1,1)\) or \((-1,-1,-1)\) according to \(114s\bmod9\). The cubes of units congruent to one modulo 3 attain every integer congruent to one modulo 9 in \(\mathbf Z_3\). Combine the lifts by CRT, then add multiples of \(114K\) to arrange the inequalities. [Local construction](PairwisePrimeCofactorSeed.lean)

Let \(t=(9,-6,-8)\), whose cubes sum to 1, and \(A=(a,b,c)\). The three integer coordinates \(A_iU+114t_iV\) have sum of cubes \(114F(U,V)\) for an integral binary cubic \(F\) with leading coefficient \(g=(a^3+b^3+c^3)/114\) and last coefficient \(114^2\). Its rational zeros would give a Fermat triple with one zero coordinate and the other two opposite. The plane's normal vector
\[
 (6c-8b,\ 9c+8a,\ -6a-9b)
\]
has distinct, nonzero coordinates by the inequalities on \(A\). The plane thus contains none of those three rational projective points, so \(F\) is irreducible.

Choose \(W\ne0\) congruent to one modulo \(K\) and divisible by all primes outside \(K\) that divide a determinant \(A_i t_j-A_j t_i\). Put \(U=Wu,\ V=Kv\). The resulting cubic has coprime endpoint coefficients \(gW^3,114^2K^3\), and its first endpoint gives the residue \(s\bmod M\). The translated prime-values theorem supplies the required unbounded primes. Any prime value of \(F(U,V)\) forces \(\gcd(U,V)=1\) by homogeneity.

If \(q\mid K\), then \(V\equiv0\bmod q\), \(U\) is a unit, and the seed already gives two units among the three output coordinates. At a determinant prime outside \(K\) one has \(U\equiv0\bmod q\). Then \(V\) and all three \(114t_i\) are units. At each remaining prime the invertible pair determinants preclude two simultaneous zero coordinates. Finally, if two output coordinates coincide then reduction modulo 19 gives \(2x^3+z^3=0\). The only such pair over \(\mathbf F_{19}\) is \((0,0)\), contradicting their coprimality. [Cubic and determinant sieve](PairwisePrimeCofactorCore.lean)
