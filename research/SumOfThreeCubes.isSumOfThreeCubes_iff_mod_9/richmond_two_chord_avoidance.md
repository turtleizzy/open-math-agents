# Two chords suffice to remove a prescribed set of denominator primes

Let \(A\) be a rational triple of nonzero noncube integer level \(n\), and \(S\) a finite set of primes at least five. At most two chords with coordinate permutations of Richmond's rational points produce another triple of the same level integral at every prime of \(S\). The construction can also preserve integrality at two and three whenever it is present in the input. Two is optimal for this family of companions, even on squarefree levels having a positive pairwise coprime integer triple. The primes that one prescribes enter a polynomial height bound through their product. [Local polynomial certificates](RichmondTwoChordAvoidance.lean) · [Secant law](CubicPath.lean)

## Two orientations

Write \(A=[x:y:z:d]\) in primitive integer coordinates. At a pole \(p\), its reduction is a point of \(x^3+y^3+z^3=0\) at infinity. The Richmond point at parameter \(r\ne0\) is
\[
 B(r)=\frac r{u^2-u+1}(3u-1-u^3,\ 3u(1-u),\ u^3+1),\qquad u=\frac n{9r^3}.
\]
For every prime \(p\ge5\), either this orientation or the interchange of its first two entries admits a unit \(r_p\) such that \(B(r_p)\) is integral and the polar \(\sum x_i^2B_i(r_p)\) is a unit. In fact put \(s=1/r\), \(k=n/9\). The polar polynomial after clearing the unit factors is
\[
 L(u)=(z^2-x^2)u^3-3y^2u^2+3(x^2+y^2)u+(z^2-x^2).
\]
When \(k\ne0\bmod p\), the constant, sextic and cubic coefficients of \(L(ks^3)\) show it is a nonzero polynomial. The product \(s((ks^3)^2-ks^3+1)L(ks^3)\) has degree at most sixteen and therefore has a nonzero value when \(p\ge17\). For \(k=0\bmod p\), the two orientations test \(z^2-x^2\) and \(z^2-y^2\). Equality of all three squares would make the boundary equation a sum of three signs times a nonzero cube, impossible for \(p\ge5\). At \(5,7,11,13\) the finite test uses the projective charts \(x=1\) or \(x=0,y=1\). Lean checks every residue and proves the general statement. The fourth coordinate of the chord is then a unit, since the old fourth coordinate vanishes and the new one and the polar are units. [All-primes theorem and finite tables](RichmondTwoChordAvoidance.lean)

Assign each initial pole in \(S\) to a successful orientation. At the first move clear the poles assigned to it and preserve the primitive projective residues at all other named primes. Do the same with the second orientation. The following specialization supplies the required preservation, so a prime assigned to the second move keeps its original successful test through the first.

Let \(E\) include all named primes, including two or three if desired, and put \(m=\prod_{p\in E}p\). In one move let \(J\subset E\) be the protected primes. Write \(r=U/V\), \(N= n V^3\), \(M=9U^3\). A homogeneous vector for \(B\) is
\[
 \big(U(3NM^2-M^3-N^3),\ U\,3NM(M-N),\ U(N^3+M^3),\ VM(N^2-NM+M^2)\big).
\]
At \(V=0\) its chord with \(A\) equals \(cU^{20}\tau A\), where \(c=3^{12}(x_i+x_j)\) and \(\tau\) interchanges the two nonzero flex coordinates. The sum \(x_i+x_j\) is nonzero because \(n\) is a noncube and \(A\) is affine. Take
\[
 V=\prod_{p\in J}p^{1+v_p(c)},\qquad
 U\equiv1\bmod p\quad(p\in J),\qquad U\equiv r_pV\bmod p\quad(p\in E\setminus J).
\]
Choose \(1\le U\le m\) by CRT. At every protected prime the chord vector is congruent to \(cU^{20}\tau A\) modulo \(p^{1+v_p(c)}\). Its common valuation is exactly \(v_p(c)\), so primitive reduction gives \(\tau A\) projectively. Apply \(\tau\) to the whole output. At an active prime, \(V\) is a unit and the previous polar argument gives a unit fourth coordinate. A move with no active primes can be skipped. In particular each move with an active prime gives an affine point over \(\mathbb Q\). [Homogeneous specialization and flex identity](RichmondTwoChordAvoidance.lean)

If \(H\ge1\) is the largest absolute primitive coordinate of \(A\), then \(V\le 2\cdot3^{12}Hm\). The four Richmond coordinates have absolute value at most \(C(1+|n|)^3(Hm)^{10}\), for an absolute \(C\). The chord coordinates are of bidegree \((2,2)\) with coefficients \(O(1+|n|)\). The height after one move is at most \(C'(1+|n|)^7H^{22}m^{20}\). After at most two it is
\[
 H_{\mathrm{out}}\le C''(1+|n|)^{161}H^{484}m^{460}.
\]
For every \(n=3k\), \(3\nmid k\), an input integral at two and three exists with \(H\ll(1+|n|)^{55}\). Remove the largest cube power of two from \(k\). For odd residual \(k\) the bounded charts give exponent 24 directly. At residual 2-adic valuation one or two they give a 3-integral input of exponent 24. If this has a pole at two, its mixed chord with \(B(1)\), of height \(O((1+|n|)^3)\), gives an input integral at both places of exponent \(1+2\cdot24+2\cdot3=55\). Restoring a removed factor \(2^{3j}\) multiplies affine coordinates by \(2^j\) and preserves the exponent 55. Thus the bound for all named places on these levels is \(O((1+|n|)^{26781}m^{460})\). New primes can divide the denominator in both constructions. [Bounded charts](bounded_three_return.md) · [Mixed chords at two and three](cubic_trace_two_return.md)

## Why one Richmond chord can fail

There are \(\gg X^{1/3}/\log X\) distinct squarefree \(0<n\le X\) in each of the six classes \(n\equiv\pm3\bmod9\) modulo 27 with the following properties. Each \(n\) has at most eight prime factors and a positive pairwise coprime integer representation \(B=(l,b,c)\). The same surface has a rational point \(A\) integral at two and three such that **every** chord of \(A\) with a Richmond point, over all rational nonzero parameters and all six coordinate permutations, retains a pole in \(\{11,23,47\}\).

Start with the following tangent data in the indicated residue fields. Each row has \(F(B)=F(V)=\sum B_i^2V_i=0\) and \(\sum B_iV_i^2\ne0\), where \(F\) is the sum of cubes.

| \(p\) | \(B\bmod p\) | \(V\bmod p\) | \(\sum B_i V_i^2\bmod p\) |
| --- | --- | --- | --- |
| 11 | \((1,6,9)\) | \((4,1,1)\) | 9 |
| 23 | \((1,5,13)\) | \((1,7,1)\) | 6 |
| 47 | \((1,7,36)\) | \((1,1,26)\) | 45 |

Choose fixed positive odd \(l,b\) with these residues, both congruent to the same \(e=\pm1\bmod3\), and \((l,b)=1\). Vary positive odd \(c\) in one progression. Its residue modulo nine can give any level \(3e+9i\bmod27\) since \((e+3j)^3=e+9j\bmod27\). At each displayed prime \(p\) lift \(c\) modulo \(p^2\) so that \(v_p(n)=1\), using the unit derivative \(3c^2\). At primes of \(l\) take \(c\equiv b\), and at primes of \(b\) take \(c\equiv l\). Then \(l,b,c\) are pairwise coprime and \(n=l^3+b^3+c^3\) is a unit at these last primes. Write \(c=c_0+Mj\) with all these congruences imposed. The polynomial
\[
 G(j)=\frac{l^3+b^3+(c_0+Mj)^3}{3\cdot11\cdot23\cdot47}
\]
is integral and a unit at the modulus primes, with the progression taken modulo a multiple of \(3^2\cdot11^2\cdot23^2\cdot47^2\). It is irreducible over \(\mathbb Q\) because \(l^3+b^3\) cannot be a cube by Fermat's theorem for exponent three. Outside the modulus its degree is three and its leading coefficient is a unit, so it has no fixed prime divisor. Booker and Browning's cubic case gives \(\gg J/\log J\) squarefree values with at most four distinct prime factors up to \(j=J\). They are prime to the four removed factors. [Booker and Browning, Theorem 1.1 and Table 1](https://arxiv.org/pdf/1511.00601)

For each such triple let \(V=(-b^2U-c^2W,l^2U,l^2W)\). This is an integral tangent direction. Lift the table at each prime so \(v_p(F(V))=1\). The derivative of \(F\) on the tangent-direction plane at the displayed \(V\) is nonzero, for otherwise the vector of squares \(V_i^2\) would be proportional to \(B_i^2\), giving \(\sum B_iV_i^2=0\). Also take \(U=W=1\bmod12\). At three the entries of \(V\) are \(1\bmod3\), hence \(v_3(F(V))=1\). At two they are \(2,1,1\bmod4\), hence \(v_2(F(V))=1\) and \(\sum B_iV_i^2\) is even. The ordinary tangent third
\[
 A=B-3\frac{\sum B_iV_i^2}{F(V)}V
\]
is integral at two and three and has a simple pole of projective direction \(V\) at each displayed prime.

For \(v_p(n)=1\), every Richmond parameter gives a primitive reduction of the shape \([-h:0:h:d']\) with \(h\ne0\), in its chosen order. For \(v_p(r)\le0\), \(u=n/(9r^3)\) has positive valuation and the affine formula reduced after extracting \(r\) proves this. For \(v_p(r)>0\), \(u\) has negative valuation and the two extreme coordinates are asymptotic to \(\mp ru\), with \(v_p(ru)=1-2v_p(r)<0\). In both cases the off-axis entries of the projective direction are opposite. Match those two positions to the prime in the table at which the corresponding entries of \(V\) are equal. In that order write \(A=[x:y:x:0]\), with \(x\ne0\), modulo \(p\). Its first polar against the Richmond reduction vanishes. The other polar is \(2h^2x\ne0\). The primitive chord therefore remains the boundary point \(A\bmod p\). This holds even if a coordinate permutation is applied to the output. [Kernel-checked obstruction and tangent data](RichmondTwoChordAvoidance.lean)

For example \(B=(1,69097,14089)\) has squarefree level \(332693064962643=3\cdot7\cdot11\cdot23\cdot47\cdot1332312413\). In the tangent formula \(U=136489,\ W=48577\) give the stated three pole directions. The squarefree density, CRT specialization and height inequalities above are written proofs. Lean checks the all-primes polar statement, the homogeneous identities and the finite obstructions.
