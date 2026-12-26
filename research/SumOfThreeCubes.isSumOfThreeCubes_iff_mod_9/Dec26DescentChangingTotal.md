# Testing all total-plane halves above one prescribed incoming pair

Let \(A,B\) be integers prime to three with \(27\mid A^3+B^3\). Fix these two numerators and allow \(w\) to vary. Write \(S=A+B, U=A-B\), \(s=S/3, u=U/3\) and \(n=w^3+(A^3+B^3)/27\). The old rational triple is \((A/3,B/3,w)\), with total \(s+w\). A hard level has residue 3 or 6 modulo nine.

For a successful example take \(A+B=27c\), \(3\nmid c\) and, after exchanging the pair if necessary, \(A-B=23c+30j\). At \(w=3(j-c)\), the output
\[
 (-8c-9j,\ 4c+3j,\ 10c+9j)
\]
is integral and the old pair is \((25c+15j,2c-15j)\). This is the inverse reading of the slope \(1:2\) half from the earlier fixed-total criterion. The new calculation below treats the entire family of total planes through the two prescribed coordinates. [Lean identity and elimination](Dec26DescentChangingTotal.lean) · [Earlier fixed-total test](ramified_fiber_saturation.md)

## A finite list independent of the free coordinate

On a smooth total-plane cubic, the three complementary coordinates of the old point are \(s, B/3+w,A/3+w\). For a rational half with complementary coordinates \(a,b,c\), put \(t=(a-b)/(a-c)\) and \(H=a-c\). A repeated coordinate doubles to the boundary, so \(t\) is finite and is neither 0 nor 1. Up to ordering and boundary translation the complement-doubling formula makes the three old complements
\[
 b/[t(1-t)],\quad -a(1-t)^2/t,\quad -ct^2/(1-t).
\]
Any prescribed old complement can be placed in the first position by a cyclic translation of the half. Multiplication by two permutes the boundary subgroup of order three. Set the first complement to \(s\); then \(b=st(1-t),\ a=b+tH,\ c=b-(1-t)H\). The other two, in a suitable order, are \(-s(1-t)^3-H(1-t)^2\) and \(-st^3+Ht^2\). Subtracting the first expression from the second gives \(u\). With \(z=2t-1\), the difference and total equations give
\[
 2H(1+z^2)=4u+sz(z^2+3),\qquad
 8(w+s)=3s(1-z^2)+4zH .
\]
Eliminating \(H\) produces \(8(1+z^2)w=-s(1+z^2)^2+8uz-4s\). Write \(z=h/k\) in lowest terms, \(k>0\), and \(L=h^2+k^2\). The integral equation and its consequences are
\[
 24 k^2 L w=-SL^2+8Uh k^3-4Sk^4,\quad
 k^2\mid S,\quad L\mid16(S^2+4U^2),\quad L\mid4(2Uh-Sk).
\]
The first divisibility uses \((k,L)=1\). For the norm bound multiply the last divisibility by \(4(2Uh+Sk)\) and use \(h^2\equiv-k^2\pmod L\). Each primitive pair on the resulting finite list fixes \(w\). Conversely test integrality of \(w\), exclude the repeated differences and singular fibers, recover \(H,a,b,c\) above, and directly test the doubling identity and desired integrality of the three output coordinates. This is a finite test for all these free coordinates and rational halves, including ones with nonintegral outputs. The integer elimination, divisibilities and Gaussian factorization are kernel-checked. [Lean bounds](Dec26DescentChangingTotal.lean)

The case \(3\nmid D=(A^3+B^3)/27\) on a hard target is simpler: \(w\) is a unit mod 3 and \(s+w\) is a unit, whereas the sum of any integral triple on that level is zero mod 3. Otherwise a hard free coordinate is a multiple of three and \(v_3(S)=3\).

## A moving-plane obstruction at prime differences

There is a set of positive relative lower density among primes \(U\equiv1\pmod{63}\) such that the pair \(A=(27+U)/2,B=(27-U)/2\) has the following property. For **every** multiple \(w\) of three the incoming triple has no integral division of any nonzero index on its total plane, including division up to boundary translation. Its level always satisfies \(n\equiv3\pmod9\). The obstruction also excludes the opposite-slope affine return, since \(D=(729+3U^2)/4\equiv1\pmod7\). It is confined to these operations.

First exclude all rational halves at every integer \(w\). At \(S=27\), the only possible positive \(k\) are 1 and 3. For \(k=1\), the equation mod 3 forces \(3\mid h\); \(h=0\) would give the nonintegral \(w=-45/8\). For \(k=3\), primitivity makes \(h\) a unit at 3. In every case under consideration \(L=h^2+k^2\) has an odd prime factor: if \(h\) is even then \(L>1\) is odd; if it is odd then \(L>2\) is 2 modulo 8. These primes are 1 modulo 4 since \((h,k)=1\), and in particular are at least five.

Define \(H_0=4(2Uh-Sk)/L\). As \(h\mid k(4S+kH_0)\) and \((h,k)=1\), there is an integer \(j\) with
\[
 hj-kH_0=4S,\qquad hH_0+kj=8U,\qquad jL=4Sh+8kU .
\]
If \(j=0\), then \(27h=-2kU\), impossible by 3-adic valuations for \(k=1,3\) and \(3\nmid U\). Thus \(L\le4|Sh|+8k|U|\), giving \(|h|\ll\sqrt{1+U}\) with an absolute constant.

Fix a cutoff \(Z\). For each possible \((h,k)\) with \(0<|h|\le Z\), select an odd prime factor \(p\) of \(L\). At these primes prescribe a nonzero residue for \(U\) outside the at most two roots of \(27^2+4U^2\). This is compatible with \(U\equiv1\pmod{63}\); 7 cannot divide a primitive sum of two squares. Let \(M\) denote the full modulus, including parity. All corresponding small directions fail. Any remaining direction having an odd common factor of \(L\) and \(M\) also fails, by the same norm restriction or the primitive-square residues at 3 and 7.

For each other \(h,k\), put \(d=L/\gcd(L,8)\). The relation \(L\mid8Uh-4Sk\) implies at most one residue for \(U\) modulo \(d\), since \((h,L)=1\); incompatibility already eliminates that direction. In the compatible case \(d\) is odd and coprime to \(M\). If the combined class is not a unit, its possible prime \(U\) divides the constant \(4Sk\) since \(d\mid4Sk\) modulo \((U,d)\), so no large prime arises. For \(Z<|h|\le X^{1/4}\), the Brun–Titchmarsh bound gives at most \(O(X/[\varphi(M)\varphi(d)\log X])\) primes \(U\le X\) per direction once \(X\) is large relative to the fixed \(M\). The sum of the terms \(1/\varphi(d)\) beyond \(Z\) tends to zero independently of \(M\), since \(d\gg h^2\) and \(1/\varphi(d)\ll_\epsilon d^{-1+\epsilon}\). For \(X^{1/4}<|h|\ll\sqrt X\), ordinary progression counting gives at most \(O(X^{3/4}+\sqrt X)\) possibilities. Choose \(Z\) sufficiently large before freezing \(M\). The prime number theorem in the fixed reduced progression then leaves \(\gg X/[\varphi(M)\log X]\) primes with no rational half at any integer \(w\). [Brun–Titchmarsh and the prime number theorem in progressions](https://doi.org/10.1090/coll/053)

Next exclude rational thirds at every hard \(w\). The earlier tripling identity requires at least one of the three pairwise ratios of the complementary factors to be a rational cube, allowing all boundary shifts. These factors are \(9,(3w+A)/3,(3w+B)/3\). Since \(3\mid w\) and \(A,B\equiv\pm5\pmod9\), neither \((3w+A)/27\) nor \((3w+B)/27\) is a rational cube. If the ratio of the two moving factors were a cube, the two integer numerators would be \(\delta r^3,\delta t^3\) for integers \(\delta,r,t\) with \((r,t)=1\). Hence \(\delta\mid U\) and \(U/\delta=r^3-t^3\). The residues of \(r,t\) are opposite units mod 3, making this difference \(\pm2\pmod9\). Every signed divisor of the prime \(U\equiv1\pmod9\) is \(\pm1\pmod9\), a contradiction. [Earlier tripling identity](RamifiedTripling.lean)

All these hard total planes are smooth. They cannot have \(n=(w+9)^3\) at valuation one. For \(w=3v\) the other possible singular relation \(9n=(w+9)^3\) gives
\[
 U^2=-(2v-3)^2(8v+15).
\]
It forces \(v\le-2\), so \(|2v-3|\ge7\) divides \(U\); primality gives equality and \(-8v-15=1\), whence \(U=7\). This value is outside the progression.

On the minimal total Weierstrass model at 3 the reduction is additive. Its three smooth rational residue points are the three boundary reductions. The old point has smooth reduction up to a boundary shift, while any integral triple lies in a singular residue class. These facts and minimality on these levels follow also from the earlier local calculation. The geometric component group of additive reduction has order 1, 2, 3, or 4 by the Kodaira–Néron table. Therefore an index carrying an integral point to the old point up to boundary has a factor 2 or 3. Either would give a rational half or third of a boundary translate, excluded above. This last implication, the prime sieve, and the elliptic geometry are paper arguments. [Earlier local calculation](ramified_fiber_saturation.md) · [Tate, reduction table](https://wstein.org/Tables/antwerp/tate/tate.pdf#page=9)

For an explicit case choose \(U=379\). The norm bound with \(k=1,3\) gives \(h^2+k^2\mid9204688\). For \(k=3\) no such primitive \(h\) exists; for \(k=1\) only \(h=0,\pm1\) remain and none gives integral \(w\). The finite exclusion is kernel-checked. At \(w=-48\) the prescribed old numerators are \((203,-176,-144)\), and the level \(-2679\) has the integral triple \((-14,4,1)\) on a different total plane. [Lean example](Dec26DescentChangingTotal.lean)
