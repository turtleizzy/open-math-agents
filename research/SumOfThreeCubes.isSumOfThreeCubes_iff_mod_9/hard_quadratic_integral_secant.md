# Integral third intersections at hard squarefree levels

There are \(\gg\sqrt X\) distinct **squarefree** levels \(|n|\le X\), \(n\equiv3\bmod9\), at which four rational triples have pairwise coprime common denominators, each tending to infinity. The lines from the first triple through each of the other three meet the same cubic surface a third time at **three distinct integral triples**. The targets have their original scale. Negating the coordinates gives the other hard residue class. A separate Pell construction below starts with the earlier quadratic family and recovers an integral point at infinitely many of its original levels.

## Three outputs on one plane

Take \(n=3-18v^2\). The following triples have cube sum \(n\).
\[
\begin{split}
 R(v)&=(1+48v^3-3v,\ 1-48v^3+3v,\ 1-24v^2),\\
 H(v)&=(9v^4+24v^3+18v^2-5,\
       -9v^4-24v^3-18v^2+3v+4,\
       -9v^3-15v^2-3v+4).
\end{split}
\]
The third triple is \(H(-v)\). All three lie on \(z=n-(1+3v^2)(x+y)\). The cubic triple comes from the identity \((t^3+3at)^2-(t^2+2a)^3=-3a^2t^2-8a^3\). For the quartic triple impose a linear pair sum \(t\) and write the pair as \((t+W)/2,(t-W)/2\). Requiring \(4Z^3+t^3+3tW^2\) to have degree at most two gives a polynomial branch with \(Z=-3t^3+bt^2-b^2t/12+1/3\) and target \(bt^2/12-b^2t/144+1/27\). Taking \(b=-8,\ t=v-1/3\) and multiplying the coordinates by three gives \(H\). For large \(v>0\), \(R\) differs from each quartic triple even up to permutation by the growth of its largest coordinate. The cubic coordinates of the quartic triples differ, and their other two coordinates have quartic growth. [Kernel-checked surface identities](HardQuadraticSecant.lean)

Write \(A*B\) for the ordinary third intersection on the line through \(A,B\), and \(\tau\) for interchange of the first two coordinates. Start with \(P=\tau(R*H)\) and take \(Q_R=R*P,\ Q_H=H*P,\ Q_{\bar H}=H(-v)*P\). The four rational functions are explicit. For example, with \(V=B-A\) the third parameter on \(A+sV\) equals \(3\sum_i A_i^2V_i/\sum_i V_i^3\). The formulas and their three reverse intersections are verified directly. The selection uses the integral polynomial sections in its construction. Its assertions concern the denominators actually attained by the four inputs and their global cancellation on this family. [Symbolic replay](hard_quadratic_secant_verify.py) · [Homogeneous coordinates and collinearity](HardQuadraticSecant.lean)

In the order \(P,Q_R,Q_H,Q_{\bar H}\), the reduced rational functions have common polynomial denominators \(d_i(v)\) of degrees \(5,13,15,11\). Their first numerators are coprime to the corresponding denominator in \(\mathbb Q[v]\). In particular the **actual reduced common denominators** at large integer \(v\) have orders \(v^5,v^{13},v^{15},v^{11}\). For the lower bounds the Lean module exhibits a constant integer Bézout combination of the first numerator and its denominator in each case. Any positive affine denominator \(e\) therefore satisfies \(d_i(v)\mid c_i e\) for a fixed nonzero constant \(c_i\). It also proves \(d_i(7+w)>w^{\deg d_i}\) for \(w\ge0\). The upper bounds follow by clearing with the displayed homogeneous denominator. Once the four reduced denominators are coprime and exceed one, all four inputs are distinct and differ from the integral outputs. A rational line contained in the surface would have direction \((a,-a,0)\) up to permutation by Fermat's theorem for exponent three. Vanishing of its quadratic coefficient forces the sum of the two varying coordinates to be zero, making \(n\) a cube. Our levels are noncubes, so each stated third intersection is unique. [Kernel-checked growth and divisibility](HardQuadraticSecantGrowth.lean)

At \(v=7\) the four clearing denominators are \(452541,\ 249152014809874855,\ 1683059759737538743,\ 207888349612\), pairwise coprime. Each pair of denominator polynomials has a constant nonzero integer Bézout combination. Let \(M\) be a common multiple of the six constants. For \(v\equiv7\bmod M\), any prime common to two specialized denominators would divide their Bézout constant, then would divide their two values at 7. Lean proves the six coprimality statements including these integer certificates. The quadratic \(3-18(7+Mk)^2\) has no fixed square divisor, since its value at zero is \(-879=-3\cdot293\). Its roots are simple in characteristic zero. The classical squarefree-value theorem for quadratics gives positive density of squarefree values among the integer parameters \(k\). Taking positive \(k\) produces distinct levels and the claimed \(\gg\sqrt X\) bound. The implied constant depends on this fixed progression. [Kernel-checked progression](HardQuadraticSecantCoprime.lean) · [Squarefree polynomial values](https://doi.org/10.1515/crll.1968.229.147)

## A chord from the original quadratic marks

Return to \(n(v)=11232v^2+40014v+23925\) and the earlier mark \(P(v)=(A/e,B/e,Z)\) with \(e=81v^2+117v+43\). At every integral point of the conic
\[
 u^2=1872v^2+6669v+4806
\]
the triple \(R=(1-u,1+u,-17)\) has the **same** cube sum \(n(v)\). For the seed \(v=-1,\ u=3\), the original point, its companion, and the third intersection are
\[
 (25/7,-107/7,-11),\qquad
 (-11423/2052,3727/228,-21383/1026),\qquad
 (-2,4,-17).
\]
The common denominators are \(7,2052,1\), and the level is \(-4857=-3\cdot1619\), squarefree. [Original formulas](hard_quadratic_coordinate.md) · [Kernel-checked seed, congruence certificate, and Pell construction](HardQuadraticPellSecant.lean)

To obtain infinitely many integral inputs, write \(w=v+1\). The norm equation becomes
\[
 (8u)^2-13(96w+75)^2=-72549 .
\]
Multiplication by \(842401+233640\sqrt{13}\), of norm one, gives the integral affine recursion
\[
 w'=842401w+19470u+658125,\qquad u'=36447840w+842401u+28474875.
\]
It preserves the equation and gives an unbounded positive orbit from \((w,u)=(0,3)\). Its integral linear part has determinant one. Consequently its reduction is a permutation of the two-dimensional residue space modulo every positive integer. Taking powers in the orbit preserves any prescribed congruence of this seed.

For the coprimality with the second input \(Q=P*R\), use the actual minimal denominator \(d\) of \(P\). Set \(V=d(P-R)\), \(a=\sum_iR_i^2V_i,\ b=\sum_iR_iV_i^2\). Expanding along the line gives \(Q=R-aV/(b+da)\) whenever the denominator is nonzero. At a prime \(p\mid d\), the first two entries of \(V\) are units and the third is zero modulo \(p\). The first two cubes add to zero there. If \(Q\) also has a pole, then \(b=0\bmod p\). Cubing \(R_1 V_1^2=-R_2 V_2^2\) gives \(R_1^3+R_2^3=0\bmod p\), hence \(p\mid n(v)+4913\). A common prime must divide \(e(v)\) and \(n(v)+4913\). Their explicit Bézout constant is \(169462118=2\cdot7\cdot211\cdot57367\). Preserve \(v=-1,\ u=3\) modulo this constant. Then \(e(v)\equiv7\) at its prime factors, ruling out all except seven. At seven use the same formula with the original clearing denominator \(e\) and \(V=e(P-R)\). At the seed \(V=(39,-135,42)\) and \(b+ea=110808\) is a unit modulo seven, so the congruence makes \(Q\) integral at seven as well.

Both inputs have growing denominators on this suborbit. The earlier calculation gives \(\operatorname{den}(P)\asymp v^2\). For \(w\ne0\), put \(s=(u-3)/w\). Then
\[
 w=(2925-6s)/(s^2-1872),\qquad u=3+sw .
\]
On the positive orbit \(s\longrightarrow\sqrt{1872}\). In lowest terms \(s=a/b,\ b>0\), the integer \(a^2-1872b^2\) is prime to \(b\) and divides \(2925b-6a\). It therefore divides \(2925^2-36\cdot1872\), by substitution modulo that norm. This gives \(b\asymp\sqrt w\). The exact rational function \(Q_x(s)=P_1(s)/G(s)\) computed by the symbolic verifier has coprime numerator and denominator of degree 18, with \(\gcd(G,s^2-1872)=1\). Their two degree-18 homogenizations have a bounded common divisor on primitive integer pairs by their nonzero resultant. Thus the reduced denominator of \(Q_x\) is of order \(b^{18}\). The two other denominator polynomials are constant multiples of \((s^2-1872)G(s)\). Their numerator and denominator degrees are 20, and the extra homogeneous factor \(a^2-1872b^2\) is bounded. It follows that the actual common denominator of \(Q\) is \(\asymp b^{18}\asymp v^9\). The finitely many exceptional parameters in the chord formulas can be omitted. The positive orbit consequently supplies two coprime unbounded denominators with an integral third intersection at the original level. [Exact rational parametrization and polynomial checks](hard_quadratic_secant_verify.py)

Infinitude of squarefree levels along this particular Pell sequence is unproved here. The first construction gives squarefree levels by an unrestricted one-variable quadratic sieve. Neither construction supplies an integral endpoint at an arbitrary prescribed admissible level.
