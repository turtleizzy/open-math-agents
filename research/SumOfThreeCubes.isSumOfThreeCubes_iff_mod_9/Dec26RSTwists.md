# Which cyclic algebra contains the grid matrix?

Write \(K,E,L,\sigma,\theta,\omega\) as in [Quadratics](Dec26RSQuadratics.md). The level \(n\in\mathbb Z\) is a noncube. Fix one oriented lift of \(a^3+b^3+c^3=n\) with integer coordinate \(a\) and ordered residual pair \(b,c\). Thus
\[
 M=A B\bar B/\delta=\theta-a,\qquad R=NB/q=b+\omega c,\qquad
 s=N_K A/\delta^2=b+c,\qquad \delta=q\bar q.
\]
Here \(N=N_{L/E}\). The choice of which tritangent to use changes the phase of the matrix algebra. The algebra below comes from the two planes of [Quadratics](Dec26RSQuadratics.md#lifting-an-actual-solution).

The [Lean file](Dec26RSTwists.lean) checks both diagonal phase expansions, the norm residues modulo nine by kernel computation, and the conversion from that congruence to the coordinates. The derivation of the matrix products and the local and global field arguments are on paper.

## An exact matrix test

For arbitrary grid inputs \(A\in K,\ B\in L,\ q\in E^\times\), retain the defining products \(M,R,s\) but now write
\[
 M=m+l\theta+h\theta^2,\qquad R=p+\omega r,\qquad m,l,h,p,r\in\mathbb Q.
\]
Let \(A_i=\sigma^i A,\ B_i=\sigma^i B,\ C_i=\sigma^i\bar B\), with indices modulo three. Set
\[
 k=(q,\bar q,\bar q),\qquad k'_i=\delta/k_i,\qquad
 \Theta=\operatorname{diag}(\theta,\omega\theta,\omega^2\theta).
\]
Define the matrix \(H\) by
\[
        H_{ii}=A_i,\qquad H_{i+1,i+2}=k_iB_i,\qquad
        H_{i+2,i+1}=k'_i C_i .
\]
Then
\[
 \frac{\det H}{\delta^2}=s+2p-r-3m,\qquad
 \left(\frac{\operatorname{tr}(\Theta^i\operatorname{adj}(H)\Theta^j H)}
                   {3n\delta^2}\right)_{i,j=1,2}
      =\begin{pmatrix}
         -3l & s-p-r\\
         s-p+2r & -3nh
        \end{pmatrix}.                                                   \tag{1}
\]
Indeed the determinant has positive terms \(N_K A,\ \delta\bar q NB,\ \delta q N\bar B\) and the three others sum to \(-\delta^2\operatorname{Tr}_{K/\mathbb Q}M\). In the \(ii\) entry of \(\operatorname{adj}(H)H/\delta^2\), the three terms at inner indices \(i,i-1,i+1\) are respectively
\[
      s-\sigma^i M,\qquad R-\sigma^{i+1}M,\qquad
                     \bar R-\sigma^{i-1}M.
\]
Thus the corresponding diagonal entries with \(\Theta\) inserted between the factors are \(\theta_i(s-p+2r)-3l\theta_i^2\), where \(\theta_i=\omega^i\theta\). With \(\Theta^2\) inserted they are \(\theta_i^2(s-p-r)-3nh\theta_i\). Taking the traces proves (1).

Consequently the scalar grid equations are exactly the conditions that the first row of the trace matrix be \((-3,0)\) and the bottom right entry vanish. Include \(m,p,r\in\mathbb Z\) for integrality. Indeed taking norms gives \((-m)^3+p^3+r^3=n\). At an actual lift \(\det H=3\delta^2(a+b)\ne0\) and
\[
  \operatorname{diag}(H^{-1}\Theta^2H)=0,\qquad
  (H^{-1}\Theta H)_{ii}=\frac{\theta_i(c-\theta_i)}{a+b}.
\]
For \(q=1\), let \(D_i=\sigma^i D\) in the two-lift equations of Quadratics. The first two of those quadratics directly say
\[
           \operatorname{adj} H(A,B)=
              \operatorname{diag}(D_0,D_1,D_2)\,H(U,\bar V).
\]
This accounts for the two kinds of quadratic products in that reduction.

## The algebra and its phase

Represent \(L\) by diagonal matrices \([x]=\operatorname{diag}(\sigma^i x)\). Let \(\xi\) have entries \(\xi_{i+1,i+2}=k_i\), all others zero. Then
\[
   \xi^3=\delta\bar q,\qquad \xi[x]=[\sigma x]\xi,\qquad
   H=[A]+[\sigma^2 B]\xi+\delta[\sigma\bar B]\xi^{-1}.
\]
This lies in the cyclic algebra over \(E\) with the indicated parameter. It descends by the semilinear involution \([x]\mapsto[\bar x],\ \xi\mapsto\delta\xi^{-1}\), which preserves the relations because \(\bar{\phantom x}\sigma=\sigma^{-1}\bar{\phantom x}\). The fixed subalgebra over \(\mathbb Q\) consists precisely of these \(H\).

For \(q=1\) the displayed model is split. Indeed the action on \(x\in K\) is the rational linear map \(x\mapsto Ax+\sigma^2 B\,\sigma x+\sigma\bar B\,\sigma^2 x\). Its matrix on the three embeddings is \(H\), and the family has dimension nine. More generally the cyclic algebra over \(E\) splits precisely when \(\delta\bar q\), equivalently \(q/\bar q\), is in \(N(L^\times)\). The equivalence of the two parameters follows from \(\delta\bar q=(q/\bar q)\bar q^3\). For the splitting criterion, if \(\delta\bar q=N y\), use \(\xi:x\mapsto y\sigma x\) on \(L\) over \(E\). Conversely on any split three-dimensional representation, \(L\) acts on a space of dimension one over itself and the commutation relation forces this form for \(\xi\).

Replacing \(k_0\) by \(\omega k_0\), hence \(k'_0\) by \(\omega^2 k'_0\), changes the parameter to \(\omega\delta\bar q\). In that convention the determinant divided by \(\delta^2\) becomes \(s+\omega R+\omega^2\bar R-3m=s-p-r-3m\), which equals \(3a\) on a lift. This explains how the ninth-root phase \(\xi^3=\omega\) can occur at \(q=1\). The two conventions give different determinant functionals.

## Computing the class from the coordinates

Here use \(C_a=b+\omega c,\ C_b=c+\omega a,\ C_c=a+\omega b\) for the residual Eisenstein integers. Denote by \(\{x\}\) a class in \(E^\times/N(L^\times)\). Since \(NB=q C_a\), the class of the first matrix parameter is
\[
             \{q/\bar q\}=\{\bar C_a/C_a\}.
\]
The norm identity of Quadratics yields the exact relation
\[
 N\left(\frac{a+b+\omega c-\theta}{a+b+\omega^2c-\theta}\right)
    =\omega^2 \frac{C_a/\bar C_a}{C_b/\bar C_b}.
\]
Therefore the three cyclic parameter classes differ by a fixed power of \(\{\omega\}\). In particular one cyclic orientation gives a split algebra precisely if the first parameter class lies in the subgroup generated by \(\{\omega\}\).

## The place at three

Take \(n=3u,\ 3\nmid u\). Every integral solution has \(a,b,c\) units of a common residue modulo three. For the first orientation,
\[
 \boxed{\quad q/\bar q\text{ is a norm at three}
                  \ \Longleftrightarrow\ a\equiv b\pmod9 .\quad}         \tag{2}
\]
Equivalently \(b\equiv u^2c\bmod9\). The conclusion concerns the actual coordinates of the lift. In particular if \(u\not\equiv\pm1\bmod9\), precisely one of the three cyclic parameter classes splits locally there. If \(u\equiv\pm1\bmod9\), either all three do, or none do.

For the calculation put \(\pi=1-\omega\) and complete \(E\) at \(\pi\). In the cubic extension generated by \(\theta\), set
\[
         t=\theta^2/\pi,\qquad t^3=d=\pi\omega u^2.
\]
This is Eisenstein since \(\pi^2=-3\omega\). Its root is a uniformizer, and \(1,t,t^2\) give an integral basis locally by the distinct valuations modulo three of the three terms. Any element of unit norm must be a unit. For \(x+y t+z t^2\) with \(x\) a unit, its norm modulo nine, equivalently modulo \(\pi^4\), is of the form
\[
                 \pm(1+d i+d^2 j-3d i j),\qquad i,j\in\{0,1,-1\}.
\]
Indeed \(x^3\equiv\pm1\bmod9\), since the units modulo \(\pi^2\) are represented by the six roots of unity. Divide by \(x\) and take \(i,j\) representing \(y/x,z/x\bmod\pi\). Cubes agree modulo \(\pi^3\) when their inputs agree modulo \(\pi\). All nine displayed positive-sign expressions are attained by taking those representatives. Every element of \(1+\pi^4\mathcal O_E\) locally is a cube. To see this, expand \((1+\pi^2 y)^3\), subtract one and divide by \(\pi^4\). The resulting polynomial is linear modulo \(\pi\) with unit derivative since \(3/\pi^2\) is a unit, so Hensel's lemma applies.

The ratio \(C_a/\bar C_a\) is congruent to \(\omega\bmod\pi^3\), since \(b\equiv c\bmod3\). Its norm test therefore forces the plus sign, \(i=-1,\ j=-1\), successively modulo \(\pi,\pi^2,\pi^3\), using \(d\equiv\pi-\pi^2\bmod\pi^3\). The final condition is
\[
 \frac{b+\omega c}{b+\omega^2 c}\equiv 1-4d-d^2\pmod9.
\]
Writing \(b/c=1+3v,\ u^2=1+3w\) in \(\mathbb Z_3\), the left and right sides are \(\omega+3v(2+\omega)\) and \(\omega+3w(2+\omega)\) respectively modulo nine. Thus the condition is \(b\equiv u^2 c\bmod9\), since \(2+\omega\) has \(\pi\)-valuation one.

Finally let \(a=e+3A_0,\ b=e+3B_0,\ c=e+3C_0\) with \(e=\pm1\). Cubing gives \(u\equiv e+3(A_0+B_0+C_0)\bmod9\). Hence \(b-u^2c\equiv3(A_0-B_0)\bmod9\), proving (2). The trichotomy follows since three residues modulo three have sum zero exactly when all are equal or all are distinct.

## A global consequence for restricted levels

Suppose \(u\not\equiv\pm1\bmod9\) and just one rational prime \(p\ne3\) occurs in \(u\) with exponent not divisible by three. Then any actual solution admits a cyclic orientation whose first algebra splits over \(E\). Use the orientation from (2). Indeed at a prime of \(E\) away from \(3,p\), remove the cube part of \(n\) from the defining radicand. This gives an unramified or split extension. In the nonsplit case the unit part is a noncube in the residue field, so \(v(n-a^3)=\min(v(n),3v(a))\) is a multiple of three. The product \((b+c) C_a\bar C_a\) is \(n-a^3\). Removing the common uniformizer power of \(b,c\), at most one of the three remaining factors is a nonunit since their linear forms are pairwise independent modulo the prime. Its valuation, if positive, is consequently a multiple of three. Thus the ratio \(C_a/\bar C_a\) has valuation divisible by three and is a norm from the unramified extension. This leaves only places over \(p\), since the infinite places are complex. If there are two such places the local invariants of the cyclic algebra are equal by the semilinear involution of the algebra. Their order divides three. The [global invariant exact sequence, Milne, Chapter VIII](https://www.jmilne.org/math/CourseNotes/CFTc.pdf#page=250) now gives vanishing of every local invariant whether there are one or two places, and hence global splitting. This is a necessary matrix property of an existing solution. It does not provide the integral entries of \(H\).
