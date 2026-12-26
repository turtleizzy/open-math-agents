# Three homogeneous quadratic equations and one scalar normalization

## The criterion

Fix a noncube integer \(n\). Use
\[
  \theta=\sqrt[3]n,\quad \omega^2+\omega+1=0,\quad
  K=\mathbb Q(\theta),\quad E=\mathbb Q(\omega),\quad L=E(\theta).
\]
Take the real cube root, \(\sigma\theta=\omega\theta,\ \sigma\omega=\omega\), and write a bar for complex conjugation. Write \(N_K=N_{K/\mathbb Q}\), \(N=N_{L/E}\). For \(M\in K\), \([1]M,[\theta]M,[\theta^2]M\) denote coefficients in the power basis.

Choose \(q\in\mathbb Z[\omega]\setminus\{0\}\), \(e\) a positive integer, with
\[
       \delta=q\bar q,\qquad \delta,e\le 2239488 n^2,\qquad
       J=9 n^2\delta^2 e^2 .
\]
Take
\[
 A,D\in\mathbb Z[\theta],\quad B\in\mathbb Z[\omega,\theta],\qquad
 U\in J^{-1}\mathbb Z[\theta],\quad V\in J^{-1}\mathbb Z[\omega,\theta].
\]
Consider the three homogeneous quadratic equations
\[
\begin{aligned}
 \frac{\sigma A\,\sigma^2 A}{\delta^2}-\frac{B\bar B}{\delta}
        &=UD,\\
 \frac{\sigma B\,\sigma^2 B}{q}-\frac{A\bar B}{\delta}
        &=V\sigma^2D,\\
 (1-\omega)\frac{D\,\sigma D}{e^2}
        &=VB-\omega\sigma^2(UA).
\end{aligned}                                                            \tag{1}
\]
The first equation is in \(K\), the others in \(L\). Thus these are fifteen scalar quadratics in 21 integral coordinates upon clearing fixed denominators. Put
\[
      M=\frac{A B\bar B}{\delta},\qquad R=\frac{N B}{q}.
\]
Use one scalar cubic equation and the fixed congruences
\[
             [\theta]M=1,\qquad [1]M\in\mathbb Z,\qquad R\in\mathbb Z[\omega].
                                                                            \tag{2}
\]

**Theorem.** There is an integral representation of \(n\) by three signed cubes if and only if some such \(q,e,A,B,D,U,V\) satisfy (1)–(2). More precisely, write \(R=p+\omega r\). Then
\[
                 n=(-[1]M)^3+p^3+r^3 .
\]
Every ordered integral representation of height \(H=\max(|a|,|b|,|c|)\) lifts to (1)–(2) with **all 21 coordinates** \(O_n(H^{1/3})\), including after clearing the indicated denominators. Without the normalization, the same equations and congruences give cube sum \(n([\theta]M)^3\) with rational \([\theta]M\).

This is a reduction of the individual integral problem. The two cubic equalities of [the grid](Dec26GridLift.lean) besides its scalar normalization now follow from the quadratics. We do not obtain a solution with normalization one at every \(n\). The proof uses the short lifts in [GridCriterion](Dec26GridCriterion.lean), [GridShort](Dec26GridShort.lean) and [GridHeight](Dec26GridHeight.lean). The geometric motivation is the classical description by line variables and tritangent planes. See [Derenthal and Tschinkel, *Universal torsors over del Pezzo surfaces and rational points*, Example 16](https://arxiv.org/pdf/math/0604193#page=26) and [Derenthal, *On the Cox ring of Del Pezzo surfaces*](https://arxiv.org/abs/math/0603111) for the split geometry. No presentation theorem for a Cox ring is required here. The [Lean checks](Dec26RSQuadratics.lean) cover plane subtraction, quadratic elimination, expansion, the final scalar sufficiency with cleared denominators and the valuation inequality. The field and divisibility arguments are on paper.

## Why the quadratics suffice

Let \(s=N_K A/\delta^2,\ t=N_K D/e^2\). Multiply the three equations respectively by \(A,B,\sigma^2D\). Substitution gives
\[
      R-M-\omega\sigma^2(s-M)=(1-\omega)t.                              \tag{3}
\]
Indeed the first two products on the right are \(UAD,V B\sigma^2D\), which are precisely the expressions needed in the third. No cancellation by a variable is necessary in this direction.

Write \(M=m+l\theta+h\theta^2\). Since \(s,t,m,l,h\) are rational, (3) says
\[
         (p-m-t)+\omega(r-s+m+t)+(\omega^2-1)h\theta^2=0.
\]
By independence over \(E\) and then over \(\mathbb Q\),
\[
                  h=0,\quad t=p-m,\quad s=p+r.
\]
On the other hand the defining products give \(N_K M=s R\bar R\), since \(N(B\bar B)=N B\,\overline{N B}\). Therefore
\[
      m^3+n l^3=(p+r)(p^2-pr+r^2)=p^3+r^3 .
\]
With (2) the three coordinates are integers and \(l=1\). This argument allows zero coordinates in the output.

## Lifting an actual solution

Take \(a^3+b^3+c^3=n\) with \(a,b,c\in\mathbb Z\). Use the short grid lift on \(a\) as the integer coordinate, taking its other two coordinates in order \(b,c\). This gives \(q,A,B\) as above and
\[
       A B\bar B=\delta(\theta-a),\quad
       N_K A=\delta^2(b+c),\quad N B=q(b+\omega c).
\]
Apply the same lift with \(c\) as the integer coordinate and \(a,b\) the other two. Keep just \(D,e\), the analogues of \(A,\delta\), so
\[
                      N_K D=e^2(a+b),\qquad D\mid e(\theta-c).
\]
The divisibility holds in the ring of integers. All factors are nonzero, since a vanishing pair sum or a coordinate with cube \(n\) is impossible.

Put
\[
 T_0=a+b+c-\theta,\qquad T_2=a+b+\omega c-\theta,\qquad
 U=\frac{T_0}{A D},\qquad V=\frac{T_2}{B\sigma^2D}.
\]
The first two quadratics multiplied by \(A,B\) are just the definitions of \(T_0,T_2\). For the third use \(T_2-\omega\sigma^2 T_0=(1-\omega)(a+b)\) and divide by \(\sigma^2D\). This gives (1) exactly, and (2) holds by construction. It remains to prove that \(U,V\) have the required denominators and sizes.

### Denominators, including primes of bad reduction

Use the identities
\[
 \begin{aligned}
 N T_0 &=3(a+b)(a+c)(b+c),\\
 N T_2 &=3(a+b)(a+\omega c)(b+\omega c).
 \end{aligned}                                                          \tag{4}
\]
They are the factorization of \((x+y+z)^3-x^3-y^3-z^3\), evaluated first at \(a,b,c\) and then at \(a,b,\omega c\). In particular
\[
 N U=\frac{3(a+c)}{\delta^2 e^2},\qquad
 N V=\frac{3(a+\omega c)}{q e^2}.                                       \tag{5}
\]

Let \(w\) be any finite valuation on \(L\), normalized by \(w(p)=1\) at its residue characteristic. Each of the two factors of \(A D\) divides its corresponding multiple \(\delta^2 T_0\) or \(e^2 T_0\). Indeed \(A\) divides \(\delta(\theta-a)\) and \(N_K A=\delta^2(b+c)\), and similarly for \(D\). For \(B\sigma^2D\), \(B\mid\delta T_2\) since \(B\mid q(b+\omega c)\) and \(B\mid\delta(\theta-a)\). Also \(\sigma^2D\mid e^2 T_2\) since it divides \(e^2(a+b)\) and \(e(\sigma^2\theta-c)\).

For either \(T=T_0,T_2\) and corresponding \(P=A D,B\sigma^2D\), this proves \(w(P)\le2w(\delta e)+2w(T)\). By (5) and the integrality of the conjugates of \(P\), we also have
\[
                   w(P)\le w(N P)\le2w(\delta e)+w(N T).
\]
The three conjugates of \(T\) differ pairwise by elements of valuation
\[
                      \kappa=w(n)/3+w(3)/2.
\]
If \(w(T)>\kappa\), the other two valuations are exactly \(\kappa\). If \(w(T)\le\kappa\), use the first bound instead. In both cases
\[
                    w(P)-w(T)\le2w(\delta e)+2\kappa .
\]
It follows that \(3n\delta^2 e^2 U,\ 3n\delta^2 e^2 V\) are algebraic integers. For any integral \(x=r+s\theta+t\theta^2\in L\), taking traces over \(E\) of \(x,\theta^2 x,\theta x\) shows that \(3r,3ns,3nt\) belong to \(\mathbb Z[\omega]\). Thus \(3n x\in\mathbb Z[\omega,\theta]\), and in \(K\) one gets \(\mathbb Z[\theta]\). This proves the asserted common denominator \(J\).

### Height

For fixed \(n\) and large \(H\), at least two of \(|a|,|b|,|c|\) are \(\gg H\) since the largest cube has to cancel. Hence each of \(|a+\omega b|,|b+\omega c|,|c+\omega a|\) is \(\asymp H\). The small \(H\) cases can be absorbed with constants depending on \(n\).

Each conjugate of \(B\) is \(O_n(H^{1/3})\) by the short lift and is also \(\gg_n H^{1/3}\), since the absolute norm to \(E\) at either embedding has size \(\asymp_n H\). This applies to the unused second lift factor as well. Each conjugate of \(\theta-a\) has absolute value \(\asymp_n 1+|a|\), hence \(\asymp_n |n-a^3|^{1/3}\). Using the product for \(A B\bar B\) we obtain for each embedding
\[
      |A|\asymp_n |b+c|^{1/3},\qquad |D|\asymp_n |a+b|^{1/3}.
\]
Thus all conjugates of each \(P\) above are comparable in absolute value. The same holds for the three conjugates of each \(T\) over \(E\), since they differ by \(O_n(1)\) and their product has absolute value at least one. Complex conjugation does not change these estimates. Therefore every embedding of \(U,V\) has size at most \(O_n(H^{1/3})\) by (5). Changing to the fixed power bases and multiplying by \(J\) preserves the bound with a new constant depending on \(n\).

## Relation to the line variables

For cyclic indices \(i,j,k\) let \(x_1=a,x_2=b,x_3=c\) and take all three lifts \(A_i,B_i,\delta_i,q_i\) just for this discussion. The split lines are labeled by
\[
      x_j+\omega^r x_k=0,\qquad \omega^s\theta-x_i=0,\quad r,s\bmod3,
\]
using the affine chart. Assign them the corresponding factors
\[
       X_{i,0,s}=\sigma^s A_i,\qquad
       X_{i,1,s}=\sigma^s B_i,\qquad X_{i,2,s}=\sigma^s\bar B_i .
\]
The products in each row and column give the two displayed linear forms up to the fixed multipliers of the grid. For a plane with linear form \(\sum_i\omega^{d_i}x_i-\omega^m\theta\), the three shared factors are \(X_{i,d_k-d_j,m-d_i}\). Indeed the plane form equals
\[
  \omega^{d_j}(x_j+\omega^{d_k-d_j}x_k)
           -\omega^{d_i}(\omega^{m-d_i}\theta-x_i)
\]
for each \(i\). The norm to \(E\) is \(3\prod_i(\omega^{d_j}x_j+\omega^{d_k}x_k)\). This explains (4) and the choice of the factors in \(T_0,T_2\). It also gives the analogous bounded multipliers for every such plane. For the full three-factor product \(P\), the two valuation bounds above become \(2\sum w(\delta_i)+3w(T)\) and \(2\sum w(\delta_i)+w(N T)\). Their minimum still gives \(w(P)-w(T)\le2\sum w(\delta_i)+2\kappa\). The norm of the ratio depends only on the fixed parameters up to a root of unity. The same conjugate-size proof makes all embeddings bounded, so the ratios belong to finite sets depending only on \(n\).

The criterion (1) uses only two planes and their conjugates. The extra variables \(U,V\) absorb the third line factors and the plane multipliers. This is why the two short lifts suffice, and why the criterion needs neither a choice of ideal classes nor a search through field units.
