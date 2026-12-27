# Two cubic norms and two divisibility conditions

For any noncube \(n\in\mathbb Z\), the following is equivalent to representing \(n\) by three signed integer cubes. There must exist integers \(e,a,p,q,r,w\) with
\[
 0<e,\qquad e\mid n,\qquad e^3\le |n|,\qquad
 a(e-a)pw\Delta\ne0,\qquad \Delta=nr^2+(q+2p)w,
\]
satisfying
\[
 \begin{aligned}
 (e-a)^2(eq^3-ap^3)={}&(eq+2ap)^3-e^2na w^3
     +en^2a^2r^3+3ena(eq+2ap)wr,\\
 e\Delta &\mid 3(e-a)p^2,\\
 3p\Delta &\mid (q+2p)^3-n^2r^3 .
 \end{aligned}
\]
In fact one can keep \(e\) fixed and require infinitely many distinct \(a\).
The Lean statements [criterion and infinite_fiber](Dec27TwoNormCriterion.lean) use
[the integer predicate Data](Dec27TwoNormData.lean). A match is sufficient for any nonzero level, including a cube. Cubes also have the direct witness \((\sqrt[3]{n},0,0)\). The criterion leaves open how to produce a match for each admissible noncube. Only \(e\) has a size bound here.

## Norm calculation

Let \(d=a/e,\ k=1-d,\ \ell=q+2p\). Use the cubic norm
\[
 N_d(A,B,C)=A^3+dB^3+d^2C^3-3dABC,
\]
valid also for a split cubic polynomial. The first equality divided by \(e^3\) says
\[
 N_d(q-dp,q-p,q-p)=N_{nd}(q+2dp,-w,r).
\]
The left side simplifies to \(k^2(q^3-dp^3)\).
The norm difference, multiplied by \(n\), is the [twist equation](Dec27IDTwist.lean)
at \((n,k,p/w,\ell/w,nr/w)\) times \(dw^3\), taking the right norm minus the left.
See [difference and compare](Dec27TwoNormMap.lean).

Put
\[
 S=\frac{nrw+\ell^2}{\Delta},\qquad
 U=\frac{3(e-a)p^2}{e\Delta},\qquad
 B=\frac{\ell^3-n^2r^3}{3p\Delta}.
\]
In particular \(3pB=\ell S-nr\). The twist identities give
\[
 (S-B)^3+(U+B-S)^3+(S-U)^3=n.
\]
The two divisibilities give integer \(U\) and \(B\). No divisibility test on \(S\) is needed. It is a rational root of
\[
 T^3-6UBT+3UB(U+B)-n,
\]
a monic integer polynomial. This gives the desired integer triple.
[Lean proof from the two norms](Dec27TwoNormIntegral.lean)

## Why every noncube solution is covered

The [inverse twist theorem](Dec27IDMenu.md) gives a cyclic ordering and infinitely many distinct \(k\ne0,1\) with reduced denominator dividing one \(e\) as above. For each one set \(a=e(1-k)\). For twist variables \(p_0,\ell_0,r_0\) first take
\[
 (p,q,r,w)=(p_0,\ell_0-2p_0,r_0/n,1).
\]
The resulting \(U,B\) are the integer pair sums \(x+y,y+z\). Multiplying all four variables by the same common denominator preserves the norm equality and the two ratios. [Lean proof of lifting and rescaling](Dec27TwoNormInverse.lean)

## A sufficient construction from nine rational coefficients

Fix any rational \(d\ne0,1\), and take
\[
 W=\sum_{i,j=0}^2 w_{ij}\xi^i\eta^j,\qquad \xi^3=nd,\quad \eta^3=d .
\]
Take the norm in \(\xi\), leaving a triple \(X\) of coefficients in \(\eta\). Take the norm of the original \(W\) in \(\eta\), leaving a triple \(Y\) in \(\xi\). Then \(N_d(X)=N_{nd}(Y)\) since both give the product over all nine choices of roots, with multiplicities. [Lean proof](Dec27TwoNorm.lean)

The constant coefficients satisfy \(Y_0-X_0=3dp\) where
\[
 p=3\left(n\sum_{j=0}^2 d^j\prod_i w_{ij}
        -\sum_{i=0}^2(nd)^i\prod_j w_{ij}\right).
\]
Hence the two cubic constraints
\[
 X_1=X_2,\qquad X_0-X_1=(1-d)p
\]
suffice for the required shape of both triples. Take \(q=X_1+p,\ r=Y_2,\ w=-Y_1\).
The nonvanishing requirements and integer ratios \(U,B\) still need to hold.
[Lean projection](Dec27TwoNormMap.lean) and [integer conclusion](Dec27TwoNormIntegral.lean).
The equivalence above concerns the two norms. Surjectivity of this nine-coefficient construction is not assumed.
