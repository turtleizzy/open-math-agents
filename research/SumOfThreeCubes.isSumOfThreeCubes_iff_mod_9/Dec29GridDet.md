# A product of six determinants and a sharp bound

Let \(n\) be any noncube integer of either sign. Use the orders, norms and notation of [the nine-variable grid](Dec26Grid.md). Take \(q\in I\), \(1\le\delta=q\bar q\le 2239488n^2\), \(A\in K\), \(B\in L\), and require \(q\mid NB\). Write
\[
 C=NB/q=x+\omega y,\quad P=AB\bar B=P_0+P_1\theta+P_2\theta^2,\qquad
 a=P_1/\delta,\quad b=P_2/\delta,\quad c=\frac{\delta^2(x+y)-NA}{3\delta^2}.
\]
Here \(x,y\) are integers. We give two tests on the nine coefficients of \(A,B\), with only finitely many choices of \(q\). Put
\[
 J=a^3-nb^3,\quad R=2c^3-9ncab+n(a^3+nb^3),\quad
 S=2R^2+25n^2J^2.
\]

* **Exact norm.** Require \(a,nb^3\in\mathbb Z\). Then \(S=27n^2\) holds precisely for \(a=\pm1,\ b=c=0\). [Scalar proof](Dec29GridDetRigid.lean) · [Grid equivalence](Dec29GridDetCriterion.lean)
* **Strict inequality.** Fix any \(m=2^k\ge4\). Require \(a,b,g=c/n\in\mathbb Z\) with
  \[
              m\mid a-1,\qquad 2m\mid b,\qquad (2m)^2\mid g .
  \]
  Then \(S<27n^2(m-1)^6\) holds precisely for \(a=1,\ b=g=0\). Equality occurs at the scalar inputs \(a=1-m,\ b=g=0\). [Sharp scalar bound](Dec29GridDetShort.lean) · [Signed criterion](Dec29GridDetWindow.lean)

Existence in either test is equivalent to \(n\) being a sum of three integer cubes. In both cases \(P_0/\delta\) is automatically integral. Indeed at \(b=c=0\), multiplicativity of norms gives
\[
                   (P_0/\delta)^3=x^3+y^3-na^3 .
\]
A rational with integral cube is integral. Thus \(x,y,-P_0/\delta\) give the representation at \(a=1\), and one negates all three at \(a=-1\). Conversely every solution lifts at \(a=1\) by the grid theorem. [Restoration of the constant coefficient](Dec29GridDetScale.lean)

For each admissible noncube, the [fixed twist theorem](Dec26GridFixed.lean) supplies one \(q\) meeting the congruences for every \(m\), even with \(b=c=0\) and \(a\) arbitrarily large and squarefree. **Proving the strict upper bound for some row remains open.** Neither test gives an upper bound for the nine coefficients of a first solution.

## The six determinants

Take \(z^3=n\) in \(\mathbb C\). Let \(X,Y\) be the two roots of \(2T^2+4T+3\), so \(X+Y=-2,\ 2XY=3\). For \(i\in\mathbb Z/3\mathbb Z\) put
\[
 A_i=A(z\omega^i),\quad B_i=B(z\omega^i),\quad E_i=\bar B(z\omega^i),
 \quad r_i=X\omega^{-i}+Y\omega^i .
\]
Here \(\bar B\) conjugates just the Eisenstein coefficients before evaluation. Define the matrix \(H=H(X,Y,z)\) by
\[
 H_{ii}=r_i A_i,\quad H_{i+1,i+2}=k_i B_i,\quad
 H_{i+2,i+1}=\bar k_i E_i,\qquad (k_0,k_1,k_2)=(\omega q,\bar q,\bar q).
\]
Since \(r_0r_1r_2=X^3+Y^3=1\), the three positive permutation terms sum to \(NA-\delta^2(x+y)\). The other terms use the weighted sum
\(\sum_i r_i A_i B_i E_i=3(XP_1 z+YP_2 z^2)\). Hence
\[
                 D(X,Y,z)=\frac{-\det H}{3\delta^2}=c+Xa z+Yb z^2.
\]
[Factor images](Dec29GridDetImages.lean) · [Matrix](Dec29GridDetMatrix.lean) · [Expansion](Dec29GridDetExpansion.lean)

Let \(F(X,Y)=\prod_{i=0}^2 D(X,Y,z\omega^i)\). Then
\[
 F(X,Y)=c^3+nX^3a^3+n^2Y^3b^3-\tfrac92ncab.
\]
The sum of \(F(X,Y)\) and \(F(Y,X)\) is \(R\). Their difference is \((X^3-Y^3)nJ\), and \(2(X^3-Y^3)^2=-25\). Consequently
\[
                             8F(X,Y)F(Y,X)=S.
\]
[Product proof](Dec29GridDetPair.lean) · [Exact and strict tests directly for the determinants](Dec29GridDetSix.lean)

## The exact norm

Since \(J\) is integral, \(S=27n^2\) forces \(J=\pm1,\ R=\pm n\). The alternative \(J=0\) would make \(54\) a rational square. By simultaneous negation take \(J=1\). Then \(a\ne0\) by the noncube condition.

If \(R=n\), the case \(c=0\) is immediate. For \(c\ne0\), set \(t=nb^2/c\). Elimination gives \(2a^3-9at^2+2t^3=2\), so \(T=2t\) satisfies a monic integral cubic. With \(d=a-T\) we have
\[
                           d(15a^2-6ad-d^2)=8.
\]
For a signed divisor \(d\) of eight, the square condition \(60(8/d)+96d^2=(30a-6d)^2\) leaves \(1,-2,-8\). The only possible nonzero integer \(a\) is 1. Substitution gives \(b=c=0\). [Positive sign](Dec29GridDetPositive.lean)

If \(R=-n\), set \(t=cb/a^2=P'/Q'\) in lowest terms. Now
\[
             a^3(2t^3-9t+2)=2-9t .
\]
Put \(u=P'-2Q'\) and \(v=2P'^2+4P'Q'-Q'^2\). The equation implies \(uv\mid 2P'^3\), hence \(u\mid16,\ v\mid2\) by coprimality. The square test \(15v+6u^2=(15Q'+6u)^2\) leaves only \(t=0,-2,2/9\). The last two require \(a^3=5\) or \(a=0\). The first gives \(a=1,\ b=0,\ c^3=-n\), impossible. [Divisor tests](Dec29GridDetDivisors.lean) · [Negative sign](Dec29GridDetNegative.lean)

## The strict inequality

Write \(Y_0=R/n=2n^2g^3-9ngab+a^3+nb^3\). The congruences give
\[
             8m^3\mid Y_0-J,\qquad J\equiv1\bmod m.
\]
Since \((Y_0-J)^2\le 2Y_0^2+25J^2<27(m-1)^6\), we have \(Y_0=J\) and \(0<|J|<(m-1)^3\). Thus
\[
                         2ng^3-9gab+2b^3=0 .
\]
If either \(g\) or \(b\) vanishes, both do and \(|a|<m-1\) gives \(a=1\). [Initial bounds](Dec29GridDetMargin.lean)

Otherwise \(T=2b^2/g\) is integral by \(T^3-9aT^2+8nb^3=0\). Put \(W=9a-T=2ng^2/b\). We have
\[
 T^2W=8nb^3,\qquad TW^2=8n^2g^3,\qquad
 (a-T)(15a^2-6a(a-T)-(a-T)^2)=8J .
\]
Both integer factors in the last product have magnitude at most \(8|J|\). These bounds give \(|a|\le5|J|\) by the quadratic inequality, hence \(|T|\le13|J|\) and \(|W|\le48|J|\). But \(T+W\) is odd. The two product identities imply that the even parameter is divisible by \(64m^3\), contradicting the bounds since neither parameter vanishes. [Integral parameters](Dec29GridDetParameters.lean) · [Size bounds](Dec29GridDetBounds.lean) · [Dyadic divisibility](Dec29GridDetDyadic.lean)
