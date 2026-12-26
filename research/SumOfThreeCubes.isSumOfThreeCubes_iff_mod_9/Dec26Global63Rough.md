# Positive primitive triples at prescribed multiples near the square-root scale

Fix \(\delta>0\) and a positive integer \(M\). There is \(\kappa>0\) with the following property. Given **any** positive integer \(N\not\equiv\pm4\bmod9\), let \(K\ge N^{1/2+\delta}\) be sufficiently large in terms of \(\delta,M,\epsilon\). For every \(\epsilon>0\) there are at least
\[
         \gg_{\delta,M,\epsilon}
             (K^2/N)^{1/3}K^{-\epsilon}
\]
different positive integers \(t\) such that
\[
\begin{gathered}
 K\le t\le2K,\qquad t\equiv1\bmod M,\qquad (t,6N)=1,\\
 t\text{ is squarefree},\qquad p\mid t\Longrightarrow p>K^\kappa,\\
 Nt=X^3+Y^3+Z^3,\quad X,Y,Z>0,\quad\gcd(X,Y,Z)=1.
\end{gathered}
\]
In fact the coordinates can all be taken comparable to \((NK)^{1/3}\), and all the representations counted in this bound can have **one common ratio \(X:Y\)**. The exponent \(\kappa\) does not depend on \(\epsilon\). In particular \(t\) has boundedly many prime factors. There is also a constant \(c_\delta>0\) for which one can extract \(K^{c_\delta}\) **pairwise coprime** multipliers with one common ratio. Allowing that ratio to vary, the lower bound on the number of distinct multipliers improves to
\[
                    \gg_{\delta,M} (K^2/N)^{1/3}K^{c_\delta}.
\]
Negative \(N\) are covered by using \(|N|\) and negating the three coordinates. The estimate is uniform as the prescribed level varies, even with arbitrary prime powers in it.

This is a paper result using the December external inputs in the [uniform count](Dec26Global63Uniform.md), [modular estimate](Dec26Global63Modular.md), [slope lemma](Dec26Global63Slopes.md) and [grid theorem](Dec26Global63Grid.md). The [slope and quotient algebra](Dec26Global63SlopeAlgebra.lean), including joint primitivity and the implication from small radical defect to squarefreeness at rough values, is checked separately in Lean. No analytic theorem here is asserted to be verified on the project toolchain. The [elementary Lean theorem](Dec26Global63Small.md) gives one signed multiple \(t\le648\sqrt N\) without the extra conditions. The result above gives primitive triples, not necessarily pairwise coprime coordinates. At the target \(N\) itself neither theorem forces a triple.

## A binary lattice with controlled shape

Set
\[
    B=(NK)^{1/3},\qquad R=B/\sqrt N=(K^2/N)^{1/6}.
\]
Thus \(K^\sigma\le R\le K^{1/3}\) with \(\sigma=2\delta/(3(1+2\delta))>0\). Two positive constants \(\tau,\eta\) will be chosen very small, first \(\tau\) depending only on \(\delta\), then \(\eta\) depending also on \(\epsilon\). All \(K^{o(1)}\) losses allow dependence on fixed data.

We will construct relatively prime positive integers \(a,b\ll K^{2\eta}\) with \(a/b\asymp1\). Write \(A=a^3+b^3\). For each choice we specify a unit \(r\bmod N\) with \(A+r^3\equiv0\bmod N\). The lattice and quotient form are
\[
\begin{aligned}
  \Lambda&=\{(u,v)\in\mathbb Z^2:v\equiv ru\bmod N\},\\
  G_0(u,w)&=\frac{Au^3+(ru+Nw)^3}{N}\\
     &=\frac{A+r^3}{N}u^3+3r^2u^2w+3rNu w^2+N^2w^3.
\end{aligned}
\]
In particular the lattice has determinant \(N\). We arrange that \(a+b\) is a unit modulo \(N\), \(G_0\) is primitive, and \(G_0\equiv1\bmod 6M\) is solvable on integer pairs.

Use the [slope lemma](Dec26Global63Slopes.md) with \(L\asymp K^\eta\) prime to \(6MN\), obtaining \(a,b\) by dividing \(a_0,b_0\) there by their common gcd. For primes \(p\mid N,\ p\nmid6M\), we have the desired unit cube condition on \(A\) and unit condition on \(a+b\). Lift a cube root of \(-A\) by the ordinary simple-root lifting argument.

The following details give the fixed classes of \(x,y\) in the slope lemma, and the local quotient conditions.

* For \(p>3\) dividing \(M\) and \(N\), require \(a_0=0,\ b_0\ne0\bmod p\). By the final fractional-linear calculation of the slope lemma this is possible. For \(p>3\) dividing \(M\) but not \(N\), choose \(X_0^3+Y_0^3+Z_0^3=N\bmod p\) with \(X_0+Y_0\ne0\) and \(X_0^3+Y_0^3\ne0\). If \(N\) is a cube choose \(Y_0=Z_0=0\). Otherwise the two nonvanishings are automatic. Three cubes cover the field by Cauchy–Davenport, since the set of cubes including zero has size at least \((p+2)/3\). Prescribe \(a_0:b_0=X_0:Y_0\bmod p\). Indeed \(t_0=3(X_0-Y_0)/(X_0+Y_0)\) has \(t_0^2+3\ne0\), so the same fractional-linear calculation gives this ratio with \(a_0+b_0\ne0\). Removing the gcd preserves it. Scaling \(u\) suitably and taking \(v=Z_0\) gives \(Au^3+v^3\equiv N\bmod p\) with \(Au\) a unit. This solution lifts to arbitrary powers by varying \(u\) with \(v\) held fixed, and \(w\) can be recovered modulo those powers since \(p\nmid N\).
* At \(2\) take \(x\) even and \(y\) odd. Then the numerators in the slope formulas are even and \(a_0+b_0=L(x-y)\) is odd. Thus \(A\) is odd. If \(2\nmid N\) take \(u=1,v=0\bmod2\) and lift as above. If \(2\mid N\), \(-A\) has a unit cube root to every required precision.
* At \(3\) put \(e=v_3(N)\), take \(y\) a unit, \(x=3s\), and choose \(s\bmod3\). Then \(a_0,b_0\) are integral and \(a_0+b_0=L(x-y)\) is a unit. If \(e=0,1\), require \(sy+L^2=0\bmod3\), so \(a_0-b_0=0\bmod3\). Thus \(a,b\) are congruent units and \(A\equiv\pm2\bmod9\). For \(e=0\) take \(u=\pm1,\ v=0,\pm1\) to give \(Au^3+v^3\equiv N\bmod9\) by admissibility. For modulus \(3^j,\ j\ge2\), a change of \(u\) by a multiple of \(3^{j-1}\) attains any lift to modulus \(3^{j+1}\). For \(e=1\) take the unit root \(r\) of \(-A\bmod3\). The sum \(A+r^3\) is then \(\pm3\bmod9\). For \(e\ge2\), take \(s=0\bmod3\), so \(a_0-b_0\) is a unit as well. Exactly one of \(a,b\) is a multiple of three, hence \(A\equiv\pm1\bmod9\). Choose \(r\) giving \(v_3(A+r^3)=e\), by starting with the appropriate sign modulo nine and using the same lifting increments. For every \(e\ge1\) the leading coefficient of \(G_0\) is now a unit at three. Choose \(u=\pm1\) so that \(G_0\equiv1\bmod3\). Varying \(w\) by a multiple of \(3^{j-1}\) lifts a solution modulo \(3^j\) to any desired lift modulo \(3^{j+1}\), for \(j\ge1\). Indeed the linear term of this change is \(3(ru+Nw)^2\) times the increment, and the higher terms vanish modulo \(3^{j+1}\) since \(3\mid N\).

The fixed classes for the slope lemma are compatible by CRT. Combine the roots \(r\) at primes of \(N\) by CRT as well. For every \(p\mid N,\ p\ne3\), the coefficient \(3r^2\) of \(u^2w\) is a unit, and \(G_0(1,w)\) is affine-linear with unit slope modulo \(p\), so its value one lifts to all powers. For \(p\nmid N\) its \(w^3\) coefficient is a unit. Together these facts give primitivity and the desired quotient condition modulo \(6M\).

## Avoiding a short first minimum

There are \(K^{\eta-o(1)}\) distinct ratios available. We claim that at least one gives
\[
                 \lambda_1(\Lambda)\ge \sqrt N K^{-\tau}
                 \tag{1}
\]
in the maximum norm. Otherwise choose a shorter nonzero pair \((u,v)\) for each ratio. This requires \(N>K^{2\tau}\). We cannot have \(u=0\), since then \(N\mid v\). Divide by \(d=\gcd(u,v)\), denoting the primitive pair by \(u',v'\), and put \(q=N/\gcd(N,d)\). We have
\[
     q\ge N/d\ge\sqrt N,\qquad v'\equiv r u'\bmod q,\qquad (u',q)=1 .
\]
The rational pair
\[
               T=(a-b)/(a+b),\qquad S=v'/((a+b)u')
\]
is integral at every prime of \(q\), and satisfies \(1+3T^2+4S^3\equiv0\bmod q\). Indeed clearing the denominators gives \(4(Au'^3+v'^3)\). Its heights satisfy
\[
 H(T)\ll K^{2\eta},\qquad
 H(T)H(S)\ll K^{4\eta-\tau}\sqrt N/d
         \le K^{4\eta-\tau}\sqrt q .
\]
Since \(K^\tau<q\le K^2\), take \(\eta<\tau/16\) sufficiently small for the [modular estimate](Dec26Global63Modular.md) with exponent \(\tau/4\). The height conditions there hold for large \(K\). There are \(K^{o(1)}\) possible \(T\) at each \(q\), and only \(K^{o(1)}\) divisors \(q\mid N\). Distinct ratios give distinct \(T\). This contradiction proves (1).

## Sieving a box in the lattice

A reduced integral basis \(V\) for \(\Lambda\) has both columns of size \(\ll\sqrt N K^\tau\) by (1). For example extend a shortest Euclidean vector to a basis and reduce the parallel component of the other vector by rounding. Its perpendicular component is \(N\) divided by the shortest length, and the shortest length is \(O(\sqrt N)\) by pigeonholing. Write \((u,v)=V(j,k)\), and let
\[
          G(j,k)=(Au^3+v^3)/N.
\]
This is a unimodular substitution in \(G_0\). It is a primitive integral cubic with nonzero discriminant. It is irreducible since \(A=a^3+b^3\) is not a rational cube by Fermat's theorem for cubes. Its maximum coefficient is \(\ll K^{6\eta}\sqrt N K^{3\tau}\).

Take the real rectangle
\[
       0.82 B/A^{1/3}<u<0.90 B/A^{1/3},\qquad
       0.82 B<v<0.90 B.
\]
Then \(K<G(j,k)<2K\) since \(2(0.82)^3>1\) and \(2(0.90)^3<2\). Its inverse image under \(V\) is a parallelogram of area
\[
        \mathcal A\asymp R^2/A^{1/3}\gg R^2 K^{-2\eta}
\]
and diameter \(O(T_1)\), in the box of radius \(T_1=C_0 R K^\tau\) about zero, for an absolute constant \(C_0\). This follows from the inverse matrix formula and the determinant \(N\). Restrict to one class of pairs modulo \(6M\) where \(G\equiv1\bmod6M\).

For primes \(p\nmid6M\), let \(g(p)\) be the proportion of pairs modulo \(p\) on \(G=0\). Primitivity gives \(g(p)\le3/p<1\), since the zero set is at most three lines or the origin. Extend \(g\) multiplicatively to squarefree numbers prime to \(6M\). For such \(d\), the count of pairs in the parallelogram and chosen class with \(d\mid G\) is
\[
       \frac{\mathcal A}{(6M)^2}g(d)
               +O_M\big(3^{\omega(d)}(T_1+d)\big).
       \tag{2}
\]
Indeed there are at most \(3^{\omega(d)}d\) classes modulo \(d\); count grid points in each combined class by area with a perimeter error. For \(\tau,\eta\le\sigma/20\), summing these errors through \(R^{1/4}\) gives a fixed power saving compared with \(\mathcal A\).

Consequently for some absolute \(\kappa_0>0\), the number of pairs with no prime divisor of \(G\) at most \(z=R^{\kappa_0}\) is \(\gg_M\mathcal A/(\log R)^3\). Here are details of the lower sieve to record the uniformity. Partition the primes being sieved into blocks \(z^{2^{-i-1}}<p\le z^{2^{-i}}\) for \(i\ge0\). In each block the sum of \(g(p)\) is at most an absolute \(C\) by Mertens' theorem, and the product \(V_i\) of \(1-g(p)\) is bounded below by an absolute positive constant. If \(w_i\) of these primes divide a given value, set \(r_i=r+i\) and
\[
 U_i=\sum_{\ell=0}^{2r_i}(-1)^\ell\binom{w_i}{\ell},
 \qquad E_i=\binom{w_i}{2r_i+1}.
\]
By inclusion-exclusion \(U_i\ge 1_{w_i=0}\ge U_i-E_i\). A lower weight for the desired indicator is therefore
\[
             \prod_i U_i-\sum_i E_i\prod_{j\ne i}U_j .
\]
In the independent model with divisibility probabilities \(g(p)\), the expected \(U_i\) is at least \(V_i\) and the expected \(E_i\) is at most \(C^{2r_i+1}/(2r_i+1)!\). Taking \(r\) absolutely large gives expected lower weight at least \(\prod V_i/2\gg(\log z)^{-3}\). The expanded weight has coefficients bounded by one and support on \(d\le z^{4r+6}\), since \(\sum_{i\ge0}(2r+2i+1)2^{-i}=4r+6\). Choosing \(\kappa_0\) with \(\kappa_0(4r+6)<1/4\) proves the assertion from (2).

## Large primes, squarefreeness and multiplicity

Discard nonprimitive pairs. Any common prime factor of \(j,k\) must exceed \(z\), so these cost \(O(T_1^2/z)\) by summing the multiples of each prime in the box. Also discard pairs with \(p\mid G\) for any \(p\mid N,\ p>z\). Each costs \(O(T_1^2/p+T_1)\) by the same line count modulo \(p\), even when \(p>T_1\). There are \(O(\log(2N))\) such primes.

The coefficient bound above is at most \(T_1^{4/\sigma}\) for large \(K\). Apply the [grid theorem](Dec26Global63Grid.md) for degree three with \(C=4/\sigma,\ \gamma=\kappa_0/4\). Since \(T_1^{2\gamma}<z\) for large \(K\), all remaining values are squarefree except for \(O_\delta(T_1^{2-c})\) pairs, with \(c>0\) depending only on \(\delta\). To make the choices explicit, take
\[
       0<\tau<\sigma\min(1,\kappa_0,c)/100 .
\]
Then choose \(\eta<\min(\tau/16,\epsilon/4)\) additionally small enough for (1). The three discarded counts are \(o(\mathcal A/(\log R)^3)\), by \(R\ge K^\sigma\). This order of choices gives a roughness exponent independent of \(\epsilon\), for example \(\kappa=\sigma\kappa_0/2\).

For each surviving pair set \(X=au,Y=bu,Z=v\). The basis change is invertible away from \(N\). Thus a common prime divisor of the three coordinates would have to divide \(N\), since \((a,b)=(j,k)=1\). If \(p\mid N\) and \(p\mid u,v\), then \(p\mid G_0(u,w)\) by its displayed integral formula, contradicting \((G,N)=1\). This proves joint primitivity.

Finally one value \(t\) has at most \(K^{o(1)}\) preimages. Indeed \(Au^3+v^3=Nt\) says that \(v+u\sqrt[3]A\) has norm \(Nt\) in a cubic number field. The principal ideal divides \((Nt)\), giving \(K^{o(1)}\) possibilities by the integer divisor bound and bounded field degree. Every conjugate is bounded by \(K^{O(1)}\), hence also bounded below by \(K^{-O(1)}\) by the nonzero integral norm. Ratios within each ideal are units with logarithmic height \(O(\log K)\), of which there are \((1+\log K)^{O(1)}\) uniformly by Northcott separation in the logarithmic embedding in bounded degree. Each algebraic number determines \(u,v\) uniquely by irrationality, and therefore also \(j,k\). Dividing the surviving count by this bound gives the stated number of distinct \(t\).

## A coprime subfamily and the extra power when ratios vary

For the first refinement stay with a single fixed pair \(a,b\). Choose a surviving pair \(j,k\) and discard all pairs whose value shares any prime with the chosen value. Each such prime \(p\) exceeds \(z=R^{\kappa_0}\), so the line estimate above costs \(O(T_1^2/z+T_1)\) pairs per prime. The number of primes involved is bounded in terms of \(\delta\). Since the count before extraction is \(\gg R^2K^{-2\eta}/(\log R)^3\), greedy selection gives at least \(K^{\sigma\kappa_0/3}\) pairwise coprime values for large \(K\), by the choices of \(\tau,\eta\).

There is an exact ideal consequence in the order \(\mathbb Z[\theta]\), with \(\theta=\sqrt[3]A\). Each \(\alpha=v+u\theta\) so obtained lies in \(I=(N,\theta+r)\), whose index is \(N\) by evaluation at \(-r\bmod N\). **Any two** selected elements generate \(I\) as an ideal. Indeed the index of the ideal they generate divides their two absolute norms \(Nt_i,Nt_j\), since these are the indices of their principal ideals. Coprimality leaves only \(N\) as a possible index for an ideal contained in \(I\). This does not imply that \(I\) has a single generator of norm \(N\).

For the second refinement, set \(\epsilon=1\) when making the preliminary choices, fixing some \(\eta>0\) depending only on \(\delta\). Use the slope lemma for every prime \(L\in[K^\eta,2K^\eta]\) prime to \(6MN\). There are \(K^{\eta-o(1)}\) such primes by the prime number theorem and the divisor bound. Across them we obtain \(K^{3\eta-o(1)}\) input triples \(L,x,y\). The number of different reduced ratios is also \(K^{3\eta-o(1)}\). Indeed the ratio determines
\[
      \lambda=\frac{3(a-b)}{a+b}
              =\frac{xy+3L^2}{L(x-y)} .
\]
Since the chosen open intervals contain no multiples of \(L\), this prime divides the reduced denominator of \(\lambda\), of size \(O(K^{2\eta})\). For fixed \(L,\lambda\), factor
\[
             (x+\lambda L)(y-\lambda L)=-(3+\lambda^2)L^2 .
\]
Clearing the denominator leaves a nonzero integer of polynomial size in \(K\), giving only \(K^{o(1)}\) choices by the divisor bound.

Only \(K^{o(1)}\) ratios were discarded in proving (1). For every other one we have \(\gg R^2 K^{-2\eta}/(\log R)^3\) surviving ordered triples. Different ratios give disjoint triples, so there are at least \(R^2 K^{\eta-o(1)}\) triples altogether. For each fixed small \(\xi>0\) the [uniform theorem](Dec26Global63Uniform.md) bounds the number per level by \(O_\xi(B^\xi)\), outside a fixed finite list of classes \(Nt=c_i w^3\) with \(c_i\) cubefree and \(w\) integral. None of these classes occurs for large \(K\), since \(t\) is squarefree and prime to \(N\), forcing \(t\mid c_i\). As \(B\le K\), we may take \(\xi=\eta/4\), proving the claimed extra power. For example take \(c_\delta=\min(\eta/2,\sigma\kappa_0/3)\).
