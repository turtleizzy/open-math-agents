# A lower bound on the denominator of an exact fractional return

Fix a [seed](Dec28MarkedSeed.lean) at any nonzero level $n$.
Keep $k,C,D,U$ fixed. Use the notation of the
[cubic composition](Dec28Balance.md), with $\psi=N_{\rm cub}(P)$,
$A=C^3+nD^3$, $B=2C^3-nD^3+3C^2t^2$ and $t$ the parameter called
$r$ there. Write $\mathcal N$ for the Eisenstein norm,
$\ell(X+\omega Z)=X+Z$.

## Result in Lean

Suppose integers $t,Y,X,Z$ and Eisenstein integers $\beta\ne0,\gamma$ satisfy
\[
\begin{aligned}
 DA^2Y&=CA^2+3t^2 B^2,\\
 A^2\beta(X+\omega Z)&=\gamma\psi(t),\\
 Y^3-X^3-Z^3&=n,\qquad Y^3\ne n .
\end{aligned}
\]
Put $b=\mathcal N(\beta)$ and $m=\mathcal N(\gamma)$. Then
\[
              Y\ll b^4+4D^6m^3 b,
\]
with a constant depending only on the seed.
For every positive integer $R$, if $m\le Rb$ then $Y\ll_R b^4$.
Both statements are proved in
[height_bound and denominator_bound](Dec28SampleDenominator.lean).
No coprimality condition on $\beta,\gamma$ or divisibility of $t$ by $A$
is needed.

In particular the two constructions of prescribed directions use
$b,m\asymp Y^{1/12}$ and $t=Au$. Exact equality in that range would
require $Y\ll Y^{1/3}$, so all sufficiently high rows miss.
This applies to [both](Dec28Fraction.md) [rounding schemes](Dec28Double.md)
even if the perturbation of the target is omitted.
This is a limitation of those parameters. The conjecture allows other
heights, seeds, ratios and constructions.

## An integer interpolation inequality

Take three integer functions $f=(f_0,f_1,f_2)$ that preserve every
congruence. Fix nine integers $r_i$ such that the matrix
\[
          M_{i,(j,k)}=r_i^j f_k(r_i),\qquad 0\le j,k\le2
\]
is nonsingular. Let $N\ge1$ bound all $|r_i|$, $|f_k(r_i)|$ and the
absolute entries of $\operatorname{adj}(M)$.
The [general inequality](Dec28SampleApply.lean) says that for every
nonzero $q\in\mathbb Z^3$ with $f(t)\cdot q=0$ and $|t|\ge2N$,
\[
                  |t|^3\le 54 N^4 \|q\|_\infty .
\]
Indeed $p_i=f(r_i)\cdot q=(r_i-t)h_i$ with integral $h_i$, and
$|t|\,|h_i|\le6N\|q\|_\infty$. If the last three coordinates of
$\operatorname{adj}(M)h$ all vanished, $h$ would be a linear
combination of the first six columns over $\mathbb Q$.
Multiplying entrywise by $r_i-t$ and comparing the quadratic, linear
and constant columns in order would give $q=0$.
[Detection](Dec28SampleDetect.lean)

Choose a last-block row $\lambda$ of the adjugate with $\lambda h\ne0$.
Since $\lambda$ kills $p$ and $(r_i p_i)_i$,
\[
                   \lambda(r_i^2h_i)_i=t^2\lambda h .
\]
Integrality gives $|\lambda h|\ge1$. Applying the triangle inequality
to the nine terms proves the bound.
[Scaling](Dec28SampleScale.lean) · [Estimate](Dec28SampleHeight.lean)

## Application to the cubic polynomials

Use $f=(N_{\rm cub}(G),\psi_{\rm re},\psi_{\rm im})$ with the two
coordinates in the basis $1,\omega$. The [factorization](Dec28BalanceProduct.lean)
and [two scalar cancellations](Dec28SampleRatio.lean) give
\[
 b^2 N_{\rm cub}(G)=D^3 m\,\ell(\gamma\bar\beta\psi).
\]
Here the hypothesis $Y^3\ne n$ makes cancellation of $\mathcal N(\psi)$
legitimate. Thus if $u+\omega v=\gamma\bar\beta$, the relation vector is
\[
                q=(b^2,-D^3m(u+v),-D^3m(u-2v)).
\]
Both linear forms have square at most $4mb$, so
$\|q\|_\infty^2\le b^4+4D^6m^3 b$.
[Lean proof](Dec28SampleExact.lean) · [Uniform bound](Dec28SampleUniform.lean)
Since $Y\ll1+t^6$, the result follows once the rank is checked.

## Rank at every seed

In fact **any** nine distinct integer samples work.
Set $x=n/k^3$, $z=\operatorname{scaleTwo}(n)t/k^2$.
After an invertible rational change of the three functions and of
the variable, the functions are $G(z^2),E(z^2),zI(z^2)$ for the
[normalized coefficients](Dec28SACoeffs.lean).
See [the change of variables](Dec28SampleTransform.lean) and
[rank theorem](Dec28SampleRank.lean).

A dependence would give a quadratic relation in $z$ among the three
functions at nine distinct points. The resulting polynomial has
degree at most eight, so every coefficient would vanish by
[Vandermonde interpolation](Dec28SampleExpand.lean).
The even equations have two immediate pivots $E_0,E_3$.
The other three even equations form a [three by three system](Dec28SampleParity.lean).
The four odd equations form a [four by four system](Dec28SampleOdd.lean).
Both determinants factor into powers of known nonzero terms and
a polynomial of degree ten or five. The two remaining polynomials
have leading coefficients $32768$ and $64$. A rational root $n/k^3$
in lowest terms would force $k^3$ to divide that leading coefficient,
impossible since $k>160$. See [denominators](Dec28SampleRoots.lean),
[regularity](Dec28SampleRegular.lean) and [the zero kernel](Dec28SampleKernel.lean).
