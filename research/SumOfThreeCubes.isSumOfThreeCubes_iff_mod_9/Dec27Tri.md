# A finite choice of multipliers for three integral cubic equations

Let \(n\) be any signed integer that is not a cube. Write \(K=\mathbb Z[\theta]\) with \(\theta^3=n\). Its norm is
\[
 N(r+u\theta+v\theta^2)=r^3+nu^3+n^2v^3-3nruv .
\]
Use \(A,B,C\in K\), so the unknowns are nine ordinary integers. Write \(ABC=P_0+P_1\theta+P_2\theta^2\). For a pair of ordinary integers \(a,b\) with \(1\le a,b\le6|n|\), consider
\[
\begin{aligned}
  P_1&=-ab d,& P_2&=0,\\
  E&=NC+3ab(b\,NA+a\,NB)-6ab P_0=0,&
                  a&\mid NA,\quad b\mid NB .
\end{aligned}                                                        \tag{1}
\]
Here \(d\) is the scale. The desired value is one.

**Exact criterion.** The original integer predicate `IsSumOfThreeCubes n` is equivalent to the existence of \(a,b,A,B,C\) satisfying (1) at \(d=1\). All three equations are cubic. No division condition on \(P_0\) is needed. This is [criterion](Dec27TriCriterion.lean). If \(n\) is a cube, the original problem has the direct solution with two zero coordinates.

**An exact match modulo every integer.** Suppose \(n\) is admissible, meaning \(n\bmod9\notin\{4,5\}\). There is a **single pair** \(a,b\) in these bounds with the following property. For each nonzero integer \(m\) and each positive \(L\), one can find \(A,B,C\) satisfying (1) at a positive squarefree \(d>\max(1,L)\) with \(d\equiv1\bmod m\). Every prime dividing \(d\) exceeds \(L\) and does not divide \(n\). All three resulting rational coordinates, all pair sums and the total have least positive denominator \(d\).

Keep \(A,B\) unchanged. There are infinitely many \(C'\equiv C\bmod m\) coefficientwise with \(P'_1=-ab,\ P'_2=0\), both divisions valid and \(3(ab)^2m\mid E'\). Their totals run through an explicit arithmetic progression. [Matched theorem](Dec27TriMatch.lean)

If any such \(|E'|<|3(ab)^2m|\), one has the desired integral solution by [short_defect](Dec27TriMatch.lean). This strict bound has not been proved for any choice at every admissible level.

## From the equations to the integers

Set \(x=NA/a,\ y=NB/b,\ s=P_0/(ab)\). Taking norms of \(ABC\) and substituting (1) gives
\[
                    s^3-6xys+3xy(x+y)=nd^3 .
\]
This is monic in \(s\) with integer coefficients, so \(s\) is an integer. Thus (1) gives the integer triple \((s-x,s-y,x+y-s)\) at level \(nd^3\). See [System.decode](Dec27TriCriterion.lean).

## Constructing the factors without coprimality between pair sums

For a triple of level \(nd^3\) with sum \(s\), take \(x,y,z\) to be the three complementary pair sums. Then
\[
            3xyz=s^3-nd^3,\qquad x+y+z=2s .                           \tag{2}
\]
Only the first identity is needed to lift the factors. Assume \(d\ne0\) and \(\gcd(s,d)=1\). Neither \(x\) nor \(y\) vanishes, since \(n\) is not a cube. Also \(d\) is coprime to \(3xyz\). Choose \(w\) with \(dw\equiv s\bmod xy\). Then \(w^3\equiv n\bmod xy\).

For \(r+u\theta+v\theta^2=A\) seek
\[
 x\mid r+uw+vw^2,\qquad
 |r|^3\le |x|\,|n|,\quad |u|^3\le |x|,\quad |v|^3\,|n|\le |x|.
\]
For each coefficient take the interval from zero to its largest allowed nonnegative value. The product of the lengths, counting endpoints, is strictly greater than \(|x|\). Indeed each length is strictly greater than the corresponding real cube root. Two vectors have the same evaluation modulo \(x\) and their difference gives \(A\ne0\). The bounds imply \(|ruv|\le|x|\). Reduction modulo \(x\) gives \(x\mid NA\) and
\[
                          0< |NA|\le6|n|\,|x|.
\]
Choose the sign of \(A\) so \(NA=ax\) with \(1\le a\le6|n|\). Obtain \(B,b\) in the same way for \(y\). [Integer box](Dec27TriBox.lean) · [Norm estimate and sign](Dec27TriShort.lean)

The product \(T=AB\) vanishes at \(w\) modulo **the product** \(xy\), even when \(x,y\) share factors. In \(K/(xy)\), the adjugate \(T^\#\) is a multiple of \(\theta^2+w\theta+w^2\) by the [coefficient identity](Dec26GridCubic.lean). It follows that
\[
       C=\frac{(s-d\theta)T^\#}{xy}\in K,\quad ABC=ab(s-d\theta),
       \qquad NC=3(ab)^2z .
\]
Now \(E=3(ab)^2(x+y+z-2s)\). This proves the reverse implication at scale one and permits the scaled argument. [Lift](Dec27TriLift.lean) · [Primitive scales](Dec27TriScale.lean)

## Squarefree progressions with every numerator reduced

For every admissible noncube, every positive modulus \(M\) and every unit class \(r\bmod M\), there are arbitrarily large positive squarefree \(d\equiv r\bmod M\) giving a triple of level \(nd^3\) with each coordinate coprime to \(d\). All prime factors of \(d\) can be required to avoid any given finite set. This strengthens [the one-coordinate statement](SquarefreeDenominatorProgressions.lean). The result uses the elementary squarefree sieve in the Lean development.

Here is why the same pencil works. Let \(D\) be its irreducible denominator of degree three, and let \(U,F,G\) be its three numerator polynomials of degrees at most three. If \(D\mid U\) then \(U=r_0D\) with \(r_0\) rational and
\[
                      F^3+G^3=(n-r_0^3)D^3\ne0 .
\]
The two factors \(F+G,\ F^2-FG+G^2\) have degrees at most three and six. Both must contain \(D\), since neither can contain \(D^3\). Subtracting \((F+G)(G-2F)\) from the second gives \(3F^2\), forcing \(D\mid F,G\). Thus divisibility for one coordinate forces it for all. The pencil has one numerator already known to have bounded common divisors with the denominator at primitive inputs. Proportionality contradicts this by coprimality of the endpoint coefficients and unbounded primitive values. Applying the homogeneous resultant bound to all three coordinates now allows the squarefree sieve to avoid all exceptional primes at once.

[Polynomial proof](Dec27TriPencil.lean) · [Coprimality](Dec27TriSeparated.lean) · [All reduced classes](Dec27TriReduced.lean)

In (2), a prime \(p>3\) dividing \(d,s\) would divide a pair sum and hence its complementary coordinate. Thus \(s\) is coprime to \(d\) after excluding 2 and 3. Take the unit class one and apply the lift. A finite choice argument fixes one pair \(a,b\) simultaneously for all \(m,L\). If each pair failed at some \(m,L\), using the product of the failing moduli and the maximum of the failing bounds would leave no possible pair.

## Changing only the third factor

Since \(d\equiv1\bmod m\) and \(\gcd(d,3xy)=1\), choose \(t,l\) such that
\[
 t\equiv1\bmod m,\qquad td+3xym l=1 .
\]
Indeed solve \(du+3xy l=(1-d)/m\) and take \(t=1+mu\). For any integer \(j\) let
\[
 C'=tC+3m(j-l\theta)(AB)^\#,\quad s'=ts+3xym j .
\]
Multiplication gives \(ABC'=ab(s'-\theta)\). Expanding the two cubes in
\[
                    z'=\frac{(s')^3-n(td+3xym l)^3}{3xy}
\]
gives \(z'\in\mathbb Z\) and \(z'\equiv t^3z\equiv z\bmod m\). Now \(NC'=3(ab)^2z'\), proving the assertion about \(E'\). [Transformation](Dec27TriMove.lean) · [Combined theorem](Dec27TriMatch.lean)

Separately, by lifting the [approximation theorem](Dec27Dickson.md), a single bounded pair of multipliers works at scale one with \(m\mid x+y+z-2s\) and \(0<k|x+y+z-2s|<|s|\) at unbounded totals, for every nonzero modulus \(m\) and positive integer \(k\). This property is [equivalent to admissibility](Dec27TriFixed.lean). The two fixed pairs are chosen by separate finite arguments and are not asserted to coincide. The progressions above preserve \(A,B\) but may have large errors. Neither approximation proves the existence of an exact zero of \(E\) at scale one.
