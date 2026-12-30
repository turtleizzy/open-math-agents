# Integer constructions and recovery, December 29

The general sufficiency assertion remains unresolved here.
The notes below are mathematical arguments on paper. Each links
to local Lean verifications where available. No analytic sieve,
height, isogeny, or rank theorem should be inferred to be
formalized from verification of an identity used in a proof.

## Closest positive constructions

For a fixed positive admissible \(n\), set
\(D_m:U^3+mV^3=n,\ E_m:x^3+y^3=m,\ W_j:Y(Y+j)=X^3\).

* [Pell orbit](Dec29ICNPell.md). Infinitely many integral
  coordinates \(u\), even in an arbitrary compatible progression,
  with \(m=n-u^3\), \(E_m\) locally integral and of positive odd
  rank, and two independent integral points on \(W_{nm}\).
  A single recurrence preserves both rank parities and all inert
  prime valuations. The exact exceptions to simultaneous odd
  rank are given. See the
  [direct integer theorem](Dec29ICNPellInteger.lean).
* [Sextic](Dec29ICNSextic.md). At least \(\gg_n H^{1/3}\)
  squarefree coefficients \(m\le H\), with positive odd rank on
  \(E_m\), both curves locally integral, two independent integral
  points on \(W_{nm}\), and two coprime denominators on \(D_m\).
* [Quartic coordinates](Dec29ICNQuarticOrbit.md). At least
  \(\gg_n H^{1/12}\) distinct cube classes of \(m=u^3-n\le H\)
  with three pairwise independent integral points on \(W_{nm}\).
* [Circulant determinant](Dec29ICNHesse.md) gives rough support.
  [Simultaneous ranks](Dec29ICNRankThree.md) gives ranks at
  least three and two at levels of valuation one at three.

The Pell orbit already has \(V=1\). It still requires an integral
pair on \(E_m\). Equivalently after writing \(m=m_0r^3\) with
\(m_0\) cube-free, a rational pair on \(E_{m_0}\) with common
denominator dividing \(r\) would finish the construction.
The asserted integral points on \(W_{nm}\) are insufficient.

## Other main results

* [Three-prime recovery](Dec29ICNOctant.md) uses compatible
  local data of size at most \(c_n q^{4/3}\) at sufficiently
  large moduli of support size at most three.
* [Fixed rational center](Dec29ICNCenter.md) gives the threshold
  \((\sqrt{73}-7)/4\) in the excess exponent.
* [Split-line height bound](Dec29ICNLineHeight.md) gives a
  polynomial height bound for integral images of all rational
  inputs to that map on noncube levels. It leaves open whether
  any integral triple at that level is such an image.

## Full list of arguments

* [A sharp near-cancellation exponent at one flex](Dec29ICN.md)
* [Explicit algebraic local data at exponent \(1.406929\ldots\)](Dec29ICNAlgebraic.md)
* [An improved threshold at a fixed rational center](Dec29ICNCenter.md)
* [Three points on a quadratic row and their rational sections](Dec29ICNChord.md)
* [Primitive diagonal planes with integral local multipliers](Dec29ICNDiagonal.md)
* [A dyadic denominator obstruction for a polynomial section](Dec29ICNDyadic.md)
* [Simultaneous restrictions at two and three on rational sections](Dec29ICNFlex.md)
* [The common divisor on the Hesse sequence](Dec29ICNGCD.md)
* [A sharp lower bound from one planar exponent](Dec29ICNGraph.md)
* [Propagating one shared factor to integral coordinates for all 27 lines](Dec29ICNGrid.md)
* [Primitive paths above the two classes of valuation one at three](Dec29ICNHall.md)
* [Degree bound for rational parameters in the moving Davenport chart](Dec29ICNHallBarrier.md)
* [Two coprime denominators and a companion of odd rank at every level](Dec29ICNHesse.md)
* [Integral descent from a unimodular Hessian](Dec29ICNHessian.md)
* [An elliptic product through a prescribed finite set of primes](Dec29ICNKummer.md)
* [One fixed elliptic product for the full progression of prime cutoffs](Dec29ICNKummerFixed.md)
* [A split point gives a diagonal plane of rank at least two](Dec29ICNLine.md)
* [Polynomial height for every integral image of the split-line map](Dec29ICNLineHeight.md)
* [Recovery using at most three distinct prime factors](Dec29ICNOctant.md)
* [A rank-preserving Pell orbit with one integral coordinate](Dec29ICNPell.md)
* [Pure cubic coordinates for the determinant pairing](Dec29ICNPure.md)
* [A quartic coordinate and three integral images](Dec29ICNQuarticOrbit.md)
* [Simultaneous ranks three and two at a cube-free level of valuation one](Dec29ICNRankThree.md)
* [Short averages with two reciprocal cubic congruences](Dec29ICNReciprocalAverage.md)
* [Positive rational triples with smaller denominators on short intervals](Dec29ICNReciprocalHeights.md)
* [Regular parts and a Runge argument for the Hesse sequence](Dec29ICNRunge.md)
* [Density zero for integral triples on arbitrary rational sections](Dec29ICNSection.md)
* [Two independent integral points from a binary sextic at every level](Dec29ICNSextic.md)
* [A rigidity theorem for binary cubic square multipliers](Dec29ICNSquare.md)
* [Composition with a cubic order and a unit orbit above 3](Dec29ICNTensor.md)
* [A dense family of Hesse pairs with denominator three](Dec29ICNThird.md)
* [Uniform heights and a count for the split cubic transfer](Dec29ICNThue.md)
* [An elliptic quotient is necessary for a moving two-pole formula](Dec29ICNTorus.md)
* [The genus-one pole fields and their exact cubic norm tests](Dec29ICNTorusGenusOne.md)
* [Translating the first pole excludes every genus-one base](Dec29ICNTorusTranslated.md)
