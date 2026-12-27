# Effective restrictions on tripling with a moving third coordinate

Consider the [tripling construction, formula (3)](Dec26MAContact.md). Take \(n>0\) by reversing signs and write
\[
 s=x+y,\quad w=x-y,\quad 4(n-a^3)=s(s^2+3w^2),\quad
 D=3ns^2+(5n-4a^3)w^2.
\]
Assume \(s w D\ne0\) and suppose the output sum and difference
\[
 S=\frac{3ns(s^2+3w^2)}D,\qquad
 W=\frac{w(9a^3ns^2+(11a^3n-8a^6-8n^2)w^2)}{3a^3D}
\]
are integers. This is [Contact](Dec27TripRational.lean), with the equations cross multiplied. They force \(a\ne0\). The [third output](Dec27TripOutput.lean) \(Z\) is automatically integral, since its rational cube has denominator dividing 4. We have \(S(S^2+3W^2)+4Z^3=4n\). The conditions here are necessary for an integral output, so requiring the correct parity of \(S,W\) can only narrow the search.

Use lowest terms \(a=A/h,\ w=g/k,\ hs=J/b\), with positive denominators. Put \(X=A^3,\ U=nh^3,\ B=U-X\). The estimates below are specific to this map. A level with no such tripling input could still have integer representations.

## Two ranges with finite bounds

* When \(b=1\), [Contact.effective](Dec27TripEffective.lean) gives
\[
 h\le2519424n^6,\quad g^2\le69984n^5 h,\quad |A|^3\le8n^2|g|^3,\quad
 k\le16(A^6+U^2),\quad |J|^3\le4(U+|A|^3).
\]
* When \(k=1\), [Contact.cleared](Dec27TripRational.lean) gives \(b=1\), and [Row.all_bounds](Dec27TripHeight.lean) improves the first two estimates to \(h^3<13824n^5,\ g^2\le6nh\).
* When \(a^3<-n\), with any \(b\), [Contact.negative_size](Dec27TripContract.lean) gives
\[
 h^3<24n^4,\qquad -A^3<24n^5,\qquad
 g^2<144n^6,\qquad k^2<4608n^{10}.
\]
Here \(a,w\) determine at most one real \(s\) by strict monotonicity of \(s^3+3w^2s\). This extends the [estimate with integral \(a\)](Dec26MATripBound.lean) to all rational inputs in this range.

## The remaining denominator

In every case \(b\mid k\), and every prime dividing \(b\) is \(1\bmod 3\). Indeed, write \(hw=u/v\) in lowest terms. The cubic equation implies \(b^2\mid v^2\), hence \(v=bt\), and
\[
 b^3\mid J^2t^2+3u^2.
\]
See [the cancellation proof](Dec27TripPrimes.lean). Reduction modulo 8 and 9 excludes 2 and 3. At any other prime \(2\bmod 3\), the cubes of \(Jt+3u\) and \(Jt-3u\) agree and cubing is injective, contradicting coprimality. See [split_norm](Dec27TripSplit.lean).

The [chord slope](Dec27TripPole.lean) gives
\[
  3XWJk=g((X-2U)hbS+2(X+U)J),
\]
so \(b\mid2(X+U)\). In particular the first finite range covers all \(k\) whose prime divisors avoid \(1\bmod3\).

## How the estimates work

When \(b=1\), put \(\delta=3nhJ^2k^2+(5U-4X)g^2\).
[Clear denominators](Dec27TripBounds.lean) to get
\[
 J(J^2k^2+3h^2g^2)=4Bk^2,\quad S\delta=12nBk^2,\quad
 g(9XnhJ^2k^2+(11XU-8X^2-8U^2)g^2)=3Xk\delta W.
\]
The [first cancellations](Dec27TripGrid.lean) give \(X\mid8n^2g^3,\ k\mid11XU-8X^2-8U^2,\ k^2\mid1536J\).
A [resultant calculation](Dec27TripResultant.lean) then gives \(k^2\mid11664n^4 S\). The key step is to shift the sum. For \(q=Sg^2-3nk^2\) we have
\[
 h\mid4q,\quad \delta q=-3n^2h k^2(3J^2k^2+h^2g^2)\ne0.
\]
See [the identity](Dec27TripShift.lean) and [the two estimates](Dec27TripBranches.lean). If \(|q|>3nk^2\), the resulting bound on \(|\delta|\) forces \(X>U\) and \(|J|g^2<6nhk^2\). Otherwise \(h\le12nk^2\) and \(|S|g^2\le6nk^2\). These bounds give the estimate for \(g^2\). For \(|X|<U\), use [the extra bound](Dec27TripChamber.lean) \(0<S\le18n\). In the other case \(U\le8n^2|g|^3\) suffices to [bound the height](Dec27TripBaseHeight.lean). [The last two bounds](Dec27TripAllHeight.lean) follow by the sign of the quadratic in \(X,U\) and the input cubic.

For arbitrary \(b\), let \(T=A^2(hZ-A)\). The [two displacement equations](Dec27TripMotion.lean) are
\[
 3nk^2T=-(X+U)Sg^2,\qquad
 3XB(g-kW)=(X-2U)gT .
\]
In particular \(g^2\mid3nT,\ k^2\mid(X+U)S\).
[Removing \(h^3\)](Dec27TripPrimitive.lean) from the second equation gives an integer \(R\) with \(BR=ngT,\ X\mid 2nR\). When \(X+U\ne0\), neither \(T\) nor \(R\) vanishes. Squaring the inequality \(|X|\le2n|R|\) gives the [height bound](Dec27TripGrowth.lean)
\[
 A^6 B^2\le12 n^5|T|^3 .
\]
Consequently [Contact.strong](Dec27TripStrong.lean) forces \(B^2\le12n^5|hZ-A|^3\). In the negative range above, \(0<T<B<-2X\), hence \(-X<24n^5\) by [Contact.negative](Dec27TripNegative.lean). Also \(0<S<s\), so \(S^3h^3<4B\), which controls \(k\).

This leaves the range \(a^3\ge -n,\ b>1\) without a uniform height bound here. None of the inequalities establishes that the construction has a suitable input at each admissible level.
