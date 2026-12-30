# A connected set of balanced moduli at two distinct primes

Assume the [centered row and growth hypotheses](Dec30Ladder.md) with
\(5a<2b\), a noncube level \(n\), and two different primes
\(p,\ell\mid D\) with \(p\ell\) coprime to \(A_0\).
We can multiply the progression step \(E\) by \(p\ell\).
Set \(m=(10b)^2\) and, for a vertex \((i,j)\in\mathbb N^2\), put
\[
 X=p^i\ell^j,\quad B=X^{4m},\quad W=T((1+EB)B),\qquad
 R_s=A_0^2 W_s^2-W_0^2 A_s^2 .
\]
Write \(\Lambda_B\) for the lattice \(B\mid xR_2-yR_1\).
The choice of the lift of \(T(B)\) has no effect on this lattice.

**Theorem.** For every \(N\), the vertices satisfying
\[
    i+j\ge N,\qquad
    \min_{0\ne w\in\Lambda_B}\|w\|_\infty > X^{2m-1}
\]
contain an unbounded connected set. Two sites are adjacent when
each coordinate changes by at most one.

[Lean's travel theorem](Dec30AxesGood.lean) gives this with a possibly
larger cutoff. Its input is the [vanishing of short gradient
discrepancies](Dec30LadderPin.lean), which follows from the growth
hypothesis. No initial condition on either sequence of pure prime
powers is required.

## Two length scales

The [tangency argument and the exclusion of short lifts](Dec30AxesBoth.lean)
work at all sufficiently large products \(X=p^i\ell^j\). The only
new coprimality checks are [at both primes](Dec30AxesSmooth.lean).
In particular, for any fixed \(C\), eventually
\[
              0\ne w\in\Lambda_B\ \Longrightarrow\
                     \|w\|_\infty>C X^m.                    \tag{1}
\]
Indeed attach a [mark](Dec29SwitchProject.lean) to a vector of size
at most \(C X^m\) and apply the [split approximation](Dec30AxesTiny.lean)
to its third coordinate, with parameters \(X^{2m},X^m\).
One alternative gives a lift of size \(O(X^{2m})\) at \(B\).
The other gives a lift of size \(O(X^{3m})\) at a modulus comparable
to \(X^{6m}\). Both are excluded. See [no_tiny](Dec30AxesPlane.lean).

Outside a fixed finite triangle, call a site bad when it has a
nonzero lattice vector of size at most \(X^{2m-1}\). Any two such
witnesses at adjacent sites [are parallel](Dec30AxesDirection.lean).
In fact, let \(Z\) be the product at the coordinatewise minimum.
Both \(X\)'s are at most \(p\ell Z\). Both vectors lie in
\(\Lambda_{Z^{4m}}\) by compatibility. Multiplying their determinant
by either slope \(R_s\) gives a multiple of \(Z^{4m}\). The
[elimination identity](Dec29RootBarrierSlope.lean) then gives
divisibility by \(Z^{4m}\) after multiplication by the fixed nonzero
\(F(A)(F(A)-A_1^3)(F(A)-A_2^3)\). The product is \(O(Z^{4m-2})\),
so the determinant vanishes.

## The axes cannot share a bad direction

On the two axes one can even use the bounds \(X^{2m}\).
Suppose there are parallel witnesses at \(X=p^i,Y=\ell^j\).
Write them as \(d w, e w\) with \(w\) primitive. Choose the smallest
\(r\ge0\) with \(|d|\le(p^r)^{4m}\). Then \(r\le i\) and
\((p^r)^{4m}\le p^{4m}|d|\). Cancel the \(p\)-part of \(d\) and
drop to \(U=p^{i-r}\). This [gives](Dec30AxesCut.lean)
\[
  w\in\Lambda_{U^{4m}},\qquad
  \|w\|_\infty\le p^{4m}U^{2m},\qquad X\le p^{4m}U^{4m}.
\]
Do the same at the other prime with \(V=\ell^{j-s}\).
By coprimality, \(w\in\Lambda_{(UV)^{4m}}\). The better of the two
bounds is at most \((p^{4m}+\ell^{4m})(UV)^m\), contradicting (1)
when \(X\) is sufficiently large, uniformly in \(Y\).
[Lean proof](Dec30AxesApart.lean)

## Grid crossing

Suppose every good component outside the triangle \(i+j<M\)
is bounded. Color the triangle blue, together with all good
components meeting \(M\le i+j\le M+1\). There are only finitely
many such components. Choose a square with the origin at its lower
left corner and no blue on its upper or right edges.

On the left axis use red for nonblue sites and on the lower axis
use green. Elsewhere color a nonblue bad site red if its direction
occurs at a bad site on the left axis, and green otherwise.
Unreached good sites off the axes can take either color. Any nonblue
neighbor of blue must be bad, by the definition of reachability.
So a unit triangle containing blue cannot contain both red and
green, by the agreement of adjacent bad directions and separation
on the axes.

Yet some unit triangle contains all three colors. Count oriented
blue-to-red edges minus red-to-blue edges. On the boundary only the
left side contributes, with net count of absolute value one.
Around every triangle lacking one color the count is zero.
Triangulating each unit square and summing cancels the interior edges.
This proves the contradiction. The [edge sum](Dec30AxesCurl.lean),
[square](Dec30AxesSquare.lean), [coloring](Dec30AxesEscape.lean) and
[component argument](Dec30AxesPath.lean) are independent of the
arithmetic.

The next step is to turn the lower bound for the first minimum into
enough primitive samples for interpolation along this component.
One denominator prime alone gives no second axis for this proof.
