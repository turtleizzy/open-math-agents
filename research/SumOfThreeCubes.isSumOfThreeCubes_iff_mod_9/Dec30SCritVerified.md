# Polynomial windows and clipped catalog sizes in Lean

Lean 4.33.1 checked the 34 modules with prefix Dec30SCrit, using
the imports of [Active](Dec30SCritActive.lean) and
[Band](Dec30SCritBand.lean). Printed dependencies are confined to
propext, Classical.choice and Quot.sound. All names below are in
ThreeCubesResearch.SCrit. Constructing a critical row on every
admissible level and verifying the [affine density argument](Dec29FXAffineRigid.md)
in Lean remain open.

## One active prime

Write \(F(X)=\sum_i X_i^3\), \(J(X)=(X_i^2)_i\), using the maximum norm.
Assume an integer \(n\) has no representation as a sum of three integral
cubes, and a compatible row \(T\) satisfies \(F(T(q))\equiv n\bmod q^2\)
and \(\|T(q)\|^3\ll q^4\) eventually. A prime is active if its local
limit is irrational. [Window.active_outside](Dec30SCritActive.lean)
provides one outside \(3n\) and any additional finite set.

At any active prime \(p\), [Window.uniform](Dec30SCritWindow.lean)
gives arbitrarily large integers \(b\) for which
\[
 2^{660b}\le q\le2^{670b},\quad p^{\nu_p(q)}\ge2^{650b},\quad
 0\ne V\equiv xJ(T(q))\pmod q
 \ \Longrightarrow\ q^2<b^{1400000}\|V\|^3 .
\]
The extra factors of \(q\) are unrestricted. Choosing \(s=660b\)
recovers the [one-prime paper estimate](Dec30SCritSingle.md).

Assume a [counterexample](Dec30SCritSignal.lean) at every sufficiently
large \(b\). Its size is at most \(2^{447b}\). It remains an observation
at the supported divisor \(d=p^{\nu_p(q)}\). The joint rank theorem
[Patch.rank](Dec30QCPatchRank.lean) is applied at the **full modulus**
\(q\), where the observation retains its polynomial saving. The lower
bound \(d/\|V\|\ge2^{203b}\) prevents a fixed rational plane from
containing observations at arbitrarily large scales by
[plane_cap](Dec30QCBandPlane.lean). The overlapping strips argument
in [narrow](Dec30SCritNarrow.lean) gives arbitrarily large \(a\) where
all counterexamples for \(a^2\le b\le a^4\) are parallel.

The endpoint observations give a primitive direction \(W\) and the
last power \(r\) of \(p\) supporting \(nW\), by
[terminal](Dec30QCRimPair.lean). After rounding, [anchor](Dec30SCritAnchor.lean)
gives \(2^{200b}\le r\le2^{201b}\) and \(\|nW\|\le2^{b/120000}\).
The observation at \(b\) must be independent of \(nW\) since otherwise
\(r\ge2^{203b}\). The observation at \(b^2\) supplies a long congruence
for the normal to their plane.

To apply the [projected route](Dec30QCSurgeRoute.lean) at parameter
225, the first charge must survive to the power \(p^{500u}\), where
\(u\) is least with \(p^u\ge2^b\). This power is at most \(2^{501b}\).
Since \(r\mid p^{500u}\), only the quotient of size at most
\(2^{301b}\) enters the transfer cost. The [transfer identity](Dec30SCritSingleTransfer.lean)
therefore applies within the budget \(r^2\), even though the original
frame uses parameter 100. The full-modulus second charge is bounded by
the assumed row height. [SingleRoute](Dec30SCritSingleRoute.lean)
builds the projected run, whose rational tangency contradicts
[Scope.no_touch](Dec30QCSurgeTangent.lean).

## Gap counts on a finite prime cube

Take an integer vector \(P\), a positive base \(u\), and a finite
set \(S\) of primes. For \(x\subseteq S\), put
\(q_x=u\prod_{p\in x}p\). Primes in \(S\) may already divide \(u\).
Require \(P\) to have a unit pairing modulo \(q_S\). Consider
\[
 R(q)=\{v:v\equiv aP\pmod q\},\qquad
 D(q)=\{v:q\mid v\cdot P\}.
\]
Write \(G(q)\) for the larger of the ratios of second to first
successive minima of these two lattices. [Dyadic.Setup](Dec30SCritTail.lean)
assumes that \(S\) contains all primes up to \(2^{N^2+N}\) outside a
finite set \(B\), and that \(G(q_x)<2^{(N+1)^4}\) everywhere.

[Dyadic.gap_tail](Dec30SCritTail.lean) gives, for each \(i\ge16\)
with \(|B|\le2^{i^2}\),
\[
   2^{i^4-12i^3}\#\{x\subseteq S:G(q_x)\ge2^{i^4}\}
                         \le 2^{|S|}.
\]
One descent uses \(2^{i^2}\) primes between \(2^{i^2}\) and
\(2^{i^2+i}\), available by an [elementary lcm bound](Dec30SCritSupply.lean).
The remaining choices are frozen and averaged back in
[Block](Dec30SCritBlock.lean). [Switch](Dec30SCritSwitch.lean)
controls shortening and retention of the shortest line,
[Cube](Dec30SCritCube.lean) counts the permitted moves on both
lattices, and [Rates](Dec30SCritRates.lean) accounts for the losses
between scales \(i\) and \(i^2\). The exponent loss here is \(12i^3\).
The sharper error term of the continuous-scale
[paper estimate](Dec30SCritTail.md) lies outside this statement.

A sufficient condition for the top bound is \(q^2\le K\|v\|^3\)
at all vertices for every nonzero \(v\in R(q)\), with \(0<K\) and
\(64K<2^{(N+1)^4}\). Indeed [Volume](Dec30SCritVolume.lean) counts
residues with one extra coordinate bin along a shortest line.
If the gap is at least a positive integer \(g\), then
\(g^2\lambda_1^3\le q^2\) on the ray side or
\(g^2\lambda_1^3\le q\) on the tangent side. Applied at the integer
part of the tangent gap, the second inequality and a cross product
give a nonzero ray vector of cubed length at most \(64q^2/g\).
This proves [no_gap](Dec30SCritTop.lean).

## The clipped count

At a row \(T\), use \(P=3J(T(q_S))\). Coprimality of \(q_S\) with
\(3n\) guarantees a unit pairing. Under the preceding lower bound on
all nonzero observations at each \(q_x\), [Dyadic.setup_of_lower](Dec30SCritSetup.lean)
gives the setup from the prime supply and the numerical bound on \(K\).
Let \(A(q)\) count the integer triples \(X\) satisfying
\[
   X\equiv T(q)\pmod q,\qquad F(X)\equiv n\pmod {q^2},
            \qquad \|X\|^3\le q^4.
\]
For \(q\mid q_S\) and \(G(q)<g\),
[catalog_count](Dec30SCritLoad.lean) gives \(A(q)\le16384g\).
The proof subtracts \(T(q)\) and divides by \(q\). Pairwise
differences then lie in \(D(q)\). The [count](Dec30SCritCloud.lean)
uses separated coordinate, area and determinant values along a line,
in a plane and in the ambient space.

For \(m\ge65536\), \(j\ge16\), \(|B|\le2^{j^2}\) and \(j^4\le m^3\),
[Dyadic.load_sum](Dec30SCritMoment.lean) proves
\[
  \sum_{x\subseteq S}\min\{A(q_x),2^{65536m^4}\}
           \le 2^{1000000m^3}\,2^{|S|}.
\]
Raising the cap from \(2^{i^4+14}\) to \(2^{(i+1)^4+14}\)
costs at most the new cap times the number of vertices in the gap
tail at \(i\). Summing from \(j\) through \(16m\) gives the claim.

Finally [Dyadic.prime_strip_count](Dec30SCritPrimeBand.lean) proves
\(2^s\le 3(s+1)\#\{p:2^s<p\le2^{s+1}\}\) for \(s\ge32\), directly
from the central binomial coefficient. [Dyadic.lc_supply](Dec30SCritBand.lean)
uses this to find \(2^{128m^2}\) available primes in the dyadic interval
with left endpoint \(2^{256m^2}\) whenever \(16m\le N\),
\(m\ge65536\) and \(|B|\le2^{m^2}\).
