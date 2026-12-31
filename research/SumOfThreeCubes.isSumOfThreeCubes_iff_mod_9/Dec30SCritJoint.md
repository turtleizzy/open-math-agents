# The product obstruction by compact-orbit arguments

This paper proof establishes the theorem of
[Product](Dec30SCritProduct.md) without its invocation of
unipotent measure classification or the external multiple
recurrence theorem. It uses
[Orbits](Dec30SCritOrbits.md), [Returns](Dec30SCritReturns.md),
[Linear](Dec30SCritLinear.md) and [Affine](Dec30SCritAffine.md)
together with the entropy and arithmetic arguments of
[BAEntropy](Dec30BAEntropy.md), [BAAffine](Dec30BAAffine.md),
[AffineRigid](Dec29FXAffineRigid.md) and
[BAInert](Dec30BAInert.md). In particular the proof still uses
ordinary probability, entropy, recurrence and real and local
analysis. No Lean verification is claimed here.

Use the simultaneous actions \(T_s\) of **all** primes on a
finite nonempty product of adelic linear or affine spaces from
Product. In representatives integral at every finite place,
let \(\Lambda_i=\mathbb Z^3 g_{i,\infty}\) be the real linear
lattices. At affine and linear coordinates respectively use
\[
     f_i=\min_{z\in\Lambda_i}\|z+y_{i,\infty}\|_\infty,
       \qquad f_i=1/\lambda_1(\Lambda_i^*) .
\]
Assume for contradiction a simultaneous invariant probability
satisfying \(\min_i f_i\le C\) on its support for fixed
\(C\ge1\), with zero probability on each affine zero section.
The [first step of Product](Dec30SCritProduct.md#eliminating-torsion-at-infinity)
uses only recurrence and gives irrational real shifts almost
surely in each affine coordinate. This property passes to every
finite-place projection.

## Linear products alone

First, the single adelic linear space has no nonempty compact
invariant subset. Otherwise take an invariant probability there,
for example by averaging a point over successively longer boxes
of exponents on an increasing exhaustion of the primes and
taking a weak limit. At any finite projection with at least two
primes, positive entropy of any generator would give an ergodic
component of positive entropy and compact support. The
[linear proposition](Dec30SCritLinear.md) makes this component
invariant under a full local linear group at a finite prime \(r\).
This is impossible on a compact set. Indeed at any point use
\(B=\operatorname{diag}(r^m,r^{-m},1)\) and right multiply at
\(r\) alone by \(g_r^{-1}B^{-1}g_r\). Left multiplying by \(B\)
then leaves all finite representatives integral, with real
linear block \(B g_\infty\) having a row tending to zero.
Thus the entropies vanish at every finite projection, and so
on the full space by finite-partition approximation. This
contradicts the arithmetic
[adelic zero-entropy exclusion](Dec29FXAffineRigid.md#the-adelic-spaces-and-a-zero-entropy-exclusion),
using [the prime argument](Dec30BAInert.md). That proof of the
linear exclusion uses no affine classification theorem.

For a product with only linear factors take the one-point
compactification of each factor, extending each action by
fixing its point at infinity. The set \(f_i\le C\) in a
linear factor is compact by the lattice compactness criterion
and properness of the projection to the real linear shape.
Thus the closure of the support in the compact product still
lies in the union of these conditions. Take a nonempty minimal
closed invariant subset of this closure, which exists by
compactness and nested intersection. Its projection to every
coordinate is minimal by taking preimages. Such a projection
is either just infinity or a nonempty compact invariant set
in the original linear space. The latter is impossible, and
the all-infinity tuple violates the bound. This proves the
claim for purely linear products.

## Reducing the number of affine coordinates

Suppose there is an affine coordinate \(i\). Its underlying
linear marginal has positive entropy for a generator \(T_p\)
by the same arithmetic adelic exclusion. Choose a finite-stage
finite partition of this linear marginal with \(d\) atoms
and positive \(T_p\) entropy rate \(h\), including \(p\) in
the finite stage. This is possible by generation of the full
sigma algebra and approximation in conditional entropy.

For a finite set \(S\) containing that stage, with \(|S|\ge2\),
project the given probability and decompose into ergodic
components for the joint \(S\)-action. At least \(h/\log d\)
of their weight has positive \(T_p\) entropy in the indicated
linear marginal. Here we use the generator entropy decomposition
for a commuting action as in
[BAEntropy](Dec30BAEntropy.md#spaces-and-conclusions).
Almost every component satisfies the support bound and has
irrational real shifts in all affine coordinates.

Fix one such component \(\mu\) with this positive marginal
entropy. Its single affine marginal at \(i\) is ergodic and
has positive entropy relative to its linear projection for
at least one generator, by [Affine](Dec30SCritAffine.md).
Consequently the joint system has positive entropy relative
to its **joint linear projection** for at least one generator,
by [the transfer of zero relative rates](Dec30SCritOrbits.md#transferring-a-zero-relative-rate-to-individual-coordinates).

Apply the product case of [Returns](Dec30SCritReturns.md) with
this generator as the auxiliary one. At some different place
\(r\in S\) we obtain, for almost every point \(x\), support
inclusion for all right translations by the simultaneous rows
\(t a_j,\ t\in\mathbb Q_r\), acting at \(r\). Each \(a_j\) in
the affine coordinates is fixed and is zero or a row
eigenvector of the local diagonal. The set \(J\) of nonzero
directions is nonempty. By rescaling the common parameter take
all directions integral at \(r\). We claim that the same
component satisfies the reduced bound with
\[
    f'_j=1/\lambda_1(\Lambda_j^*)\quad(j\in J),\qquad
    f'_j=f_j\quad(j\notin J),\qquad
             \min_j f'_j\le C'=100 k (C+1),                       \tag{1}
\]
where \(k\) is the number of coordinates.

Indeed at a typical point, every \(a_j g_{j,r}^{-1}\),
\(j\in J\), has coordinates linearly independent over
\(\mathbb Q\), by
[the fixed-eigenvector lemma](Dec30BAAffine.md#fixed-local-eigenvectors).
If (1) fails there, for every \(j\in J\) choose a nonzero
dual column \(u_j\) with \(\|u_j\|_\infty<1/C'\). The
unaffected observables already exceed \(C'\).
For \(t=l/r^m,\ 0\le l<r^m\), take any integral lift \(b_{j,m}\)
of \(a_j g_{j,r}^{-1}\) modulo \(r^m\). The effect on the
real affine lattice after restoring finite integrality is the
shift
\[
                     -\frac{l}{r^m}b_{j,m} g_{j,\infty}
                                            \pmod{\Lambda_j}.
\]
This follows by testing the integrality condition at \(r\) as
in [BAAffine](Dec30BAAffine.md#pure-translations).
The scalar pairing with \(u_j\) is uniformly distributed modulo
one in the limit \(m\to\infty\). In fact \(g_{j,\infty}u_j\)
is a nonzero integral column, and the local pairing with
\(a_jg_{j,r}^{-1}\) is nonzero. Thus the denominators of the
arithmetic progressions modulo one tend to infinity.

For the displaced affine minimum to be \(\le C\), the new
affine shift paired with \(u_j\) must have distance at most
\(3C/C'\) to an integer. Its proportion is at most
\(6C/C'+o(1)\). The union bound over \(J\) is less than one,
so some common \(t\) makes all observables exceed \(C\).
This contradicts the support inclusion and proves (1).
Continuity extends (1) to the entire component support.

## Passing the reduction to all primes

For each nonempty subset \(J\) of affine coordinates let
\(E_{S,J}\) be the event on the original product that (1) holds
at all translates by the group generated by the \(T_s\) for
\(s\in S\), including their inverses. The events depend only
on the projection to \(S\). We have just shown
\[
                      \Pr\left(\bigcup_J E_{S,J}\right)
                                           \ge h/\log d>0 .
\]
Along an exhaustion the events decrease, and there are only
finitely many patterns \(J\). Thus for some fixed nonempty \(J\)
the intersection over the exhaustion has positive measure.
Restrict and normalize on this invariant intersection and
push forward by projecting the coordinates in \(J\) to their
linear parts. We have a probability of the same kind with
strictly fewer affine coordinates. Repetition reaches the
purely linear contradiction. This proves the product theorem.

## Consequence for the first-digit criterion

In [Digits](Dec30SCritDigits.md) one may therefore use this
proof in place of Product in the product-limit step.
The dyadic prime counts needed for the fair bits, final prime
and recovery pools use only the elementary bounds (1) of
[BAInert](Dec30BAInert.md#dyadic-intervals).
For example the reciprocal sum in a range
\([e^H,e^{2H}]\) is bounded below by a positive constant
by summing dyadic bands before deleting primes of convergent
reciprocal sum. Hence some retained band has the required
lower count. The same argument works over \([Y^\theta,Y/2]\)
for fixed \(0<\theta<1\). The uses of a prime number theorem
or Chebotarev in the separate common-center proof are therefore
unnecessary for this implication. The construction of the
logarithmic list still uses its stated rational-point input.
