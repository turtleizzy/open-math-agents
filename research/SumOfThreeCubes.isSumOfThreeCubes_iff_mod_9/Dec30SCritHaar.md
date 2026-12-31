# The invariant probability off the zero section

Use the adelic spaces and actions of
[Joint](Dec30SCritJoint.md), with **all** primes. This paper
argument is a further consequence of
[Orbits](Dec30SCritOrbits.md), [Returns](Dec30SCritReturns.md),
[Linear](Dec30SCritLinear.md) and [Affine](Dec30SCritAffine.md).
It also uses the same adelic exclusion for zero entropy as Joint.
The conclusion concerns single coordinates.

**Proposition.** The only simultaneously invariant probability
on the linear space is normalized Haar. On the affine space
every simultaneously invariant probability is a convex combination
of normalized Haar and its linear counterpart on the zero section.

Here Haar on a quotient refers to the invariant measure induced
by Haar on its ambient group, normalized to total mass one.
The affine version has Haar conditionals on translation fibers.

## Finite projections with positive linear entropy

At a finite stage \(S\) of at least two primes, take an ergodic
probability under the \(S\)-action. Assume positive entropy in its
linear projection for some \(T_p\). The linear probability is
Haar, by [Linear](Dec30SCritLinear.md) and the lift to
\(G_\infty\times G_f\) in [Affine](Dec30SCritAffine.md#a-fourier-argument-on-the-affine-fibers).
Indeed local right invariance gives Haar in the finite variables
and left invariance under the dense real projection of
\(\mathrm{SL}_3(\mathbb Z[1/S])\) gives Haar in the real one.

In the affine case assume also irrational real shifts almost
surely. The [affine proposition](Dec30SCritAffine.md) gives
positive entropy relative to the linear projection at some
generator. Apply the product case of
[Returns](Dec30SCritReturns.md#local-lie-subspaces) for just
one affine coordinate. At another prime \(r\in S\), the Lie
field has a fixed nonzero pure translation subspace \(D\)
almost surely, namely its full intersection with translations.
In particular \(D\) contains a fixed nonzero row eigenvector
\(a\) for the local diagonal.

We check actual right invariance by \(D\). In the notation of
Returns let \(W_j\) be an expanding compact subgroup at \(r\)
and \(\lambda_{j,x}\) the based conditional law on it. Fix
\(w\in D\cap W_j\), identifying pure translations with their
exponentials. For a typical \(x\) the conditional law
\(\lambda=\lambda_{j,x}\) is left invariant by \(D\cap W_j\).
For \(\lambda\)-almost every \(u\),
\[
                        u(D\cap W_j)u^{-1}=D\cap W_j.              \tag{1}
\]
For any larger \(W_i\), changing the base point from \(x\)
to \(xu\) left translates the based law there by \(u^{-1}\).
This applies simultaneously for all \(i\ge j\) at the typical
points of the orbit, by disintegration on nested compact orbits.
As the full pure translation parts at both points equal \(D\),
every \(u w u^{-1}\), \(w\in D\cap W_j\), preserves the larger
laws and the law at \(j\). It belongs to \(W_j\) by conjugation
there. In smaller groups containing it, invariance follows
by restriction. Thus \(u w u^{-1}\in D\cap W_j\). The reverse
inclusion follows by interchanging the two points. This proves
(1).

For the right invariance assertion average any continuous test
over the left translates by \(D\cap W_j\) before integrating
against \(\lambda\). By (1), right translation by \(w\) preserves
each resulting average almost surely, by Haar invariance on this
compact group. Hence \(\lambda\) is right invariant by \(w\).
Integrating the conditional laws, then exhausting \(D\), gives
the asserted invariance of the probability.

In the compact fiber coordinates \(v=y g^{-1}\) of Affine this
invariance includes all translations by \(t a g_r^{-1}\) at
\(r\) alone, \(t\in\mathbb Q_r\), for almost every linear point.
This follows by disintegrating in a fixed measurable choice of
linear representatives, first for countably many parameters
then using continuity. By
[the fixed-eigenvector lemma](Dec30BAAffine.md#fixed-local-eigenvectors)
the coordinates of \(a g_r^{-1}\) are linearly independent over
\(\mathbb Q\) almost surely. For every nonzero character indexed
by \(z\in\mathbb Z[1/S]^3\) as in Affine, the scalar
\(a g_r^{-1}z\) is nonzero. Varying \(t\) thus gives a nontrivial
multiplier on the character, forcing its integral to vanish.
The characters separate points, so the fiber laws are Haar.
This proves the finite-stage assertion.

## Passing to all primes

On the full affine space the rational-real-shift event equals
the zero section modulo null sets for any simultaneous invariant
probability, by [the local discrepancy argument](Dec30SCritProduct.md#eliminating-torsion-at-infinity).
Treat its restriction to this event as a linear probability.
It therefore suffices to prove Haar uniqueness in the linear
case and in the affine case giving the zero section zero mass.

Given either probability \(\mu\), some \(T_p\) has positive
entropy on the underlying linear space by
[the adelic exclusion](Dec29FXAffineRigid.md#the-adelic-spaces-and-a-zero-entropy-exclusion)
and [BAInert](Dec30BAInert.md). As in
[Joint](Dec30SCritJoint.md#reducing-the-number-of-affine-coordinates),
choose a finite-stage partition of its linear projection with
\(d\) atoms and rate \(h>0\).
At every sufficiently large stage of an exhaustion of the primes,
at least \(h/\log d\) of the weight of the joint ergodic
decomposition has positive linear entropy at \(p\). In the
affine case the components retain irrational real shifts almost
surely. Hence every such finite projection dominates
\(h/\log d\) times its normalized Haar measure.

The normalized Haar laws are consistent under projection, by
invariance under the appropriate right groups. In integral finite
representatives the extra compact fibers use integral Haar.
Consequently the same domination holds on the full space, first
on cylinders and then on all Borel sets by the monotone class
theorem. Take the greatest \(c\le1\) such that \(\mu\) dominates
\(c\) times Haar. If \(c<1\), subtract this part and normalize.
The remaining probability is still invariant and, in the affine
case under consideration, still gives the zero section zero
mass. It too must dominate a positive multiple of Haar,
contradicting maximality. This proves the proposition.

## Orbit averages

For any sequence of probability laws on a single affine space
which are asymptotically invariant in total variation under each
generator, every vague limit is a sum of nonnegative multiples
of the above two probabilities with total weight at most one.
Indeed the actions are homeomorphisms preserving compact support
of tests, so a nonzero vague limit normalizes to an invariant
probability. If the linear projections are tight and the
probability of the real affine minimum being below \(\epsilon\)
is uniformly small in the limit as \(\epsilon\downarrow0\), then
the only limit is affine Haar. The projections are proper, and
the small-minimum events are open and contain the zero section.
Thus under these two tail conditions the laws converge to Haar
without any upper restriction on the real affine minimum.
